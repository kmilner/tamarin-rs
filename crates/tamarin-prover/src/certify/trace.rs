//! Plan: the evidence of a found trace. Construct the inputs for the DyLean
//! replay from an unsimplified trace.
//! Lean checks the resulting execution, attacker deductions and trace formula.

pub(super) mod construction;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use super::lean::Names;
use super::{lean_string, TraceKind, MEMBER};
use serde::Deserialize;
use serde_json::Value;
use tamarin_term::function_symbols::{AcSym, FunSym};
use tamarin_term::lterm::{LNTerm, LSort, LVar};
use tamarin_term::maude_sig::MaudeSig;
use tamarin_term::term::Term;
use tamarin_term::vterm::Lit;
use tamarin_theory::fact::{fact_tag_name, LNFact};
use tamarin_theory::rule::{apply_macro_in_rule_preserving_new_vars, ProtoRuleE, ProtoRuleName};
use tamarin_theory::theory::Theory;

#[derive(Deserialize)]
struct Graph {
    #[serde(rename = "jgNodes", alias = "jgcNodes")]
    nodes: Vec<Node>,
    #[serde(rename = "jgEdges", alias = "jgcEdges")]
    edges: Vec<Edge>,
    #[serde(rename = "jgClusters", default)]
    clusters: Vec<Graph>,
}

#[derive(Deserialize)]
struct Edge {
    #[serde(rename = "jgeSource")]
    source: String,
    #[serde(rename = "jgeTarget")]
    target: String,
}

#[derive(Deserialize)]
struct Node {
    #[serde(rename = "jgnId")]
    id: String,
    #[serde(rename = "jgnType")]
    kind: String,
    #[serde(rename = "jgnLabel")]
    label: String,
    #[serde(rename = "jgnDestrFuns", default)]
    destr_funs: Vec<String>,
    #[serde(rename = "jgnMetadata")]
    facts: Option<Facts>,
}

#[derive(Deserialize)]
struct Facts {
    #[serde(rename = "jgnPrems", default)]
    prems: Vec<Fact>,
    #[serde(rename = "jgnActs", default)]
    acts: Vec<Fact>,
    #[serde(rename = "jgnConcs", default)]
    concs: Vec<Fact>,
}

#[derive(Deserialize)]
struct Fact {
    #[serde(rename = "jgnFactName")]
    name: String,
    #[serde(rename = "jgnFactTerms")]
    terms: Vec<Message>,
}

impl Fact {
    fn message(&self) -> Result<&Message, String> {
        match self.terms.as_slice() {
            [t] => Ok(t),
            _ => Err(format!("expected a unary {} fact", self.name)),
        }
    }

    fn is_ku(&self) -> bool {
        self.name.trim_start_matches('!') == "KU"
    }
}

#[derive(Clone, Deserialize, Eq, PartialEq, Ord, PartialOrd)]
#[serde(untagged)]
enum Message {
    Atom {
        #[serde(rename = "jgnConst")]
        name: String,
    },
    App {
        #[serde(rename = "jgnFunct")]
        fun: String,
        #[serde(rename = "jgnParams")]
        args: Vec<Message>,
    },
}

type Port<'a> = (&'a str, usize);

fn port<'a>(s: &'a str, sep: &str) -> Option<Port<'a>> {
    let (id, i) = s.split_once(sep)?;
    Some((id, i.parse().ok()?))
}

struct Order<'a> {
    nodes: Vec<&'a Node>,
    sources: BTreeMap<Port<'a>, Port<'a>>,
}

impl Graph {
    /// The graph and its clusters, whose nodes and edges belong to it.
    fn parts(&self) -> impl Iterator<Item = &Graph> + Clone {
        std::iter::once(self).chain(&self.clusters)
    }

    fn order(&self) -> Result<Order<'_>, String> {
        let mut nodes = BTreeMap::new();
        let parts = self.parts();
        for n in parts.clone().flat_map(|g| &g.nodes) {
            // A timepoint can carry a last/action marker as well as a rule.
            let id = n.id.as_str();
            if matches!(n.kind.as_str(), "lastAtom" | "unsolvedActionAtom") {
                nodes.entry(id).or_insert(n);
            } else {
                nodes.insert(id, n);
            }
        }
        let mut degree: BTreeMap<_, usize> = nodes.keys().map(|&id| (id, 0)).collect();
        let mut after = BTreeMap::<_, Vec<_>>::new();
        let mut sources = BTreeMap::new();
        for edge in parts.flat_map(|g| &g.edges) {
            let src = edge.source.split(':').next().unwrap();
            let dst = edge.target.split(':').next().unwrap();
            if !nodes.contains_key(src) || !nodes.contains_key(dst) {
                return Err(format!("unknown trace endpoint {src} → {dst}"));
            }
            after.entry(src).or_default().push(dst);
            *degree.get_mut(dst).unwrap() += 1;
            if let (Some(from), Some(to)) = (port(&edge.source, ":c"), port(&edge.target, ":p")) {
                sources.insert(to, from);
            }
        }
        let mut ready: BTreeSet<_> = degree
            .iter()
            .filter_map(|(&id, &d)| (d == 0).then_some(id))
            .collect();
        let mut ordered = Vec::new();
        while let Some(id) = ready.pop_first() {
            ordered.push(nodes[id]);
            for &next in after.get(id).into_iter().flatten() {
                let d = degree.get_mut(next).unwrap();
                *d -= 1;
                if *d == 0 {
                    ready.insert(next);
                }
            }
        }
        if ordered.len() != nodes.len() {
            return Err("cycle in the trace graph".into());
        }
        Ok(Order {
            nodes: ordered,
            sources,
        })
    }
}

/// The Lean name of a built-in AC operator.
fn ac_name(sym: &AcSym) -> Option<&'static str> {
    Some(match sym {
        AcSym::Union => "union",
        AcSym::Mult => "mult",
        AcSym::Xor => "xor",
        AcSym::NatPlus => "tplus",
        AcSym::AcFct(_) => return None,
    })
}

/// The Lean name of a function in a trace graph, which spells the AC
/// operators by their constructor or infix name.
fn symbol(fun: &str) -> &str {
    let sym = match fun {
        "Mult" => AcSym::Mult,
        "Union" | "+" | "++" => AcSym::Union,
        "Xor" => AcSym::Xor,
        "NatPlus" => AcSym::NatPlus,
        f => return f,
    };
    ac_name(&sym).unwrap_or(fun)
}

// Tamarin flattens associative operators. GTerm and Deriv are binary there.
fn application(fun: &str, mut parts: Vec<String>) -> String {
    if matches!(fun, "mult" | "union" | "xor") {
        while parts.len() > 2 {
            let rhs = parts.pop().unwrap();
            let lhs = parts.pop().unwrap();
            parts.push(format!(".app {} [{lhs}, {rhs}]", lean_string(fun)));
        }
    }
    format!(".app {} [{}]", lean_string(fun), parts.join(", "))
}

type Bindings<'a> = BTreeMap<LVar, Cow<'a, Message>>;

fn function_name(f: &FunSym) -> Result<&str, String> {
    Ok(match f {
        FunSym::NoEq(s) => std::str::from_utf8(s.name).map_err(|e| e.to_string())?,
        FunSym::Ac(sym) if let Some(name) = ac_name(sym) => name,
        FunSym::C(_) => "em",
        _ => return Err(format!("unsupported function {f:?} in rule")),
    })
}

fn bind<'a>(pattern: &LNTerm, msg: &'a Message, bs: &mut Bindings<'a>) -> Result<(), String> {
    match (pattern, msg) {
        (Term::Lit(Lit::Var(v)), value) => {
            if bs
                .insert(*v, Cow::Borrowed(value))
                .is_some_and(|old| old.as_ref() != value)
            {
                return Err(format!("inconsistent binding for {v}"));
            }
        }
        (Term::Lit(Lit::Con(c)), Message::Atom { name }) if *name == c.to_string() => {}
        (Term::App(f, pats), Message::App { fun, args }) => {
            let expected = function_name(f)?;
            if expected != symbol(fun) || pats.len() != args.len() {
                return Err(format!("cannot match {expected} against {fun} in trace"));
            }
            for (p, m) in pats.iter().zip(args) {
                bind(p, m, bs)?;
            }
        }
        _ => return Err("rule instantiation needs equational matching".into()),
    }
    Ok(())
}

// In a solved graph the rule is instantiated *and reduced*. At a free
// constructor we can extract the instantiation component by component.
// Below a redex the shape need not survive (e.g. (g^a)^b vs g^(a*b)).
// First recover the bindings at unambiguous positions across the whole
// rule. Only use a reducible occurrence for variables still unspecified.
// Lean evaluates the original rule with the proposed environment.
type Equation<'p, 'a> = (&'p LNTerm, &'a Message);

fn collect_equations<'p, 'a>(
    patterns: &'p [LNFact],
    facts: &'a [Fact],
    pairs: &mut Vec<Equation<'p, 'a>>,
) -> Result<(), String> {
    if patterns.len() != facts.len() {
        return Err(format!(
            "expected {} facts, got {}",
            patterns.len(),
            facts.len()
        ));
    }
    for (p, f) in patterns.iter().zip(facts) {
        let name = fact_tag_name(&p.tag);
        if name != f.name.trim_start_matches('!') || p.terms().len() != f.terms.len() {
            return Err(format!(
                "expected {name}/{}, got {}/{}",
                p.arity(),
                f.name,
                f.terms.len()
            ));
        }
        pairs.extend(p.terms().iter().zip(&f.terms));
    }
    Ok(())
}

// The graph sorts commutative arguments *after* instantiation, so the
// operands of a pattern can match the elements in any order. Hand each
// distinct assignment to `accept` until it asks to stop, and say whether
// it did.
// Consume occurrences, not distinct values. An AC variable may stand for
// several elements of the flattened result.
fn bind_commutative<'a>(
    patterns: &[&LNTerm],
    fun: &str,
    mut available: Vec<&'a Message>,
    associative: bool,
    mut bs: Bindings<'a>,
    accept: &mut dyn FnMut(Bindings<'a>) -> bool,
) -> bool {
    let Some((&pat, rest)) = patterns.split_first() else {
        return available.is_empty() && accept(bs);
    };
    if associative && let Term::Lit(Lit::Var(v)) = pat {
        if let Some(Message::App {
            fun: op,
            args: elems,
        }) = bs.get(v).map(AsRef::as_ref)
            && symbol(op) == symbol(fun)
        {
            for elem in elems {
                let Some(pos) = available.iter().position(|m| *m == elem) else {
                    return false;
                };
                available.remove(pos);
            }
            return bind_commutative(rest, fun, available, associative, bs, accept);
        }
        // If the only unknown operand occurs k times, its value
        // contains one kth of each remaining multiplicity.
        if !bs.contains_key(v) && rest.iter().all(|other| *other == pat) {
            let times = rest.len() + 1;
            if times > 1 {
                let mut counts = BTreeMap::new();
                available.retain(|&elem| {
                    let seen = counts.entry(elem).or_insert(0usize);
                    *seen += 1;
                    *seen % times == 0
                });
                if counts.values().any(|n| n % times != 0) {
                    return false;
                }
            }
            let value = match available.as_slice() {
                [] => return false,
                [elem] => Cow::Borrowed(*elem),
                _ => Cow::Owned(Message::App {
                    fun: fun.to_owned(),
                    args: available.into_iter().cloned().collect(),
                }),
            };
            bs.insert(*v, value);
            return accept(bs);
        }
    }
    for pos in 0..available.len() {
        // Equal elements give the same assignments.
        if available[..pos].contains(&available[pos]) {
            continue;
        }
        let mut proposal = bs.clone();
        if bind(pat, available[pos], &mut proposal).is_err() {
            continue;
        }
        let mut remaining = available.clone();
        remaining.remove(pos);
        if bind_commutative(rest, fun, remaining, associative, proposal, accept) {
            return true;
        }
    }
    false
}

// Recover all variables, leaving out as few equations as possible: one
// below a reduced function need not keep its shape. `best` holds the first
// bindings found with the fewest equations left out, and that number. Say
// whether no equation was left out, which ends the search. Lean evaluates
// the instantiated rule.
fn solve_delayed<'a>(
    delayed: &[Equation<'_, 'a>],
    skipped: usize,
    bs: Bindings<'a>,
    needed: &BTreeSet<LVar>,
    best: &mut Option<(usize, Bindings<'a>)>,
) -> bool {
    // Leaving out more equations cannot improve on `best`.
    if best.as_ref().is_some_and(|(fewest, _)| skipped >= *fewest) {
        return false;
    }
    let Some((&(pat, msg), rest)) = delayed.split_first() else {
        if needed.iter().all(|v| bs.contains_key(v)) {
            *best = Some((skipped, bs));
        }
        return skipped == 0 && best.is_some();
    };
    let done = match (pat, msg) {
        (Term::App(f, pats), Message::App { fun, args })
            if matches!(f, FunSym::Ac(_) | FunSym::C(_))
                && function_name(f).is_ok_and(|name| name == symbol(fun)) =>
        {
            // Match constrained operands first.
            let mut patterns: Vec<_> = pats.iter().collect();
            patterns.sort_by_key(|p| match p {
                Term::Lit(Lit::Var(v)) if bs.contains_key(v) => 0,
                Term::Lit(Lit::Var(_)) => 2,
                _ => 1,
            });
            bind_commutative(
                &patterns,
                fun,
                args.iter().collect(),
                matches!(f, FunSym::Ac(_)),
                bs.clone(),
                &mut |proposal| solve_delayed(rest, skipped, proposal, needed, best),
            )
        }
        _ => {
            let mut proposal = bs.clone();
            bind(pat, msg, &mut proposal).is_ok()
                && solve_delayed(rest, skipped, proposal, needed, best)
        }
    };
    done || solve_delayed(rest, skipped + 1, bs, needed, best)
}

fn instantiate<'a>(
    sig: &MaudeSig,
    mut pairs: Vec<Equation<'_, 'a>>,
) -> Result<Bindings<'a>, String> {
    let mut bs = Bindings::new();
    let mut delayed = Vec::new();
    while let Some((pat, msg)) = pairs.pop() {
        if let Term::App(f, children) = pat {
            if sig.reducible_fun_syms.contains(f) || !matches!(f, FunSym::NoEq(_)) {
                delayed.push((pat, msg));
                continue;
            }
            if let (FunSym::NoEq(sym), Message::App { fun, args }) = (f, msg)
                && sym.name == fun.as_bytes()
                && children.len() == args.len()
            {
                pairs.extend(children.iter().zip(args));
                continue;
            }
        }
        bind(pat, msg, &mut bs)?;
    }
    // Equations fixed by unambiguous positions cannot distinguish candidate
    // bindings. Exclude them before exploring alternative assignments.
    let mut needed = BTreeSet::new();
    delayed.retain(|(pat, _)| {
        let vars = tamarin_term::vterm::vars_vterm(pat);
        if vars.iter().all(|v| bs.contains_key(v)) {
            return false;
        }
        needed.extend(vars);
        true
    });
    if delayed.is_empty() {
        return Ok(bs);
    }
    // Prefer the assignment that explains the most equations as written.
    let mut best = None;
    solve_delayed(&delayed, 0, bs.clone(), &needed, &mut best);
    best.map(|(_, found)| found)
        .ok_or_else(|| match needed.iter().find(|v| !bs.contains_key(v)) {
            Some(var) => format!("cannot recover variable {var} from the trace"),
            None => "cannot recover the rule instance from the trace".into(),
        })
}

// Mirror prepareRules in the semantics reader. Written AC variants
// replace their parent in the list of rules. Computed variants, even
// when unfolded for auto-sources, still execute the original E rule.
struct ReplayRule {
    labels: Vec<ProtoRuleName>,
    body: ProtoRuleE,
}

fn replay_rules(closed: &Theory, source_theory: Option<&Theory>) -> Vec<ReplayRule> {
    let source = source_theory.unwrap_or(closed);
    let macros = source.macros().cloned().collect::<Vec<_>>();
    let mut rules = Vec::new();
    let mut seen = BTreeSet::new();
    for r in source.rules() {
        // The DSL reads identical repeated declarations of a rule as one.
        // Deduplicate the family, never its members' display names.
        if !seen.insert(r.name()) {
            continue;
        }
        let variant = !r.rule_ac.is_empty();
        let members = if variant {
            &r.rule_ac[..]
        } else {
            std::slice::from_ref(&r.rule)
        };
        for body in members {
            let mut labels = vec![body.info.name];
            if !variant && source_theory.is_some() {
                labels.extend(
                    closed
                        .rules()
                        .filter(|c| c.rule_e().info.name == body.info.name)
                        .map(|c| c.rule.info.name),
                );
            }
            rules.push(ReplayRule {
                labels,
                body: apply_macro_in_rule_preserving_new_vars(&macros, body.clone()),
            });
        }
    }
    rules
}

impl ReplayRule {
    fn bindings<'a>(
        &self,
        sig: &MaudeSig,
        facts: &'a Facts,
    ) -> Result<(bool, Bindings<'a>), String> {
        let mut pairs = Vec::new();
        collect_equations(&self.body.premises, &facts.prems, &mut pairs)?;
        // Auto-sources prepends its auxiliary actions to the original list.
        let extra = facts.acts.len().saturating_sub(self.body.actions.len());
        let start = if facts.acts[..extra]
            .iter()
            .all(|a| a.name.starts_with("AUTO_"))
        {
            extra
        } else {
            0
        };
        collect_equations(&self.body.actions, &facts.acts[start..], &mut pairs)?;
        collect_equations(&self.body.conclusions, &facts.concs, &mut pairs)?;
        // When labels collide, prefer a rule that explains every term
        // structurally over one that needs equations to recover bindings.
        let mut exact = Bindings::new();
        if pairs.iter().all(|(p, m)| bind(p, m, &mut exact).is_ok()) {
            Ok((true, exact))
        } else {
            instantiate(sig, pairs).map(|bs| (false, bs))
        }
    }
}

// Tamarin leaves natural variables symbolic. Give each one a different
// digit position, with a radix large enough that no sum causes a carry.
// This preserves disequalities between sums including the constant one.
fn ground_nats<'a>(nodes: &[&'a Node]) -> Result<BTreeMap<&'a str, usize>, String> {
    let mut vars = BTreeMap::new();
    let mut radix = 2;
    let mut terms = nodes
        .iter()
        .filter_map(|n| n.facts.as_ref())
        .flat_map(|f| f.prems.iter().chain(&f.acts).chain(&f.concs))
        .flat_map(|f| &f.terms)
        .collect::<Vec<_>>();
    while let Some(term) = terms.pop() {
        match term {
            Message::Atom { name } if name.starts_with('%') && name != "%1" => {
                vars.insert(name.as_str(), 0);
            }
            Message::App { fun, args } => {
                if symbol(fun) == "tplus" {
                    radix = radix.max(args.len() + 1);
                }
                terms.extend(args);
            }
            _ => {}
        }
    }
    let mut n = 1usize;
    for value in vars.values_mut() {
        n = n.checked_mul(radix).ok_or("natural grounding overflow")?;
        *value = n;
    }
    Ok(vars)
}

#[derive(Default)]
struct Replay<'a> {
    rules: &'a [ReplayRule],
    nats: Option<BTreeMap<&'a str, usize>>,
    renames: Cow<'a, BTreeMap<String, String>>,
    // A step can append several entries to the execution trace. Handles,
    // fresh names and sent messages all refer to entry indices.
    entries: usize,
    stored: BTreeMap<Port<'a>, usize>,
    fresh: BTreeMap<&'a str, usize>,
    /// How the attacker obtains each message: a sent entry `.sent k`, or
    /// the name of a recipe defined in `inputs`.
    known: BTreeMap<&'a Message, String>,
    recipes: usize,
    steps: Vec<String>,
    inputs: String,
}

impl<'a> Replay<'a> {
    fn lean_symbol<'s>(&'s self, name: &'s str) -> &'s str {
        self.renames.get(name).map_or(name, String::as_str)
    }

    fn allocate(&mut self, m: &'a Message) -> Result<(), String> {
        let Message::Atom { name } = m else {
            return Err("expected a fresh name".into());
        };
        if !name.starts_with('~') || self.fresh.insert(name, self.entries).is_some() {
            return Err(format!("invalid or repeated fresh name {name}"));
        }
        self.push_entry();
        Ok(())
    }

    /// Record a deduction of `target`. A recipe beyond a sent message gets
    /// its own definition, so every later recipe can refer to it by name.
    fn learn(&mut self, target: &'a Message, recipe: String) {
        let recipe = if recipe.starts_with(".sent ") {
            recipe
        } else {
            self.recipes += 1;
            let name = format!("recipe{}", self.recipes);
            writeln!(self.inputs, "def {name} : Deriv := {recipe}").unwrap();
            name
        };
        self.known.insert(target, recipe);
    }

    /// Append an entry to the execution trace and return its index.
    fn push_entry(&mut self) -> usize {
        self.entries += 1;
        self.entries - 1
    }

    fn natural(&self, term: &Message) -> Option<usize> {
        let nats = self.nats.as_ref()?;
        match term {
            Message::Atom { name } if name == "%1" => Some(1),
            Message::Atom { name } => nats.get(name.as_str()).copied(),
            Message::App { fun, args } if fun == "tone" && args.is_empty() => Some(1),
            Message::App { fun, args } if symbol(fun) == "tplus" && !args.is_empty() => args
                .iter()
                .try_fold(0usize, |n, x| n.checked_add(self.natural(x)?)),
            _ => None,
        }
    }

    // GTerm and Deriv share public constructors. In a deduction, sent
    // messages are available by position, fresh names are not.
    fn render(&self, msg: &Message, deduction: Option<&MaudeSig>) -> Result<String, String> {
        if deduction.is_some()
            && let Some(known) = self.known.get(msg)
        {
            return Ok(known.clone());
        }
        if let Some(n) = self.natural(msg) {
            // These are unary in the Lean model. A radix encoding can
            // overflow available memory long before overflowing usize.
            if n > 65536 {
                return Err("natural witness exceeds 65536 unary digits".into());
            }
            return Ok(format!(
                r#".pub ("'" ++ String.ofList (List.replicate {n} '1'))"#
            ));
        }
        match msg {
            Message::Atom { name } => {
                if name.starts_with('~') {
                    if deduction.is_none()
                        && let Some(index) = self.fresh.get(name.as_str())
                    {
                        return Ok(format!(".fresh {index}"));
                    }
                    return Err(format!("no source for fresh name {name}"));
                }
                let value =
                    if let Some(s) = name.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')) {
                        s.to_owned()
                    } else if name.starts_with('$') {
                        name.clone()
                    } else if name.starts_with(['%', '#']) || name.starts_with("unknown") {
                        return Err(format!("unsupported trace atom {name}"));
                    } else {
                        format!("?{name}")
                    };
                Ok(format!(".pub {}", lean_string(&value)))
            }
            Message::App { fun, args } => {
                let fun = symbol(fun);
                if (self.nats.is_some() && fun == "tplus") || fun.starts_with("ACfct ") {
                    return Err(format!("unsupported trace function {fun}"));
                }
                if let Some(sig) = deduction
                    && sig
                        .fun_sym_named(fun.as_bytes())
                        .is_some_and(|f| f.is_private())
                {
                    return Err(format!("no deduction for private function {fun}"));
                }
                let parts = args
                    .iter()
                    .map(|m| self.render(m, deduction))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(application(self.lean_symbol(fun), parts))
            }
        }
    }

    fn rule(
        &mut self,
        theory: &Theory,
        n: &'a Node,
        facts: &'a Facts,
        sources: &BTreeMap<Port, Port>,
    ) -> Result<(), String> {
        // A label need only be unique within an explicit variant family.
        let mut error = format!("unknown rule {}", n.label);
        let (_, index, bs) = self
            .rules
            .iter()
            .enumerate()
            .filter_map(|(i, rule)| {
                if !rule
                    .labels
                    .iter()
                    .any(|label| matches!(label, ProtoRuleName::Stand(s) if *s == n.label))
                {
                    return None;
                }
                match rule.bindings(&theory.signature, facts) {
                    Ok((exact, bs)) => Some((exact, i, bs)),
                    Err(e) => {
                        error = e;
                        None
                    }
                }
            })
            .min_by_key(|(exact, ..)| !exact)
            .ok_or(error)?;
        let mut handles = Vec::new();
        for (j, fact) in facts.prems.iter().enumerate() {
            if fact.name == "Fr" {
                self.allocate(fact.message()?)?;
            } else {
                let pos = sources
                    .get(&(n.id.as_str(), j))
                    .and_then(|src| self.stored.get(src))
                    .ok_or_else(|| format!("no stored source for premise {j}"))?;
                handles.push(pos.to_string());
            }
        }
        self.push_entry(); // rule event, including events with no actions
        for (c, fact) in facts.concs.iter().enumerate() {
            if fact.name != "Out" {
                let entry = self.push_entry();
                self.stored.insert((&n.id, c), entry);
            }
        }
        for fact in &facts.concs {
            if fact.name == "Out" {
                let message = fact.message()?;
                let entry = self.push_entry();
                self.known.insert(message, format!(".sent {entry}"));
            }
        }
        let mut bindings = Vec::new();
        for (var, term) in bs {
            let sort = match var.sort {
                LSort::Msg => "msg",
                LSort::Fresh => "fresh",
                LSort::Pub => "pub",
                LSort::Nat => "nat",
                LSort::Node => return Err("node variable in protocol rule".into()),
            };
            let name = if var.idx == 0 {
                var.name.into()
            } else {
                format!("{}.{}", var.name, var.idx)
            };
            let value = self.render(&term, None)?;
            bindings.push(format!("(⟨{}, .{sort}⟩, {value})", lean_string(&name)));
        }
        self.steps.push(format!(
            ".rule {index} [{}] [{}]",
            bindings.join(", "),
            handles.join(", ")
        ));
        Ok(())
    }

    /// `intruder_rules::destruction_rules` puts the principal KD term first,
    /// then KU siblings from outermost to innermost. The label has the
    /// argument indices in the opposite order. Rebuild inside out and let
    /// Lean normalize, including any further reductions at the result.
    fn destructor(&mut self, theory: &Theory, node: &Node, facts: &'a Facts) -> Result<(), String> {
        let label = node
            .label
            .strip_prefix("Destrd_")
            .ok_or("unknown destructor")?;
        let args = facts
            .prems
            .iter()
            .map(Fact::message)
            .collect::<Result<Vec<_>, _>>()?;
        let [conclusion] = facts.concs.as_slice() else {
            return Err("expected one destructor result".into());
        };
        let target = conclusion.message()?;
        if label == "union"
            && theory.signature.enable_mset
            && let [whole @ Message::App { fun, args: elems }] = args.as_slice()
            && symbol(fun) == "union"
        {
            let d = self.render(whole, Some(&theory.signature))?;
            let mut available: Vec<_> = elems.iter().collect();
            let mut project = |m: &Message| -> Result<String, String> {
                let i = available
                    .iter()
                    .position(|&x| x == m)
                    .ok_or("not in multiset")?;
                available.swap_remove(i);
                Ok(format!(".elem ({d}) ({})", self.render(m, None)?))
            };
            let recipe = match target {
                Message::App { fun, args } if symbol(fun) == "union" => {
                    application("union", args.iter().map(project).collect::<Result<_, _>>()?)
                }
                _ => project(target)?,
            };
            self.learn(target, recipe);
            return Ok(());
        }
        let sig = &theory.signature;
        let mut positions = label.split('_');
        let (principal, mut siblings) = args.split_first().ok_or("missing KD premise")?;
        let mut recipe = self.render(principal, Some(sig))?;
        for (depth, fun) in node.destr_funs.iter().enumerate().rev() {
            let Some(FunSym::NoEq(f)) = sig.fun_sym_named(fun.as_bytes()) else {
                return Err(format!("unknown destructor {fun}"));
            };
            let pos = positions
                .next()
                .and_then(|s| s.parse::<usize>().ok())
                .filter(|&i| i < f.arity)
                .ok_or_else(|| format!("invalid argument index in {label}"))?;
            let start = siblings
                .len()
                .checked_sub(f.arity - 1)
                .ok_or("missing KU premises")?;
            let (rest, args) = siblings.split_at(start);
            let mut parts = args
                .iter()
                .map(|m| self.render(m, Some(sig)))
                .collect::<Result<Vec<_>, _>>()?;
            parts.insert(pos, recipe);
            // destruction_rules_no_eq applies f(x_last, ..., x_0), but
            // decompose_not_subterm walks f(x_last, x_0, ..., x_penultimate).
            // Restore argument order only at the root of that walk.
            if depth == 0 {
                parts[1..].reverse();
            }
            recipe = application(self.lean_symbol(fun), parts);
            siblings = rest;
        }
        if !siblings.is_empty() || node.destr_funs.is_empty() {
            return Err(format!("cannot reconstruct deduction by {label}"));
        }
        self.learn(target, recipe);
        Ok(())
    }

    fn send(&mut self, m: &Message, sig: &MaudeSig) -> Result<usize, String> {
        let target = self.render(m, None)?;
        let recipe = self.render(m, Some(sig))?;
        self.steps.push(format!(".send ({target}) ({recipe})"));
        // A send appends two entries. The second stores the message that a
        // rule can consume.
        self.push_entry();
        Ok(self.push_entry())
    }

    // KU occurs on normal graphs, not on ordinary traces. Propose a send
    // from the graph's KU actions after all the deductions are available.
    // Lean checks that this send satisfies the entire translated formula,
    // along with every restriction, before deriving the annotated witness.
    fn send_knowledge(&mut self, graph: &Graph, sig: &MaudeSig) -> Result<(), String> {
        let actions = graph
            .parts()
            .flat_map(|g| &g.nodes)
            .filter_map(|n| n.facts.as_ref())
            .flat_map(|facts| &facts.acts);
        for fact in actions.filter(|a| a.is_ku()) {
            if let [m] = fact.terms.as_slice()
                && self.send(m, sig).is_ok()
            {
                return Ok(());
            }
        }
        Err("no derivable KU action in witness graph".into())
    }

    fn node(
        &mut self,
        theory: &Theory,
        n: &'a Node,
        sources: &BTreeMap<Port, Port>,
    ) -> Result<(), String> {
        if n.kind == "lastAtom" {
            return Ok(());
        }
        let facts = n.facts.as_ref().ok_or("missing facts")?;
        match n.kind.as_str() {
            "isProtocolRule" => return self.rule(theory, n, facts, sources),
            "isISendRule" => {
                let m = facts
                    .prems
                    .first()
                    .ok_or("missing send premise")?
                    .message()?;
                let pos = self.send(m, &theory.signature)?;
                self.stored.insert((&n.id, 0), pos);
            }
            _ if n.kind == "isFreshRule" || matches!(n.label.as_str(), "Fresh" | "FreshConstr") => {
                // A bare Fr fact is allocated inside the consuming protocol step.
                if let Some(fact) = facts.concs.iter().find(|f| f.is_ku()) {
                    let m = fact.message()?;
                    self.allocate(m)?;
                    let entry = self.push_entry();
                    self.known.insert(m, format!(".sent {entry}"));
                    self.steps.push(".random".into());
                }
            }
            "isDestrRule" | "isConstrRule" => {
                // DH and pairing conclusions can have a different head after
                // reduction, e.g. (g^a)^inv(a) = g. Replay the public operation
                // on the premises and let Lean normalize it at the send.
                let fun = n
                    .label
                    .strip_prefix("Destrd_")
                    .or_else(|| n.label.strip_prefix("Constrc_"))
                    .unwrap_or_default();
                let sig = &theory.signature;
                if (sig.enable_dh && matches!(fun, "exp" | "inv" | "mult"))
                    || (sig.enable_bp && matches!(fun, "pmult" | "em"))
                {
                    let [conclusion] = facts.concs.as_slice() else {
                        return Err("expected one deduction result".into());
                    };
                    let target = conclusion.message()?;
                    if !self.known.contains_key(target) {
                        let mut parts = facts
                            .prems
                            .iter()
                            .map(|p| self.render(p.message()?, Some(sig)))
                            .collect::<Result<Vec<_>, _>>()?;
                        // c_pmult and d_pmult take the point before the scalar.
                        if fun == "pmult" {
                            parts.reverse();
                        }
                        self.learn(target, application(fun, parts));
                    }
                } else if n.kind == "isDestrRule" {
                    self.destructor(theory, n, facts)?;
                }
                // Ordinary constructors are reconstructed recursively at sends.
            }
            "unsolvedActionAtom" if facts.acts.iter().all(Fact::is_ku) => {}
            "isIRecvRule" | "isCoerceRule" => {}
            _ => return Err(format!("unsupported node type {}", n.kind)),
        }
        Ok(())
    }

    fn finish(self, ns: &str, ident: &str, kind: TraceKind) -> (String, String) {
        let prop = Names::new(ns).item(ident);
        let iff = format!("(semantics_iff {prop}.deep {MEMBER} (by decide +kernel))");
        let conclusion = match kind {
            TraceKind::Attack => format!("theorem refutation : ¬ {prop} := fun h => TamarinDyLean.ev_false (actionAt_iff finalTrace) (by native_decide) (({iff}.1 h) finalTrace reachable linear restrictions_hold)"),
            TraceKind::Witness => format!("theorem proof : {prop} := {iff}.2 ⟨finalTrace, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff finalTrace) (by native_decide)⟩"),
            TraceKind::AnnotatedWitness => format!("def sendQuery : Semantics.Lemma := {{ {prop}.deep with formula := Cert.NormalForm.asSend {prop}.deep.formula }}

theorem sent : Semantics.Holds Semantics.FV Semantics.PV theoryData sendQuery :=
  (TamarinDyLean.semantics_iff_dsl {{ theoryData with lemmas := [sendQuery] }}
    bytes_disjoint confluent dylean_facts fragment sendQuery (by simp)
    (by rw [Semantics.Formula.fragmentIssue_eq]; decide +kernel)).2
  ⟨finalTrace, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff finalTrace) (by native_decide)⟩"),
        };
        // Bound the depth of each Lean list literal even on long executions.
        let mut execution = self.inputs;
        let mut parts = Vec::new();
        for (i, chunk) in self.steps.chunks(32).enumerate() {
            let part = format!("part{i}");
            writeln!(
                execution,
                "def {part} : List TamarinDyLean.Replay.Instruction := [\n  {}]",
                chunk.join(",\n  ")
            )
            .unwrap();
            parts.push(part);
        }
        writeln!(execution,
            "def program : List TamarinDyLean.Replay.Instruction := [{}].flatten
theorem success : (TamarinDyLean.Replay.execute theoryData program).isSome = true := by native_decide
def result := TamarinDyLean.Replay.checked theoryData program success
def finalTrace : ExecTrace := result.val
theorem reachable : finalTrace.Reachable transition := result.property
theorem linear : Linear TamarinDyLean.DFact finalTrace := linear_of_nodup finalTrace (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold finalTrace := TamarinDyLean.Replay.restrictions _ _ (by native_decide)",
            parts.join(", ")).unwrap();
        (execution, conclusion)
    }
}

/// What the replay of every trace of one module shares.
pub(super) struct Replayer<'t> {
    theory: &'t Theory,
    ns: &'t str,
    renames: &'t BTreeMap<String, String>,
    rules: Vec<ReplayRule>,
}

impl<'t> Replayer<'t> {
    pub(super) fn new(
        theory: &'t Theory,
        ns: &'t str,
        renames: &'t BTreeMap<String, String>,
        source_theory: Option<&Theory>,
    ) -> Self {
        Replayer {
            theory,
            ns,
            renames,
            rules: replay_rules(theory, source_theory),
        }
    }

    /// The execution proof and the lemma-specific conclusion.
    pub(super) fn fragment(
        &self,
        graph: &Value,
        ident: &str,
        kind: TraceKind,
    ) -> Result<(String, String), String> {
        let (theory, ns) = (self.theory, self.ns);
        let graph = Graph::deserialize(graph).map_err(|e| format!("invalid trace graph: {e}"))?;
        let order = graph.order()?;
        let mut replay = Replay {
            nats: theory
                .signature
                .enable_nat
                .then(|| ground_nats(&order.nodes))
                .transpose()?,
            rules: &self.rules,
            renames: Cow::Borrowed(self.renames),
            ..Replay::default()
        };
        for node in order.nodes {
            replay
                .node(theory, node, &order.sources)
                .map_err(|e| format!("trace node {} ({}): {e}", node.id, node.label))?;
        }
        if kind == TraceKind::AnnotatedWitness {
            replay.send_knowledge(&graph, &theory.signature)?;
        }
        Ok(replay.finish(ns, ident, kind))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn replay(
        theory: &Theory,
        graph: &Value,
        lemma: &str,
        kind: TraceKind,
    ) -> Result<String, String> {
        Replayer::new(theory, "T", &BTreeMap::new(), None)
            .fragment(graph, lemma, kind)
            .map(|(execution, conclusion)| execution + &conclusion)
    }

    #[test]
    fn annotated_witness_requires_a_derivable_knowledge_action() {
        let src = "theory T begin
            rule Issue: [Fr(~x)] --[Seen(~x)]-> [Out(~x)]
            end";
        let parsed = tamarin_parser::parse_theory(src, &[]).unwrap();
        let theory = tamarin_theory::elaborate::elaborate(&parsed).unwrap();
        let fact = |name: &str| json!({"jgnFactName": name, "jgnFactTerms": [{"jgnConst":"~v"}]});
        let mut graph = json!({
            "jgNodes":[{"jgnId":"#i","jgnLabel":"Issue","jgnType":"isProtocolRule",
                "jgnMetadata":{"jgnPrems":[fact("Fr")],"jgnActs":[fact("Seen")],"jgnConcs":[fact("Out")]}}],
            "jgClusters":[{"jgcNodes":[{"jgnId":"#j","jgnLabel":"Learn","jgnType":"isCoerceRule",
                "jgnMetadata":{"jgnActs":[fact("!KU")]}}],"jgcEdges":[]}],
            "jgEdges":[]
        });
        let annotated = |g: &Value| replay(&theory, g, "known", TraceKind::AnnotatedWitness);
        let code = annotated(&graph).unwrap();
        assert!(code.contains("(.sent 2)"));
        assert!(code.contains("Cert.NormalForm.asSend _root_.T.known.deep.formula"));
        assert!(code.contains("theorem sent :"));
        assert!(!code.contains("theorem proof :"));
        graph["jgClusters"][0]["jgcNodes"][0]["jgnMetadata"]["jgnActs"][0]["jgnFactTerms"][0]
            ["jgnConst"] = json!("~missing");
        assert!(annotated(&graph).unwrap_err().contains("no derivable KU"));
        graph["jgClusters"] = json!([]);
        assert!(annotated(&graph).unwrap_err().contains("no derivable KU"));
    }

    #[test]
    fn recovers_ac_remainders_after_reordering_and_flattening() {
        let src = "theory T begin
            builtins: multiset
            rule Split: [ Stored(x+y) ] --[ Selected(y) ]-> []
            end";
        let parsed = tamarin_parser::parse_theory(src, &[]).unwrap();
        let theory = tamarin_theory::elaborate::elaborate(&parsed).unwrap();
        let rule = replay_rules(&theory, None).remove(0);
        let a = json!({"jgnConst":"'a'"});
        let b = json!({"jgnConst":"'b'"});
        let sum = |args: Value| json!({"jgnFunct":"Union","jgnParams":args});
        let ab = sum(json!([a, b]));
        let aab = sum(json!([a, a, b]));
        for (whole, selected, rest) in [
            (ab.clone(), a.clone(), b.clone()),
            (ab.clone(), b, a.clone()),
            (aab.clone(), a.clone(), ab.clone()),
            (aab, ab, a),
        ] {
            let facts: Facts = serde_json::from_value(json!({
                "jgnPrems":[{"jgnFactName":"Stored","jgnFactTerms":[whole]}],
                "jgnActs":[{"jgnFactName":"Selected","jgnFactTerms":[selected]}]
            }))
            .unwrap();
            let (_, bs) = rule.bindings(&theory.signature, &facts).unwrap();
            let expected = Message::deserialize(&rest).unwrap();
            assert!(bs
                .iter()
                .any(|(v, m)| v.name == "x" && m.as_ref() == &expected));
        }
    }

    #[test]
    fn ac_operands_shared_between_facts_get_one_consistent_binding() {
        let a = json!({"jgnConst":"'a'"});
        let b = json!({"jgnConst":"'b'"});
        let c = json!({"jgnConst":"'c'"});
        let sum = |args: Value| json!({"jgnFunct":"Union","jgnParams":args});
        let fact = |name: &str, term: Value| json!({"jgnFactName":name,"jgnFactTerms":[term]});
        let s = fact("S", sum(json!([b, c])));
        let t = fact("T", sum(json!([a, b])));
        // The first operand to fit an element is not always the right one.
        for (prems, facts) in [
            ("T(y+z), S(x+y)", json!([t, s])),
            ("S(x+y), T(y+z)", json!([s, t])),
            ("T(z+y), S(y+x)", json!([t, s])),
        ] {
            let src = format!(
                "theory T begin builtins: multiset
                rule Use: [{prems}] --> [] end"
            );
            let parsed = tamarin_parser::parse_theory(&src, &[]).unwrap();
            let theory = tamarin_theory::elaborate::elaborate(&parsed).unwrap();
            let rule = replay_rules(&theory, None).remove(0);
            let facts: Facts = serde_json::from_value(json!({ "jgnPrems": facts })).unwrap();
            let (_, bs) = rule.bindings(&theory.signature, &facts).expect(prems);
            for (var, value) in [("x", &c), ("y", &b), ("z", &a)] {
                let expected = Message::deserialize(value).unwrap();
                assert!(
                    bs.iter()
                        .any(|(v, m)| v.name == var && m.as_ref() == &expected),
                    "{prems}: {var}"
                );
            }
        }
    }

    #[test]
    fn repeated_ac_variable_divides_all_multiplicities() {
        let src = "theory T begin builtins: multiset
            rule Double: [Stored(x+x)] --> [] end";
        let parsed = tamarin_parser::parse_theory(src, &[]).unwrap();
        let theory = tamarin_theory::elaborate::elaborate(&parsed).unwrap();
        let rule = replay_rules(&theory, None).remove(0);
        let a = json!({"jgnConst":"'a'"});
        let b = json!({"jgnConst":"'b'"});
        let facts = |args: Value| -> Facts {
            serde_json::from_value(json!({
                "jgnPrems":[{"jgnFactName":"Stored", "jgnFactTerms":[
                    {"jgnFunct":"Union","jgnParams":args}]}]
            }))
            .unwrap()
        };
        let valid = facts(json!([a, a, b, b]));
        let (_, bindings) = rule.bindings(&theory.signature, &valid).unwrap();
        let expected = json!({"jgnFunct":"Union","jgnParams":[a,b]});
        assert!(
            bindings.values().next().unwrap().as_ref() == &Message::deserialize(expected).unwrap()
        );
        assert!(rule
            .bindings(&theory.signature, &facts(json!([a, a, b])))
            .is_err());
    }

    #[test]
    fn recovers_bindings_from_unreduced_positions() {
        let src = "theory T begin
            builtins: symmetric-encryption
            rule Read: [ In(<c,k>) ] --[ Read(sdec(c,k)) ]-> []
            end";
        let parsed = tamarin_parser::parse_theory(src, &[]).unwrap();
        let theory = tamarin_theory::elaborate::elaborate(&parsed).unwrap();
        let rules = replay_rules(&theory, None);
        let key = json!({"jgnConst":"'key'"});
        let value = json!({"jgnConst":"'msg'"});
        let ciphertext = json!({"jgnFunct":"senc","jgnParams":[value,key]});
        let facts: Facts = serde_json::from_value(json!({
            "jgnPrems":[{"jgnFactName":"In","jgnFactTerms":[
                {"jgnFunct":"pair","jgnParams":[ciphertext,key]}
            ]}],
            "jgnActs":[{"jgnFactName":"Read","jgnFactTerms":[value]}]
        }))
        .unwrap();
        let (exact, bs) = rules[0].bindings(&theory.signature, &facts).unwrap();
        assert!(!exact);
        assert_eq!(bs.len(), 2);
        let Message::App { args, .. } = facts.prems[0].message().unwrap() else {
            panic!()
        };
        assert!(bs
            .iter()
            .any(|(v, m)| v.name == "c" && m.as_ref() == &args[0]));
    }

    #[test]
    fn disambiguates_variant_and_standalone_rules_with_the_same_label() {
        let src = "theory T begin
            rule Parent: [] --[A()]-> []
            variants rule (modulo AC) Shared: [] --[A(), Seen()]-> []
            rule Shared: [] --[Other()]-> []
            rule Shared: [] --[Other()]-> []
            rule Next: [] --[Next()]-> []
            end";
        let parsed = tamarin_parser::parse_theory(src, &[]).unwrap();
        let theory = tamarin_theory::elaborate::elaborate(&parsed).unwrap();
        let rules = replay_rules(&theory, None);
        assert_eq!(rules.len(), 3);
        assert!(matches!(
            rules[2].labels.as_slice(),
            [ProtoRuleName::Stand("Next")]
        ));
        let action = |name: &str| json!({"jgnFactName":name,"jgnFactTerms":[]});
        let graph = json!({"jgNodes":[
            {"jgnId":"#a","jgnLabel":"Shared","jgnType":"isProtocolRule",
             "jgnMetadata":{"jgnActs":[action("A"),action("Seen")]}},
            {"jgnId":"#b","jgnLabel":"Shared","jgnType":"isProtocolRule",
             "jgnMetadata":{"jgnActs":[action("Other")]}}
        ],"jgEdges":[]});
        let code = replay(&theory, &graph, "goal", TraceKind::Witness).unwrap();
        assert!(code.contains(".rule 0 [] []"));
        assert!(code.contains(".rule 1 [] []"));
    }

    #[test]
    fn prefers_an_exact_variant_over_an_unexplained_reduction() {
        let src = "theory T begin
            builtins: symmetric-encryption
            rule Parent: [] --[A('a')]-> []
            variants rule (modulo AC) Shared: [] --[A(sdec('x','k'))]-> []
            rule Shared: [] --[A('a')]-> []
            end";
        let parsed = tamarin_parser::parse_theory(src, &[]).unwrap();
        let theory = tamarin_theory::elaborate::elaborate(&parsed).unwrap();
        let graph = json!({"jgNodes":[
            {"jgnId":"#a","jgnLabel":"Shared","jgnType":"isProtocolRule",
             "jgnMetadata":{"jgnActs":[{"jgnFactName":"A","jgnFactTerms":[{"jgnConst":"'a'"}]}]}}
        ],"jgEdges":[]});
        let code = replay(&theory, &graph, "goal", TraceKind::Witness).unwrap();
        assert!(code.contains(".rule 1 [] []"));
    }

    #[test]
    fn rejects_large_unary_sums_before_emitting_lean() {
        let replay = Replay {
            nats: Some(BTreeMap::from([("%x", 65536)])),
            ..Replay::default()
        };
        let sum: Message = serde_json::from_value(json!({
            "jgnFunct":"NatPlus","jgnParams":[{"jgnConst":"%x"},{"jgnConst":"%1"}]
        }))
        .unwrap();
        assert!(replay.render(&sum, None).unwrap_err().contains("unary"));
    }

    #[test]
    fn grounds_natural_sums_without_identifying_distinct_terms() {
        let x = json!({"jgnConst":"%x"});
        let y = json!({"jgnConst":"%y"});
        let one = json!({"jgnFunct":"tone","jgnParams":[]});
        let sum = json!({"jgnFunct":"NatPlus","jgnParams":[x,x,one]});
        let node: Node = serde_json::from_value(json!({
            "jgnId":"#n","jgnLabel":"Compare","jgnType":"isProtocolRule",
            "jgnMetadata":{"jgnActs":[{"jgnFactName":"Compare","jgnFactTerms":[sum,y]}]}
        }))
        .unwrap();
        let replay = Replay {
            nats: Some(ground_nats(&[&node]).unwrap()),
            ..Replay::default()
        };
        let terms = &node.facts.as_ref().unwrap().acts[0].terms;
        assert_eq!(replay.natural(&terms[0]), Some(9));
        assert_eq!(replay.natural(&terms[1]), Some(16));
    }

    #[test]
    fn replays_silent_rule_fresh_output_and_network_input_in_dependency_order() {
        let src = "theory T begin
            rule Init: [ Fr(~x) ] --> [ Out(~x), Ready(~x) ]
            rule Use: [ Ready(x), In(x) ] --[ Go(x) ]-> []
            restriction Init: \"T\"
            lemma Init_rule: \"T\"
            end";
        let parsed = tamarin_parser::parse_theory(src, &[]).unwrap();
        let theory = tamarin_theory::elaborate::elaborate(&parsed).unwrap();
        let fact = |name: &str| json!({"jgnFactName": name, "jgnFactTerms": [{"jgnConst":"~v"}]});
        let mut graph = json!({
            "jgNodes": [
                {"jgnId":"#a", "jgnLabel":"Use", "jgnType":"isProtocolRule",
                 "jgnMetadata":{"jgnPrems":[fact("Ready"), fact("In")], "jgnActs":[fact("Go")]}},
                {"jgnId":"#b", "jgnLabel":"Send", "jgnType":"isISendRule",
                 "jgnMetadata":{"jgnPrems":[fact("!KU")], "jgnConcs":[fact("In")]}}
            ],
            "jgClusters": [{"jgcNodes":[
                {"jgnId":"#c", "jgnLabel":"Init", "jgnType":"isProtocolRule",
                 "jgnMetadata":{"jgnPrems":[fact("Fr")], "jgnConcs":[fact("Out"), fact("Ready")]}}
            ], "jgcEdges":[]}],
            "jgEdges": [
                {"jgeSource":"#c", "jgeTarget":"#b"},
                {"jgeSource":"#b:c0", "jgeTarget":"#a:p1"},
                {"jgeSource":"#c:c1", "jgeTarget":"#a:p0"}
            ]
        });
        let code = replay(&theory, &graph, "seen", TraceKind::Witness).unwrap();
        assert!(code.contains("(⟨\"x\", .fresh⟩, .fresh 0)"));
        assert!(code.contains(".rule 0 "));
        assert!(code.contains("(.sent 3)"));
        assert!(code.contains("] [2, 5]"));
        assert!(code.contains("theorem proof : _root_.T.seen"));
        graph["jgEdges"][2]["jgeSource"] = json!("#c:c0");
        assert!(replay(&theory, &graph, "seen", TraceKind::Witness)
            .unwrap_err()
            .contains("no stored source"));
        graph["jgEdges"][2]["jgeSource"] = json!("#a:c0");
        assert!(replay(&theory, &graph, "seen", TraceKind::Witness)
            .unwrap_err()
            .contains("cycle"));
    }

    #[test]
    fn nested_destructor_preserves_symbol_boundaries_and_argument_order() {
        let src = "theory T begin
            functions: seal/1 [private], verify/3, wrap_msg/3, unbox/1, box/1
            equations [convergent]: verify(k, wrap_msg(seal(x), salt, tag), n) = unbox(x), unbox(box(x)) = x
            end";
        let parsed = tamarin_parser::parse_theory(src, &[]).unwrap();
        let theory = tamarin_theory::elaborate::elaborate(&parsed).unwrap();
        let value = json!({"jgnConst":"'msg'"});
        // The graph records the reduced value of unbox(box(value)).
        let boxed = json!({"jgnFunct":"box", "jgnParams":[value]});
        let sealed = json!({"jgnFunct":"seal", "jgnParams":[boxed]});
        // Only the outer application is decomposed in premise order:
        // verify(key, nonce, wrap_msg(sealed, salt, tag)).
        let node: Node = serde_json::from_value(json!({
            "jgnId":"#v", "jgnLabel":"Destrd_0_2_verify_wrap_msg", "jgnType":"isDestrRule",
            "jgnDestrFuns":["verify","wrap_msg"],
            "jgnMetadata":{
                "jgnPrems":[{"jgnFactName":"!KD", "jgnFactTerms":[sealed]},
                            {"jgnFactName":"!KU", "jgnFactTerms":[{"jgnConst":"'key'"}]},
                            {"jgnFactName":"!KU", "jgnFactTerms":[{"jgnConst":"'nonce'"}]},
                            {"jgnFactName":"!KU", "jgnFactTerms":[{"jgnConst":"'salt'"}]},
                            {"jgnFactName":"!KU", "jgnFactTerms":[{"jgnConst":"'tag'"}]}],
                "jgnConcs":[{"jgnFactName":"!KD", "jgnFactTerms":[value]}]
            }
        }))
        .unwrap();
        let facts = node.facts.as_ref().unwrap();
        let mut replay = Replay::default();
        replay
            .renames
            .to_mut()
            .insert("verify".into(), "verify_u".into());
        let input = facts.prems[0].message().unwrap();
        assert!(replay.render(input, Some(&theory.signature)).is_err());
        replay.known.insert(input, ".sent 2".into());
        replay.node(&theory, &node, &BTreeMap::new()).unwrap();
        assert_eq!(replay.known[facts.concs[0].message().unwrap()], "recipe1");
        assert_eq!(
            replay.inputs,
            "def recipe1 : Deriv := .app \"verify_u\" [.pub \"key\", .app \"wrap_msg\" [.sent 2, .pub \"salt\", .pub \"tag\"], .pub \"nonce\"]\n"
        );
    }

    #[test]
    fn replay_dh_cancellation_uses_premises_in_operation_order() {
        let src = "theory T begin builtins: bilinear-pairing end";
        let parsed = tamarin_parser::parse_theory(src, &[]).unwrap();
        let theory = tamarin_theory::elaborate::elaborate(&parsed).unwrap();
        let point = json!({"jgnConst":"~g"});
        let scalar = json!({"jgnConst":"'a'"});
        let inverse = json!({"jgnFunct":"inv", "jgnParams":[scalar]});
        for (op, args, expected) in [
            (
                "exp",
                json!([point, scalar]),
                r#".app "exp" [.sent 3, .app "inv" [.pub "a"]]"#,
            ),
            (
                "pmult",
                json!([scalar, point]),
                r#".app "pmult" [.app "inv" [.pub "a"], .sent 3]"#,
            ),
        ] {
            let sent = json!({"jgnFunct":op, "jgnParams":args});
            let node: Node = serde_json::from_value(json!({
                "jgnId":"#i", "jgnLabel":format!("Destrd_{op}"), "jgnType":"isDestrRule",
                "jgnMetadata":{
                    "jgnPrems":[{"jgnFactName":"!KD", "jgnFactTerms":[sent]},
                                {"jgnFactName":"!KU", "jgnFactTerms":[inverse]}],
                    "jgnConcs":[{"jgnFactName":"!KD", "jgnFactTerms":[point]}]
                }
            }))
            .unwrap();
            let facts = node.facts.as_ref().unwrap();
            let mut replay = Replay::default();
            replay
                .known
                .insert(facts.prems[0].message().unwrap(), ".sent 3".into());
            replay.node(&theory, &node, &BTreeMap::new()).unwrap();
            assert_eq!(replay.known[facts.concs[0].message().unwrap()], "recipe1");
            assert_eq!(
                replay.inputs,
                format!("def recipe1 : Deriv := {expected}\n")
            );
        }
    }

    #[test]
    fn graph_data_stays_inside_lean_string_literals() {
        // A raw newline stays inside the literal. Escapes that Rust's `{:?}`
        // would print (`\0`, `\u{301}`, `\u{1b}`) are not Lean syntax.
        let msg = Message::Atom {
            name: "'a\"\\\n#eval 1\0e\u{301}\u{1b}\r\u{7f}'".into(),
        };
        assert_eq!(
            Replay::default().render(&msg, None).unwrap(),
            ".pub \"a\\\"\\\\\n#eval 1\\x00e\u{301}\\x1b\\x0d\\x7f\""
        );
    }
}
