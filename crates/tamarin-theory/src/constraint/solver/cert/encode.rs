//! Encoders: the JSON of terms, facts, rules, formulas, goals,
//! substitutions and positions, and the removal of the fields of an event
//! that only the recorder reads.

use super::*;

// ---------------------------------------------------------------------------
// Encoders
// ---------------------------------------------------------------------------

pub(crate) fn sort_str(s: LSort) -> &'static str {
    match s {
        LSort::Msg => "msg",
        LSort::Fresh => "fresh",
        LSort::Pub => "pub",
        LSort::Node => "node",
        LSort::Nat => "nat",
    }
}

/// The built-in AC and C symbols with a checked deduction in Lean.
pub(super) const DH_MULT: &str = "Mult";
pub(super) const BP_EMAP: &str = "EMap";

/// Match the exclusions of `collect_outside` while the branch is being
/// built. The checker needs the equation-store trace for pairings too.
pub(super) fn outside_builtin_in(value: &Value) -> bool {
    match value {
        Value::Array(xs) => xs.iter().any(outside_builtin_in),
        Value::Object(obj) => match obj.get("k").and_then(Value::as_str) {
            Some("ac-builtin")
                if !matches!(
                    obj.get("f").and_then(Value::as_str),
                    Some(DH_MULT | "NatPlus")
                ) =>
            {
                true
            }
            Some("c-builtin") if obj.get("f").and_then(Value::as_str) != Some(BP_EMAP) => true,
            _ => obj.values().any(outside_builtin_in),
        },
        _ => false,
    }
}

/// Remove the recorder's flag once the chain and node metadata have read it.
pub(super) fn shape(ev: &mut Value) {
    if let Some(m) = ev.as_object_mut()
        && m.get("ev").and_then(Value::as_str) == Some("node")
    {
        m.remove("variants");
    }
}

/// Construct a JSON object by moving its children. The json! macro
/// serializes each nested Value again, copying the whole subtree at
/// each level of a term, fact, rule and event.
pub(in crate::constraint::solver) fn object<const N: usize>(fields: [(&str, Value); N]) -> Value {
    // Insert directly. Collecting a BTreeMap allocates and sorts a
    // temporary vector even for the tiny objects used in every term.
    let mut map = serde_json::Map::new();
    for (key, value) in fields {
        map.insert(key.to_owned(), value);
    }
    Value::Object(map)
}

pub(crate) fn var(v: &LVar) -> Value {
    object([
        ("n", v.name.into()),
        ("i", v.idx.into()),
        ("s", sort_str(v.sort).into()),
    ])
}

fn fun_sym(f: &FunSym) -> (String, &'static str) {
    match f {
        FunSym::NoEq(s) if s.is_nat_one_sym() => ("%1".to_string(), "free"),
        FunSym::NoEq(s) => (String::from_utf8_lossy(s.name).into_owned(), "free"),
        // An AC symbol without rewrite rules: one the theory declares, and
        // multiset union.
        FunSym::Ac(AcSym::AcFct(s)) => (String::from_utf8_lossy(s.name).into_owned(), "ac"),
        FunSym::Ac(AcSym::Union) => ("union".to_string(), "ac-union"),
        // Built-in AC operators retain their constructor names.
        FunSym::Ac(a) => (format!("{a:?}"), "ac-builtin"),
        FunSym::C(c) => (format!("{c:?}"), "c-builtin"),
        FunSym::List => ("list".to_string(), "list"),
    }
}

fn name(n: &Name) -> Value {
    let t = match n.tag {
        NameTag::Pub => "pub",
        NameTag::Fresh => "fresh",
        NameTag::Node => "node",
        NameTag::Nat => "nat",
        NameTag::Abbrev => "abbrev",
        NameTag::Skolem { .. } => "skolem",
    };
    object([("c", n.id.as_str().into()), ("t", t.into())])
}

/// A term whose variables `enc` writes.
fn term_with<V>(t: &tamarin_term::vterm::VTerm<Name, V>, enc: &impl Fn(&V) -> Value) -> Value {
    match t {
        Term::Lit(Lit::Var(v)) => object([("v", enc(v))]),
        Term::Lit(Lit::Con(n)) => name(n),
        Term::App(f, args) => application(f, args.iter().map(|a| term_with(a, enc)).collect()),
    }
}

fn application(f: &FunSym, args: Vec<Value>) -> Value {
    let (n, k) = fun_sym(f);
    object([("f", n.into()), ("k", k.into()), ("a", Value::Array(args))])
}

pub(crate) fn term(t: &LNTerm) -> Value {
    term_with(t, &var)
}

pub(super) fn bterm(t: &BLNTerm) -> Value {
    term_with(t, &|v: &BVar<LVar>| match v {
        BVar::Bound(k) => object([("b", (*k).into())]),
        BVar::Free(v) => var(v),
    })
}

fn fact_with<T>(f: &Fact<T>, enc: impl Fn(&T) -> Value) -> Value {
    object([
        ("n", fact_tag_name(&f.tag).into()),
        ("p", f.is_persistent().into()),
        ("a", Value::Array(f.terms().iter().map(enc).collect())),
    ])
}

pub(crate) fn fact(f: &LNFact) -> Value {
    fact_with(f, term)
}

/// The function symbol of a construction or deconstruction rule: its stored
/// name without the leading `_` (`intruder_rules.rs`).
fn symbol_of(name: &[u8]) -> String {
    let s = String::from_utf8_lossy(name);
    s.strip_prefix('_').unwrap_or(&s).to_string()
}

/// The kind and the name of a rule, as the builder's `ruleRefOf` reads them.
fn rule_kind_name(r: &RuleACInst) -> (String, String) {
    let name = crate::constraint::solver::reduction::rule_case_name(r);
    let kind = match &r.info {
        RuleInfo::Proto(p) => match &p.name {
            ProtoRuleName::Fresh => "freshRule".to_string(),
            ProtoRuleName::Stand(_) => "proto".to_string(),
        },
        RuleInfo::Intr(i) => match i {
            // the function symbol, without the `_` of the stored rule name
            IntrRuleACInfo::ConstrRule { name, .. } => format!("constr:{}", symbol_of(name)),
            IntrRuleACInfo::DestrRule { name, .. } => format!("destr:{}", symbol_of(name)),
            IntrRuleACInfo::Coerce => "coerce".to_string(),
            IntrRuleACInfo::IRecv => "irecv".to_string(),
            IntrRuleACInfo::ISend => "isend".to_string(),
            IntrRuleACInfo::PubConstr => "pub".to_string(),
            IntrRuleACInfo::FreshConstr => "fresh".to_string(),
            other => format!("unsupported:{other:?}"),
        },
    };
    (kind, name)
}

pub(crate) fn rule(r: &RuleACInst) -> Value {
    let (kind, name) = rule_kind_name(r);
    let prems = r.premises.iter().map(fact).collect::<Vec<_>>();
    let acts = r.actions.iter().map(fact).collect::<Vec<_>>();
    let concs = r.conclusions.iter().map(fact).collect::<Vec<_>>();
    let row = dh_row(&kind, &prems, &acts, &concs);
    let mut out = object([
        ("name", name.into()),
        ("kind", kind.into()),
        ("prems", Value::Array(prems)),
        ("acts", Value::Array(acts)),
        ("concs", Value::Array(concs)),
    ]);
    if let Some(row) = row {
        out["row"] = json!(row);
    }
    out
}

/// A rule of the theory as a `node` event names it: `[class, index]`, the
/// rule's place in `rules` (`"protocol"`, `"construct"` or `"destruct"`);
/// `null` for a rule that is not one of them.
pub(crate) fn rule_index(
    classified: &crate::constraint::solver::context::ClassifiedRules,
    r: &RuleACInst,
) -> Value {
    const CLASSES: [&str; 3] = ["protocol", "construct", "destruct"];
    let classes = [
        &classified.protocol,
        &classified.construct,
        &classified.destruct,
    ];
    for (class, rules) in CLASSES.into_iter().zip(classes) {
        if let Some(i) = rules.iter().position(|(x, _)| std::ptr::eq(x, r) || x == r) {
            return json!([class, i]);
        }
    }
    // An intruder rule whose premises and actions carry the annotations of
    // the goal it solves (HS `annotatePrems`): the record's rule, as
    // annotations are not written.
    let bare = without_annotations(r);
    for (class, rules) in CLASSES.into_iter().zip(classified.without_annotations()) {
        if let Some(i) = rules.iter().position(|x| *x == bare) {
            return json!([class, i]);
        }
    }
    // not a rule of the record: written out
    rule(r)
}

/// The rule `x` without the annotations of its facts.
pub(crate) fn without_annotations(x: &RuleACInst) -> RuleACInst {
    let mut x = x.clone();
    for f in x
        .premises
        .iter_mut()
        .chain(x.actions.iter_mut())
        .chain(x.conclusions.iter_mut())
    {
        f.annotations.clear();
    }
    x
}

/// The rules of Tamarin's `data/intruder_variants_dh.spthy` (the
/// Diffie-Hellman intruder rules, `mkDhIntruderVariants`), as `rule` writes
/// their facts, in the order of the file.
fn dh_rows() -> &'static [(Vec<Value>, Vec<Value>, Vec<Value>)] {
    static ROWS: OnceLock<Vec<(Vec<Value>, Vec<Value>, Vec<Value>)>> = OnceLock::new();
    ROWS.get_or_init(|| {
        crate::intruder_variants::mk_dh_intruder_variants(&tamarin_term::maude_sig::dh_maude_sig())
            .iter()
            .map(|r| {
                (
                    r.premises.iter().map(fact).collect(),
                    r.actions.iter().map(fact).collect(),
                    r.conclusions.iter().map(fact).collect(),
                )
            })
            .collect()
    })
}

/// `row` of a rule: for a construction or destruction rule of a
/// Diffie-Hellman symbol, the index of the rule of
/// `data/intruder_variants_dh.spthy` with the same premises, actions and
/// conclusions (its 45 `d_exp` rules share one name); `None` for another
/// rule, or for an instance whose variables were renamed.
fn dh_row(kind: &str, prems: &[Value], acts: &[Value], concs: &[Value]) -> Option<usize> {
    let sym = kind
        .strip_prefix("constr:")
        .or_else(|| kind.strip_prefix("destr:"))?;
    if !matches!(sym, "exp" | "inv" | "mult" | "one" | "DH_neutral") {
        return None;
    }
    dh_rows()
        .iter()
        .position(|(p, a, c)| p == prems && a == acts && c == concs)
}

pub(crate) fn prem_pos(p: &NodePrem) -> Value {
    Value::Array(vec![var(&p.0), p.1 .0.into()])
}

pub(crate) fn conc_pos(c: &NodeConc) -> Value {
    Value::Array(vec![var(&c.0), c.1 .0.into()])
}

fn atom(a: &Atom<BLNTerm>) -> Value {
    let pair = |l, r| Value::Array(vec![bterm(l), bterm(r)]);
    match a {
        ProtoAtom::Action(at, fa) => object([("action", fact_with(fa, bterm)), ("at", bterm(at))]),
        ProtoAtom::EqE(l, r) => object([("eq", pair(l, r))]),
        ProtoAtom::Less(l, r) => object([("less", pair(l, r))]),
        ProtoAtom::Subterm(l, r) => object([("subterm", pair(l, r))]),
        // (a `last` atom of the initial system is a reason, see
        // `user_last`; the induction hypothesis's are not)
        ProtoAtom::Last(t) => object([("last", bterm(t))]),
        ProtoAtom::Syntactic(_) => object([("unsupported", "syntactic atom".into())]),
    }
}

/// Whether `g` has a `last` atom (in a guard or in its body).
pub(super) fn has_last_atom(g: &Guarded) -> bool {
    match g {
        Guarded::Atom(a) => matches!(a, ProtoAtom::Last(_)),
        Guarded::GGuarded { guards, body, .. } => {
            guards.iter().any(|a| matches!(a, ProtoAtom::Last(_))) || has_last_atom(body)
        }
        Guarded::Disj(xs) | Guarded::Conj(xs) => xs.iter().any(has_last_atom),
    }
}

/// Why the node `i` is in the trace (Tamarin's `isInTrace`, in its order):
/// `{"node": i}` (a node of the graph), `"last"` (the last node), or
/// `{"action": fact}` (the time of an unsolved action goal of `fact`);
/// `null` if it is not.
pub(crate) fn in_trace(sys: &crate::constraint::system::System, i: &LVar) -> Value {
    if sys.nodes.iter().any(|(n, _)| n == i) {
        object([("node", var(i))])
    } else if sys.is_last(i) {
        "last".into()
    } else if let Some((_, fa)) = sys.unsolved_action_atoms().find(|(n, _)| n == i) {
        object([("action", fact(fa))])
    } else {
        Value::Null
    }
}

/// The store can exclude individual descendants or force equality with
/// a remaining argument. Lean rechecks each inference on its own terms.
pub(crate) fn subterm_inferences(forms: &[Guarded]) -> Value {
    let mut pairs = Vec::new();
    let mut equalities = Vec::new();
    for f in forms {
        if let Guarded::Atom(ProtoAtom::EqE(l, r)) = f {
            equalities.push(Value::Array(vec![bterm(l), bterm(r)]));
            continue;
        }
        if let Guarded::GGuarded {
            qua: crate::formula::Quantifier::All,
            vars,
            guards,
            body,
        } = f
            && vars.is_empty()
            && let [ProtoAtom::EqE(l, r)] = guards.as_ref()
            && **body == crate::guarded::gfalse()
        {
            pairs.push(Value::Array(vec![bterm(l), bterm(r)]));
        } else {
            return json!({"ev": "unsupported", "what": "subterm store inference"});
        }
    }
    json!({"ev": "subtermInferences", "distinct": pairs, "equal": equalities})
}

pub(crate) fn formula(g: &Guarded) -> Value {
    match g {
        Guarded::Atom(a) => object([("ato", atom(a))]),
        Guarded::Disj(fs) => object([("disj", Value::Array(fs.iter().map(formula).collect()))]),
        Guarded::Conj(fs) => object([("conj", Value::Array(fs.iter().map(formula).collect()))]),
        Guarded::GGuarded {
            qua,
            vars,
            guards,
            body,
        } => {
            let q = match qua {
                crate::formula::Quantifier::All => "all",
                crate::formula::Quantifier::Ex => "ex",
            };
            object([
                ("q", q.into()),
                (
                    "vars",
                    Value::Array(
                        vars.iter()
                            .map(|(n, s)| {
                                object([("n", n.as_str().into()), ("s", sort_str(*s).into())])
                            })
                            .collect(),
                    ),
                ),
                ("guards", Value::Array(guards.iter().map(atom).collect())),
                ("body", formula(body)),
            ])
        }
    }
}

pub(crate) fn goal(g: &Goal) -> Value {
    match g {
        Goal::Action(i, fa) => {
            object([("ev", "action".into()), ("fact", fact(fa)), ("at", var(i))])
        }
        Goal::Premise(p, fa) => object([
            ("ev", "premise".into()),
            ("fact", fact(fa)),
            ("p", prem_pos(p)),
        ]),
        Goal::Chain(c, p) => object([
            ("ev", "chain".into()),
            ("c", conc_pos(c)),
            ("p", prem_pos(p)),
        ]),
        Goal::Disj(d) => object([
            ("ev", "disj".into()),
            (
                "f",
                object([("disj", Value::Array(d.0.iter().map(formula).collect()))]),
            ),
        ]),
        Goal::Split(id) => object([("ev", "splitGoal".into()), ("id", id.0.into())]),
        Goal::Subterm((small, big)) if super::super::goals::is_nat_subterm_split(g) => object([
            ("ev", "subterm".into()),
            ("small", term(small)),
            ("big", term(big)),
        ]),
        Goal::Subterm((small, big @ Term::App(FunSym::NoEq(_), args))) => {
            // subterm_step orders strict cases before equalities, with
            // the same sorted, distinct argument list in each half.
            let mut children: Vec<_> = args.iter().collect();
            children.sort_unstable();
            children.dedup();
            object([
                ("ev", "subterm".into()),
                ("small", term(small)),
                ("big", term(big)),
                (
                    "arguments",
                    Value::Array(children.into_iter().map(term).collect()),
                ),
            ])
        }
        Goal::Subterm(_) => object([
            ("ev", "unsupported".into()),
            ("what", "subterm goal".into()),
        ]),
    }
}

/// The bindings of `now` that `before` does not have (a variable it does
/// not bind, or binds to another term): what a step changed in the store's
/// substitution.
pub(crate) fn subst_delta(
    before: &tamarin_term::subst::Subst<Name, LVar>,
    now: &tamarin_term::subst::Subst<Name, LVar>,
) -> Value {
    bindings(now.iter().filter(|(v, t)| before.image_of(v) != Some(*t)))
}

pub(crate) fn subst(s: &tamarin_term::subst::Subst<Name, LVar>) -> Value {
    bindings(s.iter())
}

/// Bindings of variables to terms, `[{"v", "t"}, ..]`, in the order given.
pub(crate) fn bindings<'a>(it: impl IntoIterator<Item = (&'a LVar, &'a LNTerm)>) -> Value {
    Value::Array(
        it.into_iter()
            .map(|(v, t)| object([("v", var(v)), ("t", term(t))]))
            .collect(),
    )
}

/// The `rename` event of the renaming `map`, with the variables of its domain
/// that the store's substitution eliminated (`eliminated`): they occur in the
/// system no more.
pub(crate) fn rename_event(map: &[(LVar, LVar)], eliminated: impl Fn(&LVar) -> bool) -> Value {
    object([
        ("ev", "rename".into()),
        ("map", var_pairs(map.iter().map(|(a, b)| (a, b)))),
        (
            "eliminated",
            Value::Array(
                map.iter()
                    .map(|(a, _)| a)
                    .filter(|a| eliminated(a))
                    .map(var)
                    .collect(),
            ),
        ),
    ])
}

/// Pairs of variables, `[[a, b], ..]`, in the order given.
pub(crate) fn var_pairs<'a>(it: impl IntoIterator<Item = (&'a LVar, &'a LVar)>) -> Value {
    Value::Array(
        it.into_iter()
            .map(|(a, b)| Value::Array(vec![var(a), var(b)]))
            .collect(),
    )
}

/// A substitution of a disjunction of the equation store.  The variables
/// of its range are its own: they are named when the substitution is
/// chosen.
pub(crate) fn subst_vfresh(s: &tamarin_term::subst_vfresh::LNSubstVFresh) -> Value {
    bindings(s.iter())
}

/// Preserve the store order and the variable identities within each alternative.
/// In a family of variants, share subterms across the binding lists. A term
/// follows its arguments, so Lean can recover the terms in one forward pass.
pub(crate) fn disjunction(
    substs: &[tamarin_term::subst_vfresh::LNSubstVFresh],
    lean: bool,
) -> Value {
    if !lean || substs.len() < 2 {
        return Value::Array(substs.iter().map(subst_vfresh).collect());
    }

    #[derive(Default)]
    struct Terms {
        ids: FastMap<LNTerm, usize>,
        entries: Vec<Value>,
    }

    impl Terms {
        fn index(&mut self, t: &LNTerm) -> Value {
            if let Some(&i) = self.ids.get(t) {
                return i.into();
            }
            let entry = match t {
                Term::App(f, args) => application(f, args.iter().map(|x| self.index(x)).collect()),
                Term::Lit(_) => term(t),
            };
            let i = self.entries.len();
            self.entries.push(entry);
            self.ids.insert(t.clone(), i);
            i.into()
        }
    }

    let mut table = Terms::default();
    let rows = substs
        .iter()
        .map(|s| {
            Value::Array(
                s.iter()
                    .map(|(x, t)| {
                        let lhs = tamarin_term::vterm::var_term(*x);
                        Value::Array(vec![table.index(&lhs), table.index(t)])
                    })
                    .collect(),
            )
        })
        .collect();
    object([
        ("terms", Value::Array(table.entries)),
        ("rows", Value::Array(rows)),
    ])
}

pub(crate) fn reason(r: Reason) -> &'static str {
    match r {
        Reason::Formula => "formula",
        Reason::InjectiveFacts => "injective facts",
        Reason::Fresh => "fresh value",
        Reason::Adversary => "adversary",
        Reason::NormalForm => "normal form condition",
    }
}
