// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of `Theory.Constraint.System.Graph.Abbreviation`.
//!
//! Generates a per-graph map from "complex" `LNTerm`s to short
//! variable-style aliases (`SE1`, `PA2`, ...) so the rendered DOT
//! and JSON keep long compound terms compact.  A separate legend
//! table can be emitted alongside the graph to list `t_1 = ...`
//! expansions.
//!
//! See `lib/theory/src/Theory/Constraint/System/Graph/Abbreviation.hs`.

use std::collections::{BTreeMap, BTreeSet};

use tamarin_term::function_symbols::{CSym, FunSym};
use tamarin_term::lterm::{LNTerm, LSort, LVar};
use tamarin_term::pretty::{pretty_lnterm, pretty_nterm, write_nterm_flat};
use tamarin_term::term::{is_pair, Term};
use tamarin_term::vterm::Lit;

use crate::pretty_hpj::{DEFAULT_LINE_LENGTH, DEFAULT_RIBBON};

use crate::fact::LNFact;
use crate::rule::{IntrRuleACInfo, ProtoRuleACInstInfo, ProtoRuleName, RuleACInst, RuleInfo};

use super::repr::{GraphRepr, NodeType};

// ---------------------------------------------------------------------
// Options
// ---------------------------------------------------------------------

/// Mirror of `AbbreviationOptions` (Abbreviation.hs).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AbbreviationOptions {
    /// Soft cap on the number of abbreviations to generate, unless
    /// a term scores above `always_abbrev_weight`.
    pub abbrevs_soft_limit: usize,
    /// Terms whose weight is greater than or equal to this always generate an
    /// abbreviation even when the number of abbreviations exceeds
    /// `abbrevs_soft_limit`.
    pub always_abbrev_weight: i64,
    /// The first index to use when generating abbreviations.
    pub first_index: u32,
    /// The length of an abbreviation prefix.
    pub prefix_length: usize,
}

/// HS `defaultAbbreviationOptions` (Abbreviation.hs).
impl Default for AbbreviationOptions {
    fn default() -> Self {
        AbbreviationOptions {
            abbrevs_soft_limit: 10,
            always_abbrev_weight: 30,
            first_index: 1,
            prefix_length: 2,
        }
    }
}

// ---------------------------------------------------------------------
// Abbreviation map
// ---------------------------------------------------------------------

/// Map from original term -> (abbrev name, expansion with subterms
/// substituted by their own abbreviations).
pub type Abbreviations = BTreeMap<LNTerm, (LNTerm, LNTerm)>;

/// Lookup the abbreviation for a single term.  Mirror of `lookupAbbreviation`.
pub(crate) fn lookup_abbreviation<'a>(
    abbrevs: &'a Abbreviations,
    t: &LNTerm,
) -> Option<&'a LNTerm> {
    abbrevs.get(t).map(|(a, _)| a)
}

// ---------------------------------------------------------------------
// Substitution helpers
// ---------------------------------------------------------------------

/// Apply abbreviation substitution top-down: at each term, first
/// replace the whole thing if it's in the map, else recurse into args.
///
/// Mirror of `applyAbbreviationsTerm`.
pub fn apply_abbreviations_term(lookup: &dyn Fn(&LNTerm) -> Option<LNTerm>, t: &LNTerm) -> LNTerm {
    if let Some(abbrev) = lookup(t) {
        return abbrev;
    }
    // No abbreviation matched at this node: recurse into the proper subterms.
    // The Lit/App handling (with the same fast-path Arc bump and per-arg
    // recursion via `apply_abbreviations_term`) is exactly `apply_proper_subterms`.
    apply_proper_subterms(lookup, t)
}

/// Apply abbreviation substitution to all terms of a fact.
/// Mirror of `applyAbbreviationsFact`.
pub fn apply_abbreviations_fact(lookup: &dyn Fn(&LNTerm) -> Option<LNTerm>, fa: &LNFact) -> LNFact {
    fa.map_ref(|term| apply_abbreviations_term(lookup, term))
}

// ---------------------------------------------------------------------
// Term-prefix extraction
// ---------------------------------------------------------------------

/// `getTermPrefix` (Abbreviation.hs).
fn get_term_prefix(opts: &AbbreviationOptions, t: &LNTerm) -> String {
    let raw = match t {
        Term::Lit(Lit::Var(v)) => v.name.to_string(),
        Term::Lit(Lit::Con(n)) => n.id.0.to_string(),
        Term::App(FunSym::NoEq(sym), _) => String::from_utf8_lossy(sym.name).into_owned(),
        Term::App(FunSym::C(CSym::EMap), _) => "EMP".to_string(),
        Term::App(FunSym::List, _) => "LST".to_string(),
        Term::App(FunSym::Ac(op), _) => format!("{:?}", op),
    };
    raw.chars()
        .filter(|c| c.is_alphabetic())
        .take(opts.prefix_length)
        .flat_map(char::to_uppercase)
        .collect()
}

// ---------------------------------------------------------------------
// Abbreviation generation
// ---------------------------------------------------------------------

type PrefixMap = BTreeMap<String, u32>;

/// Generate one fresh abbreviation name for a candidate term.
/// Mirror of `abbreviateTerm` (Abbreviation.hs).
///
/// Returns the new prefix-index map and the abbreviation as an `LNTerm`
/// (a Msg-sort variable).
fn abbreviate_term(
    opts: &AbbreviationOptions,
    all_names: &BTreeSet<String>,
    mut prefix_map: PrefixMap,
    t: &LNTerm,
) -> (PrefixMap, LNTerm) {
    let prefix = get_term_prefix(opts, t);
    let mut idx = prefix_map.get(&prefix).copied().unwrap_or(opts.first_index);
    loop {
        let candidate = format!("{}{}", prefix, idx);
        // `candidate` is already ASCII-uppercase (`prefix` is uppercased in
        // `get_term_prefix`, `idx` is digits) and `all_names` is the
        // uppercased global name set, mirroring the Haskell `T.toUpper` on
        // `allNames`, so an exact set lookup matches `nameCandidate `elem`
        // allNames`.
        if !all_names.contains(&candidate) {
            prefix_map.insert(prefix, idx + 1);
            let v = LVar::new(candidate, LSort::Msg, 0);
            return (prefix_map, Term::Lit(Lit::Var(v)));
        }
        idx += 1;
    }
}

/// Walk a `GraphRepr` collecting rendered string fragments and pick out
/// alphanumeric runs (uppercased, sorted, deduped).  Used to avoid
/// generating an abbreviation name that aliases an existing identifier.
///
/// Mirrors Haskell `allNames` (Abbreviation.hs): `sort . nub . map
/// toUpper . T.split (not . isAlphaNum) $ show repr`.  `show repr` is the
/// DERIVED Show of the whole `GraphRepr`, which for a `SystemNode` renders
/// the rule's `_rInfo` — exposing the RAW `StandRule "<name>"` string, the
/// `role = Just "<role>"` string, and the intruder `ConstrRule`/`DestrRule
/// "<name>"` byte string (verified against derived Show, e.g. a rule named
/// `Se1` contributes the token `SE1`, a role `I` contributes `I`).  We
/// therefore feed those user-controlled name/role tokens into `buf`
/// (`dump_rule`) so an abbreviation never aliases one.
///
/// Two kinds of tokens still differ from HS.  The long constructor/field
/// words (`ProtoInfo`, `ProtoRuleACInstInfo`, `RuleAttributes`, …) are
/// omitted: none can match a generated name's `<<=prefix_length alpha
/// letters><digits>` shape, so they cannot change which abbreviation is
/// chosen.  The integers of `show repr` (fact arities, `PremIdx` indices,
/// `DestrRule` flags) are omitted too.  An integer matches a generated name
/// only when the prefix is empty, that is for a term without letters such as
/// `'0123456789'`.  For such a term HS and this port can pick different
/// numbers.
fn collect_all_names(repr: &GraphRepr) -> BTreeSet<String> {
    let mut buf = String::new();
    for n in &repr.nodes {
        dump_node(&mut buf, n);
    }
    for c in &repr.clusters {
        buf.push_str(&c.name);
        buf.push('\n');
        for n in &c.nodes {
            dump_node(&mut buf, n);
        }
    }
    let mut out: BTreeSet<String> = BTreeSet::new();
    let mut cur = String::new();
    for ch in buf.chars() {
        if ch.is_ascii_alphanumeric() {
            cur.push(ch.to_ascii_uppercase());
        } else if !cur.is_empty() {
            out.insert(std::mem::take(&mut cur));
        }
    }
    if !cur.is_empty() {
        out.insert(cur);
    }
    out
}

fn dump_node(buf: &mut String, n: &super::repr::GNode) {
    use std::fmt::Write as _;
    let _ = write!(buf, "{} ", n.id);
    match &n.ty {
        NodeType::System(ru) => dump_rule(buf, ru),
        NodeType::UnsolvedAction(fs) => {
            for f in fs {
                dump_fact(buf, f);
            }
        }
        _ => {}
    }
}

fn dump_rule(buf: &mut String, ru: &RuleACInst) {
    // `show repr` renders the rule's `_rInfo`, exposing the RAW rule name,
    // role, and intruder-rule name as alphanumeric tokens.  Feed exactly
    // those (and only those) user-controlled tokens — the derived Show's
    // long constructor/field words are harmless (see `collect_all_names`).
    dump_rule_info(buf, &ru.info);
    for f in &ru.premises {
        dump_fact(buf, f);
    }
    for f in &ru.actions {
        dump_fact(buf, f);
    }
    for f in &ru.conclusions {
        dump_fact(buf, f);
    }
}

/// Emit the user-controlled name/role tokens that derived `Show` of a
/// rule's `_rInfo` exposes (`RuleAttributes`, `ProtoRuleName`,
/// `ProtoRuleACInstInfo` and `IntrRuleACInfo`, all `deriving Show` —
/// Theory/Model/Rule.hs): the raw
/// `StandRule "<name>"` string, the `role = Just "<role>"` string, and the
/// intruder `ConstrRule`/`DestrRule "<name>"` byte string.
fn dump_rule_info(buf: &mut String, info: &RuleInfo<ProtoRuleACInstInfo, IntrRuleACInfo>) {
    use std::fmt::Write as _;
    match info {
        RuleInfo::Proto(p) => {
            // `StandRule "<s>"`: the RAW stored string (derived Show emits it
            // verbatim — do NOT route through prettyProtoRuleName).  `FreshRule`
            // contributes the long, harmless token `FRESHRULE`.
            if let ProtoRuleName::Stand(s) = &p.name {
                let _ = write!(buf, "{} ", s);
            }
            // `role = Just "<role>"`.
            if let Some(role) = &p.attributes.role {
                let _ = write!(buf, "{} ", role);
            }
        }
        RuleInfo::Intr(i) => {
            // `ConstrRule { name, .. }` / `DestrRule { name, .. }`: the
            // byte-string name.  Remaining intruder variants carry no user string.
            let name: Option<&[u8]> = match i {
                IntrRuleACInfo::ConstrRule { name, .. } => Some(name),
                IntrRuleACInfo::DestrRule { name, .. } => Some(name),
                _ => None,
            };
            if let Some(n) = name {
                let _ = write!(buf, "{} ", String::from_utf8_lossy(n));
            }
        }
    }
}

/// The fact's name and a space, then each term as `pretty_lnterm` spells it
/// and a space.  The space after the name keeps the name a word of its own,
/// as it is in HS `show repr` (`factTag = ProtoFact Linear "St" 1, …,
/// factTerms = [se1]`).  Without it the name would run into the first word
/// of a term that starts with a letter or digit, or into the name of the
/// next fact if this one has no terms: `St(se1)` would read `STSE1` and hide
/// the taken name `SE1`, and `S(e1)` would read as the name `SE1`.
///
/// The terms go through `write_nterm_flat`, which writes the text of
/// `pretty_lnterm` without building and laying out a `Doc`: only the words
/// matter here, and laying out every fact term of a large graph cost more
/// than the rest of the graph together.
fn dump_fact(buf: &mut String, fa: &LNFact) {
    use std::fmt::Write as _;
    let _ = write!(buf, "{} ", crate::fact::fact_tag_name(&fa.tag));
    for t in fa.terms().iter() {
        write_nterm_flat(buf, t);
        buf.push(' ');
    }
}

// ---------------------------------------------------------------------
// Term collection & subterm helpers
// ---------------------------------------------------------------------

/// Walk a `GraphRepr` collecting candidate terms for abbreviation.
/// For each fact term we keep only the term itself and its IMMEDIATE
/// arguments (one level deep, mirroring `getSubTerms t = t : ts`),
/// excluding any that are pairs (Haskell `isPair`) because pair
/// siblings get rendered as `<a,b,c>` already.
fn collect_all_terms(repr: &GraphRepr) -> Vec<LNTerm> {
    let mut out: Vec<LNTerm> = Vec::new();
    for n in &repr.nodes {
        node_terms(n, &mut out);
    }
    for c in &repr.clusters {
        for n in &c.nodes {
            node_terms(n, &mut out);
        }
    }
    out
}

fn node_terms(n: &super::repr::GNode, out: &mut Vec<LNTerm>) {
    match &n.ty {
        NodeType::System(ru) => {
            for f in ru
                .premises
                .iter()
                .chain(ru.actions.iter())
                .chain(ru.conclusions.iter())
            {
                fact_terms(f, out);
            }
        }
        NodeType::UnsolvedAction(fs) => {
            for f in fs {
                fact_terms(f, out);
            }
        }
        _ => {}
    }
}

fn fact_terms(fa: &LNFact, out: &mut Vec<LNTerm>) {
    // Mirror `getFactTerms fact = filter (not . isPair) $ concatMap getSubTerms
    // $ factTerms fact`, where `getSubTerms t = t : ts` collects the term and
    // its IMMEDIATE arguments only (one level deep, not recursive).
    for t in fa.terms().iter() {
        sub_terms_no_pair(t, out);
    }
}

fn sub_terms_no_pair(t: &LNTerm, out: &mut Vec<LNTerm>) {
    // `getSubTerms`: the term itself plus its immediate arguments.
    if !is_pair(t) {
        out.push(t.clone());
    }
    if let Term::App(_, args) = t {
        for a in args.iter() {
            if !is_pair(a) {
                out.push(a.clone());
            }
        }
    }
}

// ---------------------------------------------------------------------
// Weight
// ---------------------------------------------------------------------

/// `length $ render $ prettyLNTerm t` (Abbreviation.hs) — the term
/// size that feeds `judgeTerm`'s weight.
///
/// HS `render` is HughesPJ `P.render`, i.e. the library DEFAULT style
/// (PageMode, lineLength=100, ribbonsPerLine=1.5 ⇒ ribbon 67) regardless
/// of output mode — NOT a single-line rendering: a term wider than the
/// ribbon WRAPS, and the newline + nest-indentation characters count
/// toward the weight.  Measured on csf17/commitment-protocol (page
/// `.../proof/sent_commit_implies_generated/_/R_2/R_2/I_1/R_2`), the three
/// wider-than-ribbon candidates measure 112/239/113 in HS vs 100/190/101
/// single-line; the 113-vs-101 gap alone flips the greedy order of two
/// picks (HS 5*113=565 beats the 561-weight commit term, single-line
/// 5*101=505 loses to it), which is exactly the SIn index drift the web
/// sweep flagged.  So measure through the same HughesPJ engine (the
/// verified `pretty_hpj` port) at HS `render`'s default widths
/// (`DEFAULT_LINE_LENGTH`/`DEFAULT_RIBBON` = 100/67).
fn rendered_term_len(t: &LNTerm) -> usize {
    pretty_nterm(t)
        .render_with(DEFAULT_LINE_LENGTH, DEFAULT_RIBBON)
        .chars()
        .count()
}

/// Mirror of `judgeTerm` (Abbreviation.hs).
fn judge_term(
    abbrevs: &BTreeMap<LNTerm, LNTerm>,
    t: &LNTerm,
    occs: i64,
    legend_occs: &[i64],
) -> i64 {
    let lookup = |k: &LNTerm| abbrevs.get(k).cloned();
    let replaced = apply_abbreviations_term(&lookup, t);
    let term_weight = rendered_term_len(&replaced) as i64;
    if term_weight < 10 {
        return -1;
    }
    let relative = if occs == 1 && legend_occs == [1] {
        0
    } else {
        occs
    };
    if relative <= 1 {
        return -1;
    }
    relative * term_weight
}

// ---------------------------------------------------------------------
// Main entry point
// ---------------------------------------------------------------------

/// Mirror of `computeAbbreviations` (Abbreviation.hs).
pub fn compute_abbreviations(repr: &GraphRepr, opts: &AbbreviationOptions) -> Abbreviations {
    // Step 1: collect all terms and their occurrence counts.
    let terms = collect_all_terms(repr);
    let mut term_occs: BTreeMap<LNTerm, (i64, Vec<i64>)> = BTreeMap::new();
    for t in &terms {
        let entry = term_occs.entry(t.clone()).or_insert((0, Vec::new()));
        entry.0 += 1;
    }
    let all_names = collect_all_names(repr);
    let mut abbrevs: BTreeMap<LNTerm, LNTerm> = BTreeMap::new();
    let mut prefix_map: PrefixMap = BTreeMap::new();
    // Iteratively pick the best candidate.
    loop {
        // Pick the best candidate (max positive weight, ties broken by
        // ascending LNTerm `Ord` = BTreeMap iteration order).
        //
        // Haskell `filterCandidateTerm`: `sortOn (Down . snd)` over the
        // `M.toList`-ordered (LNTerm `Ord`) weighted terms.  `sortOn` is
        // stable, so equal-weight ties fall back to ascending LNTerm `Ord`
        // (the BTreeMap iteration order).  A linear scan over the
        // ascending-key BTreeMap that updates the running best only on a
        // STRICT weight increase keeps the first-seen (smallest-key) term at
        // the maximum weight, reproducing that stable tie-break — do NOT add a
        // pretty-string secondary key.  Only positive weights qualify; no
        // positive weight is the `None => break` case.  The chosen candidate is
        // cloned once at the end.
        let mut best: Option<(&LNTerm, i64)> = None;
        for (t, (occs, legend_occs)) in term_occs.iter() {
            let w = judge_term(&abbrevs, t, *occs, legend_occs);
            if w > 0 && best.is_none_or(|(_, bw)| w > bw) {
                best = Some((t, w));
            }
        }
        let (candidate, weight) = match best {
            Some((t, w)) => (t.clone(), w),
            None => break,
        };
        if weight < opts.always_abbrev_weight && abbrevs.len() >= opts.abbrevs_soft_limit {
            break;
        }
        let (new_pmap, abbrev_name) = abbreviate_term(opts, &all_names, prefix_map, &candidate);
        prefix_map = new_pmap;
        // Decrement subterm counts in legend_occs for every other term.
        // Drop the chosen candidate, then push one sub-count onto each
        // surviving entry in place — `iter_mut` visits keys in the same
        // ascending BTreeMap order the rebuild did, so the state the next
        // best-candidate scan sees is byte-identical.
        term_occs.remove(&candidate);
        for (term, (_occs, legend_occs)) in term_occs.iter_mut() {
            // Haskell: `countProperSubterms term candidate` — occurrences of
            // `term` (needle) inside `candidate` (haystack).  Shared generic
            // helper (term.rs, Raw.hs port); usize→i64 is exact here.
            let sub_count = tamarin_term::term::count_proper_subterms(term, &candidate) as i64;
            legend_occs.push(sub_count);
        }
        abbrevs.insert(candidate, abbrev_name);
    }
    // Step 2: make abbreviations recursive --
    // each entry's expansion is the original term with all OTHER
    // abbreviation entries substituted (so the legend can read like
    // `SE1 = senc(SE2, k)` rather than `SE1 = senc(senc(...), k)`).
    let mut out: Abbreviations = BTreeMap::new();
    for (orig, name) in &abbrevs {
        let others_only = |k: &LNTerm| -> Option<LNTerm> {
            if k == orig {
                None
            } else {
                abbrevs.get(k).cloned()
            }
        };
        let expansion = apply_proper_subterms(&others_only, orig);
        out.insert(orig.clone(), (name.clone(), expansion));
    }
    out
}

// ---------------------------------------------------------------------
// Ordering for the legend / JSON export
// ---------------------------------------------------------------------

/// Mirror Haskell `topoSortAbbrevs` (System/Dot.hs and System/Dot.hs).
///
/// `entries` is the descending-name-sorted list of `(name, expansion)`.
/// We build a graph with an edge `v -> u` whenever `entries[v].0` is a
/// proper subterm of `entries[u].1` (i.e. abbreviation `v` is used inside
/// abbreviation `u`), then return vertices in topological order so that
/// used-inside abbreviations come first.
///
/// This reproduces `Data.Graph.graphFromEdges` + `Data.Graph.topSort`:
/// keys are `[0..]` in the given order (already sorted), so vertex `i`
/// corresponds to `entries[i]`; `topSort = reverse . postorder` of the DFS
/// forest taken over vertices `0..n-1` in order.
fn topo_sort_abbrevs(entries: &[(&LNTerm, &LNTerm)]) -> Vec<usize> {
    use tamarin_term::term::is_proper_subterm;
    let n = entries.len();
    // Adjacency: successors of v in ascending vertex order (findLegendEdges
    // iterates keyedElems in order, so target keys/vertices are ascending).
    let adj: Vec<Vec<usize>> = (0..n)
        .map(|v| {
            (0..n)
                .filter(|&u| is_proper_subterm(entries[v].0, entries[u].1))
                .collect()
        })
        .collect();
    // DFS forest over vertices 0..n-1, collecting postorder.
    let mut visited = vec![false; n];
    let mut postorder: Vec<usize> = Vec::with_capacity(n);
    // Iterative DFS that emits a vertex on exit (postorder).
    for start in 0..n {
        if visited[start] {
            continue;
        }
        // Stack of (vertex, next-successor-index).
        let mut stack: Vec<(usize, usize)> = Vec::new();
        visited[start] = true;
        stack.push((start, 0));
        while let Some(&(v, idx)) = stack.last() {
            if idx < adj[v].len() {
                let w = adj[v][idx];
                stack.last_mut().unwrap().1 += 1;
                if !visited[w] {
                    visited[w] = true;
                    stack.push((w, 0));
                }
            } else {
                postorder.push(v);
                stack.pop();
            }
        }
    }
    // topSort = reverse postorder.
    postorder.reverse();
    postorder
}

/// Port of `orderAbbreviationsForJSON` (System/Dot.hs).
///
/// `M.toList abbrevs` is the ascending-`LNTerm`-key iteration order of the
/// [`Abbreviations`] `BTreeMap`; `sortOn (Down . render . prettyLNTerm . fst
/// . snd)` sorts it descending by the RENDERED ABBREVIATION NAME with a
/// stable sort (Rust `sort_by_key` is stable, matching `sortOn`), and
/// [`topo_sort_abbrevs`] then reorders so an abbreviation appearing inside
/// another's recursive expansion comes first.
///
/// Each entry is returned as `(term, abbrev, expansion)`.
pub(crate) fn order_abbreviations_for_json(
    abbrevs: &Abbreviations,
) -> Vec<(&LNTerm, &LNTerm, &LNTerm)> {
    let mut entries: Vec<(&LNTerm, &LNTerm, &LNTerm)> = abbrevs
        .iter()
        .map(|(term, (abbrev, expansion))| (term, abbrev, expansion))
        .collect();
    entries.sort_by_key(|e| std::cmp::Reverse(pretty_lnterm(e.1)));
    let keyed: Vec<(&LNTerm, &LNTerm)> = entries.iter().map(|e| (e.1, e.2)).collect();
    topo_sort_abbrevs(&keyed)
        .into_iter()
        .map(|i| entries[i])
        .collect()
}

/// Apply replacement to PROPER subterms only -- not to the top-level
/// term itself.  Mirror of `replaceProperSubterm`.
fn apply_proper_subterms(lookup: &dyn Fn(&LNTerm) -> Option<LNTerm>, t: &LNTerm) -> LNTerm {
    match t {
        Term::Lit(_) => t.clone(),
        Term::App(s, args) => {
            let new_args: Vec<LNTerm> = args
                .iter()
                .map(|a| apply_abbreviations_term(lookup, a))
                .collect();
            // Fast path: if no child changed, the rebuilt App is structurally
            // identical to `t`, so return an O(1) Arc bump.
            if new_args.iter().zip(args.iter()).all(|(n, o)| n == o) {
                return t.clone();
            }
            Term::App(*s, new_args.into())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tamarin_term::function_symbols::NoEqSym;
    use tamarin_term::lterm::{LSort, LVar};
    use tamarin_term::term::{f_app_no_eq, lit};

    fn var(name: &str, sort: LSort) -> LNTerm {
        lit(Lit::Var(LVar::new(name, sort, 0)))
    }

    fn senc_sym() -> NoEqSym {
        tamarin_term::builtin::senc_sym()
    }

    #[test]
    fn apply_abbreviations_replaces_top_level() {
        let t = f_app_no_eq(senc_sym(), vec![var("a", LSort::Msg), var("b", LSort::Msg)]);
        let abbrev = var("SE1", LSort::Msg);
        let map = |q: &LNTerm| if q == &t { Some(abbrev.clone()) } else { None };
        assert_eq!(
            apply_abbreviations_term(&map as &dyn Fn(&LNTerm) -> Option<LNTerm>, &t),
            abbrev
        );
    }

    #[test]
    fn apply_abbreviations_replaces_subterm() {
        let inner = f_app_no_eq(senc_sym(), vec![var("a", LSort::Msg), var("b", LSort::Msg)]);
        let outer = f_app_no_eq(senc_sym(), vec![inner.clone(), var("k", LSort::Msg)]);
        let abbrev = var("SE1", LSort::Msg);
        let map = |q: &LNTerm| {
            if q == &inner {
                Some(abbrev.clone())
            } else {
                None
            }
        };
        let out = apply_abbreviations_term(&map as &dyn Fn(&LNTerm) -> Option<LNTerm>, &outer);
        // The top-level senc stays, and so does its second argument, which
        // the map does not cover.  Only the inner senc changes.  A check of
        // `args[0]` alone would accept a rebuild that lost or duplicated the
        // other arguments.
        assert_eq!(
            out,
            f_app_no_eq(senc_sym(), vec![abbrev, var("k", LSort::Msg)])
        );
    }

    // `orderAbbreviationsForJSON` sorts DESCENDING by rendered abbreviation
    // name and then topologically, so an abbreviation used inside another's
    // recursive expansion is listed first: the name sort alone would put
    // `SE2` before `SE1`, and the topological pass moves `SE1` ahead of it.
    #[test]
    fn json_abbrev_order_puts_nested_abbreviation_first() {
        let mut abbrevs = Abbreviations::new();
        // PK1 = senc(a, b) — unrelated to the SE1/SE2 pair below.
        let pk = f_app_no_eq(senc_sym(), vec![var("a", LSort::Msg), var("b", LSort::Msg)]);
        abbrevs.insert(pk.clone(), (var("PK1", LSort::Msg), pk));
        // SE1 = senc(x, y)
        let se1 = f_app_no_eq(senc_sym(), vec![var("x", LSort::Msg), var("y", LSort::Msg)]);
        abbrevs.insert(se1.clone(), (var("SE1", LSort::Msg), se1.clone()));
        // SE2 = senc(SE1, k) — its expansion mentions SE1.
        let se2 = f_app_no_eq(senc_sym(), vec![se1, var("k", LSort::Msg)]);
        abbrevs.insert(
            se2,
            (
                var("SE2", LSort::Msg),
                f_app_no_eq(
                    senc_sym(),
                    vec![var("SE1", LSort::Msg), var("k", LSort::Msg)],
                ),
            ),
        );
        let names: Vec<String> = order_abbreviations_for_json(&abbrevs)
            .into_iter()
            .map(|(_, abbrev, _)| pretty_lnterm(abbrev))
            .collect();
        assert_eq!(names, vec!["PK1", "SE1", "SE2"]);
    }

    // A rule named `Se1` tokenises (via derived `show repr`) to `SE1`, exactly
    // the shape of a generated `senc` abbreviation.  Haskell's `allNames`
    // therefore contains `SE1`, so `abbreviateTerm` skips it and emits `SE2`.
    // This pins that `collect_all_names` feeds the raw rule name into the name
    // set, so the abbreviator skips `SE1` and emits `SE2` (matching HS).
    #[test]
    fn rule_name_blocks_aliasing_abbreviation() {
        use super::super::repr::{GNode, NodeType};
        use crate::fact::{Fact, FactTag, Multiplicity};
        use crate::rule::{ProtoRuleACInstInfo, Rule, RuleAttributes};

        // A senc(...) term long enough to clear the weight>=10 threshold and
        // appearing in two facts so its occurrence count exceeds 1.
        let enc = f_app_no_eq(
            senc_sym(),
            vec![var("plaintext", LSort::Msg), var("key", LSort::Msg)],
        );
        let mk_fact = |name: &str| {
            Fact::new(
                FactTag::Proto(
                    Multiplicity::Linear,
                    tamarin_term::intern::intern_str(name),
                    1,
                ),
                vec![enc.clone()],
            )
        };

        let plain_rule = |rule_name: &str, fact_name: &str| -> RuleACInst {
            Rule::new(
                RuleInfo::Proto(ProtoRuleACInstInfo {
                    name: ProtoRuleName::Stand(tamarin_term::intern::intern_str(rule_name)),
                    attributes: RuleAttributes::default(),
                    loop_breakers: Vec::new(),
                }),
                vec![mk_fact(fact_name)], // premises
                Vec::new(),               // conclusions
                Vec::new(),               // actions
            )
        };

        let mut repr = GraphRepr::new();
        // Rule literally named `Se1` -> contributes token `SE1` to allNames.
        repr.nodes.push(GNode {
            id: LVar::new("i", LSort::Node, 1),
            ty: NodeType::System(plain_rule("Se1", "FactA")),
        });
        // Second node so the senc term occurs twice (occs > 1).
        repr.nodes.push(GNode {
            id: LVar::new("i", LSort::Node, 2),
            ty: NodeType::System(plain_rule("Other", "FactB")),
        });

        let abbrevs = compute_abbreviations(&repr, &AbbreviationOptions::default());
        let name = lookup_abbreviation(&abbrevs, &enc).expect("senc term should be abbreviated");
        // HS skips SE1 (taken by the rule name) and uses SE2.
        assert_eq!(name, &var("SE2", LSort::Msg));
    }

    // `collect_all_names` splits one buffer into words, so the text
    // `dump_fact` writes decides the name set: the fact name and a space,
    // then each term's `pretty_lnterm` spelling and a space.
    #[test]
    fn dump_fact_writes_the_pretty_lnterm_spelling() {
        use crate::fact::{Fact, FactTag, Multiplicity};
        use tamarin_term::function_symbols::{exp_sym, pair_sym};

        let enc = f_app_no_eq(
            senc_sym(),
            vec![var("m", LSort::Msg), var("k", LSort::Fresh)],
        );
        let power = f_app_no_eq(
            exp_sym(),
            vec![var("g", LSort::Msg), var("x", LSort::Fresh)],
        );
        let pair = f_app_no_eq(pair_sym(), vec![enc.clone(), power.clone()]);
        let dump = |terms: Vec<LNTerm>| {
            let fa: LNFact = Fact::new(
                FactTag::Proto(
                    Multiplicity::Linear,
                    tamarin_term::intern::intern_str("St"),
                    terms.len(),
                ),
                terms,
            );
            let mut expected = crate::fact::fact_tag_name(&fa.tag);
            expected.push(' ');
            for t in fa.terms().iter() {
                expected.push_str(&pretty_lnterm(t));
                expected.push(' ');
            }
            let mut dumped = String::new();
            dump_fact(&mut dumped, &fa);
            assert_eq!(dumped, expected);
            dumped
        };
        assert_eq!(dump(vec![]), "St ");
        assert_eq!(dump(vec![enc.clone()]), "St senc(m, ~k) ");
        assert_eq!(dump(vec![power.clone(), enc]), "St g^~x senc(m, ~k) ");
        assert_eq!(dump(vec![pair, power]), "St <senc(m, ~k), g^~x> g^~x ");
    }

    // HS reads a fact's name and the words of its terms from separate places
    // of `show repr`.  A fact name that ran into the word after it would hide
    // a taken name from the check (`St(se1)` as `STSE1`) or invent one
    // (`S(e1)` as `SE1`).  The names below are the ones HS picks.
    #[test]
    fn a_fact_name_is_a_word_of_its_own() {
        use super::super::repr::{GNode, NodeType};
        use crate::fact::{Fact, FactTag, Multiplicity};
        use crate::rule::{ProtoRuleACInstInfo, Rule, RuleAttributes};
        use tamarin_term::intern::intern_str;

        // Long enough to be abbreviated, and in two facts of every graph.
        let enc = f_app_no_eq(
            senc_sym(),
            vec![var("plaintext", LSort::Msg), var("key", LSort::Fresh)],
        );
        let fact = |name: &str, terms: Vec<LNTerm>| -> LNFact {
            let tag = FactTag::Proto(Multiplicity::Linear, intern_str(name), terms.len());
            Fact::new(tag, terms)
        };
        // The abbreviation of `enc` in a graph of one rule that concludes
        // `Seen(enc)`, `Sent(enc)` and `others`.
        let abbreviation = |others: Vec<LNFact>| -> String {
            let mut conclusions = vec![
                fact("Seen", vec![enc.clone()]),
                fact("Sent", vec![enc.clone()]),
            ];
            conclusions.extend(others);
            let info = RuleInfo::Proto(ProtoRuleACInstInfo {
                name: ProtoRuleName::Stand(intern_str("Gen")),
                attributes: RuleAttributes::default(),
                loop_breakers: Vec::new(),
            });
            let mut repr = GraphRepr::new();
            repr.nodes.push(GNode {
                id: LVar::new("i", LSort::Node, 0),
                ty: NodeType::System(Rule::new(info, Vec::new(), conclusions, Vec::new())),
            });
            let abbrevs = compute_abbreviations(&repr, &AbbreviationOptions::default());
            let name = lookup_abbreviation(&abbrevs, &enc).expect("senc term is abbreviated");
            pretty_lnterm(name)
        };
        let msg = |name: &str| var(name, LSort::Msg);

        assert_eq!(abbreviation(vec![]), "SE1");
        // The variable `se1` is taken, also where it follows a fact name.
        assert_eq!(abbreviation(vec![fact("St", vec![msg("se1")])]), "SE2");
        // The fact name `Se1` is taken, also in front of a message variable.
        assert_eq!(abbreviation(vec![fact("Se1", vec![msg("m")])]), "SE2");
        // Neither `S(e1)` nor `S()` followed by `E1(~k)` contains `SE1`.
        assert_eq!(abbreviation(vec![fact("S", vec![msg("e1")])]), "SE1");
        let after_s = fact("E1", vec![var("k", LSort::Fresh)]);
        assert_eq!(abbreviation(vec![fact("S", vec![]), after_s]), "SE1");
    }
}
