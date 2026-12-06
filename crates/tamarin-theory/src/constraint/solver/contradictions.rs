// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of `Theory.Constraint.Solver.Contradictions`: every reason a
//! `System` is contradictory.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::constraint::constraints::NodeId;
use crate::constraint::solver::context::ProofContext;
use crate::constraint::system::{NodeRuleMap, System};

/// Reasons why a `System` is contradictory. Variants match Haskell
/// 1-to-1 so downstream pretty printers can reuse the names.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Contradiction {
    /// The `<` order has a cycle.
    Cyclic,
    /// The subterm constraints form a cycle.
    SubtermCyclic,
    /// Has terms that aren't in normal form modulo theory.
    NonNormalTerms,
    /// Forbidden Exp-down rule instance.
    ForbiddenExp,
    /// Forbidden bilinear pairing rule instance.
    ForbiddenBP,
    /// Has a forbidden KD-fact.
    ForbiddenKD,
    /// Has an impossible chain.
    ImpossibleChain,
    /// Has a forbidden chain.
    ForbiddenChain,
    /// Has a forbidden AC constructor chain.
    ForbiddenACConstrChain,
    /// Conflicting injective-fact instances.
    NonInjectiveFactInstance(NodeId, NodeId, NodeId),
    /// Equation store became false.
    IncompatibleEqs,
    /// `false` appeared in the formula store.
    FormulasFalse,
    /// A term is derived both before and after a learn step.
    SuperfluousLearn(tamarin_term::lterm::LNTerm, NodeId),
    /// There is a node strictly after `last(...)`.
    NodeAfterLast(NodeId, NodeId),
}

/// Collect every contradiction currently witnessed by the system.
pub fn contradictions(
    ctxt: &ProofContext,
    sys: &System,
) -> Result<Vec<Contradiction>, crate::prove::ProveError> {
    collect_contradictions(ctxt, sys, false)
}

/// The head of [`contradictions`], or `None` when the system has none.
///
/// HS consumes its lazy `contradictions` list with `null`/`head`, so checks
/// after the first contradiction are never evaluated; this stops there too.
pub fn first_contradiction(
    ctxt: &ProofContext,
    sys: &System,
) -> Result<Option<Contradiction>, crate::prove::ProveError> {
    Ok(collect_contradictions(ctxt, sys, true)?.into_iter().next())
}

/// [`contradictions`] in HS order; with `first_only` it returns as soon as
/// one contradiction is found.
fn collect_contradictions(
    ctxt: &ProofContext,
    sys: &System,
    first_only: bool,
) -> Result<Vec<Contradiction>, crate::prove::ProveError> {
    let mut out = Vec::new();
    macro_rules! found {
        ($c:expr) => {{
            out.push($c);
            if first_only {
                return Ok(out);
            }
        }};
    }
    // HS-faithful enumeration ORDER (`contradictions`, Contradictions.hs):
    // the returned list's HEAD is the recorded reason, so the push
    // order MUST mirror HS's `asum [...]` exactly:
    //   Cyclic, SubtermCyclic, NonNormalTerms, ForbiddenKD, ImpossibleChain,
    //   ForbiddenExp, ForbiddenBP, ForbiddenChain, IncompatibleEqs,
    //   FormulasFalse, then NonInjectiveFactInstance, then NodeAfterLast.

    // Build Haskell's `rawLessRel = sLessAtoms ++ sEdges ++ unsolvedChains`
    // once for cycle detection and every ordering-dependent check below.
    let ab_adj = sys.build_always_before_adj();
    // 1. Cyclic.
    if tamarin_utils::dag::cyclic_adj(ab_adj.map()) {
        found!(Contradiction::Cyclic);
    }

    // Node-id → rule index shared by the checks below, built on first use.
    let node_rules: std::cell::OnceCell<NodeRuleMap<'_>> = std::cell::OnceCell::new();

    // 2. SubtermCyclic — `isContradictory subtermStore`.
    if sys.subterm_store.is_false() {
        found!(Contradiction::SubtermCyclic);
    }
    // 3. NonNormalTerms.
    if has_non_normal_terms(ctxt, sys)? {
        found!(Contradiction::NonNormalTerms);
    }
    // 4. ForbiddenKD.
    if has_forbidden_kd(sys) {
        found!(Contradiction::ForbiddenKD);
    }
    // 5. ImpossibleChain.
    if has_impossible_chain(ctxt, sys, &node_rules) {
        found!(Contradiction::ImpossibleChain);
    }
    // 6. ForbiddenExp (Contradictions.hs `hasForbiddenExp`).  Drops Exp-down rule
    //    instances whose g is simple, whose MsgVar args are KU-known earlier,
    //    and whose exponent factors are already in the up-premise.  enableDH.
    if ctxt.algebra.maude_sig().enable_dh && has_forbidden_exp(sys, &ab_adj) {
        found!(Contradiction::ForbiddenExp);
    }
    // 7. ForbiddenBP (Contradictions.hs `hasForbiddenBP`).  Drops Pmult-down /
    //    Emap-down rule instances violating BP normal-form (redundant scalars,
    //    simplifiable em-then-exp compositions, Emap tag-order violations).
    //    enableBP.  (Chen_Kudla::key_agreement_reachable relies on this.)
    if ctxt.algebra.maude_sig().enable_bp && has_forbidden_bp(sys) {
        found!(Contradiction::ForbiddenBP);
    }
    // 8. ForbiddenChain.
    if has_forbidden_chain(sys, &ab_adj, &node_rules) {
        found!(Contradiction::ForbiddenChain);
    }
    // 8b. ForbiddenACConstrChain — AC-constructor chain check
    //     (Contradictions.hs `hasForbiddenConstrChain`).
    if has_forbidden_constr_chain(sys, &node_rules) {
        found!(Contradiction::ForbiddenACConstrChain);
    }
    // 9. IncompatibleEqs: `eqsIsFalse sEqStore` (Contradictions.hs).
    if sys.eq_store().is_false() {
        found!(Contradiction::IncompatibleEqs);
    }
    // 10. FormulasFalse — `gfalse ∈ sFormulas` (our `Disj([])`).
    if has_false_formula(sys) {
        found!(Contradiction::FormulasFalse);
    }
    // 11. NonInjectiveFactInstance (×n) — BEFORE NodeAfterLast, matching HS's
    //     list concatenation order in `contradictions` (Contradictions.hs).
    non_injective_fact_instances(ctxt, sys, ab_adj.map(), &node_rules, first_only, &mut out)?;
    if first_only && !out.is_empty() {
        return Ok(out);
    }
    // 12. NodeAfterLast (×n).
    node_after_last(sys, ab_adj.map(), first_only, &mut out);
    Ok(out)
}

/// HS `hasNonNormalTerms` (Contradictions.hs): some candidate subterm of a
/// node fails `nf'` (`nfViaHaskell`, Norm.hs), which needs Maude only to
/// match `[AC]` subterm-rule left-hand sides.  HS runs that match purely,
/// so a failed backend is an error, never "in normal form".
fn has_non_normal_terms(
    ctx: &ProofContext,
    sys: &System,
) -> Result<bool, crate::prove::ProveError> {
    // Without reducible symbols every term is in normal form.
    let sig = ctx.algebra.maude_sig();
    // Proved-only asks the proved normalizer even here.
    if sig.reducible_fun_syms.is_empty() && ctx.algebra.backend().may_decide_normal_forms_in_rust()
    {
        return Ok(false);
    }
    let failed = |error| crate::prove::ProveError::maude("normal-form check", error);
    let irreducible = &sig.irreducible_fun_syms_fast;
    let mut memo = NfMemo::default();

    NF_FACTS.with(|cache| -> Result<bool, crate::prove::ProveError> {
        let mut cache = cache.borrow_mut();
        let cache = cache.for_session(&sig, ctx.algebra.backend());
        for (_, rule) in sys.nodes.iter() {
            for f in rule
                .premises
                .iter()
                .chain(&rule.conclusions)
                .chain(&rule.actions)
            {
                let terms = f.terms_arc();
                let known = cache.knows(terms);
                #[cfg(feature = "nf-fact-cache-check")]
                let known = {
                    let mut fresh = NfMemo::default();
                    let mut any = false;
                    for t in terms.iter() {
                        any |= any_non_nf(&ctx.algebra, &sig, irreducible, &mut fresh, t)
                            .map_err(failed)?;
                    }
                    assert!(
                        !(known && any),
                        "nf fact cache check: a remembered fact has a non-normal term"
                    );
                    false
                };
                if known {
                    continue;
                }
                for t in terms.iter() {
                    if any_non_nf(&ctx.algebra, &sig, irreducible, &mut memo, t).map_err(failed)? {
                        return Ok(true);
                    }
                }
                cache.remember(terms);
            }
            for t in &rule.new_vars {
                if any_non_nf(&ctx.algebra, &sig, irreducible, &mut memo, t).map_err(failed)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    })
}

/// The fact term lists that [`has_non_normal_terms`] found free of
/// non-normal terms, for one signature and backend: the verdict is a pure
/// function of those and the terms (see [`NfMemo`]), and a node's facts are
/// mostly the same `Arc`-shared lists from one system to the next.  An entry
/// is keyed by its list's address and holds the list, so the address cannot
/// be reused by another list while the entry lives; a list rebuilt with the
/// same content is simply checked again.  The cache is per thread and starts
/// over when the signature or backend changes.  It keeps two generations of
/// at most [`NfFacts::LIMIT`] entries each: a full young generation becomes
/// the old one, dropping the previous old one, and a list found in the old
/// generation moves back to the young one.
#[derive(Default)]
struct NfFacts {
    session: Option<(
        std::sync::Arc<tamarin_term::maude_sig::MaudeSig>,
        tamarin_term::algebra_backend::AlgebraBackend,
    )>,
    young: NfLists,
    old: NfLists,
}

type NfLists = tamarin_utils::FastMap<usize, std::sync::Arc<[tamarin_term::lterm::LNTerm]>>;

impl NfFacts {
    const LIMIT: usize = 1 << 12;

    /// This cache for `sig` and `backend`, emptied if it held another's.
    fn for_session(
        &mut self,
        sig: &std::sync::Arc<tamarin_term::maude_sig::MaudeSig>,
        backend: tamarin_term::algebra_backend::AlgebraBackend,
    ) -> &mut Self {
        let same = self
            .session
            .as_ref()
            .is_some_and(|(s, b)| std::sync::Arc::ptr_eq(s, sig) && *b == backend);
        if !same {
            self.young.clear();
            self.old.clear();
            self.session = Some((std::sync::Arc::clone(sig), backend));
        }
        self
    }

    fn key(terms: &std::sync::Arc<[tamarin_term::lterm::LNTerm]>) -> usize {
        std::sync::Arc::as_ptr(terms) as *const tamarin_term::lterm::LNTerm as usize
    }

    /// Whether `terms` is a list found free of non-normal terms.
    fn knows(&mut self, terms: &std::sync::Arc<[tamarin_term::lterm::LNTerm]>) -> bool {
        let key = Self::key(terms);
        if self
            .young
            .get(&key)
            .is_some_and(|held| std::sync::Arc::ptr_eq(held, terms))
        {
            return true;
        }
        match self.old.remove(&key) {
            Some(held) if std::sync::Arc::ptr_eq(&held, terms) => {
                self.insert(key, held);
                true
            }
            _ => false,
        }
    }

    /// Record that `terms` holds no non-normal term.
    fn remember(&mut self, terms: &std::sync::Arc<[tamarin_term::lterm::LNTerm]>) {
        self.insert(Self::key(terms), std::sync::Arc::clone(terms));
    }

    fn insert(&mut self, key: usize, terms: std::sync::Arc<[tamarin_term::lterm::LNTerm]>) {
        if self.young.len() >= Self::LIMIT {
            self.old = std::mem::take(&mut self.young);
        }
        self.young.insert(key, terms);
    }
}

thread_local! {
    static NF_FACTS: std::cell::RefCell<NfFacts> = std::cell::RefCell::new(NfFacts::default());
}

/// Candidate-subterm → NF verdict, for ONE [`has_non_normal_terms`] call.
///
/// The verdict is a pure function of `(signature, term)`: `nfViaHaskell`
/// reads the signature's irreducible set and st-rules and nothing else, and
/// its Maude use is a `match` query with no session state.  The signature is
/// read from the handle once, at the top of `has_non_normal_terms`, and is
/// fixed for the rest of that call, so the term alone is a complete key —
/// and the map dies with the call, so no cross-theory or cross-probe
/// signature change can ever be observed through a stale entry.  `Term`'s
/// `Eq` and `Hash` are both content-based (term.rs), so two separately
/// built copies of one term share an entry.
type NfMemo = tamarin_utils::FastMap<tamarin_term::lterm::LNTerm, bool>;

/// `nf'` on a candidate subterm, answered from `memo` when already seen.
///
/// This is HS's `sortednub` over `maybeNonNormalTerms`
/// (Contradictions.hs): the same candidate recurs
/// across a node's premises and conclusions and across nodes, and on a
/// user-`[AC]` signature each fresh evaluation issues a `struleApplicable`
/// Maude match per Ac-/C-headed st-rule LHS.
fn nf_memoized(
    msig: &tamarin_term::maude_sig::MaudeSig,
    algebra: &tamarin_term::algebra_session::AlgebraSession,
    memo: &mut NfMemo,
    t: &tamarin_term::lterm::LNTerm,
) -> Result<bool, tamarin_term::algebra_session::AlgebraError> {
    if let Some(&hit) = memo.get(t) {
        return Ok(hit);
    }
    let is_nf = tamarin_term::norm::is_normal_on_backend(msig, algebra, t)?;
    memo.insert(t.clone(), is_nf);
    Ok(is_nf)
}

/// Short-circuiting structural walk: the moment a candidate subterm — a
/// variable or a reducible-headed `App` (the `_` arm of
/// `maybe_not_nf_subterms`) — fails the NF check, the system has a
/// non-normal term.  Constants are in NF (on proved-only the proved
/// normalizer is asked about them too); irreducible-headed apps recurse
/// into their args.  This is the boolean OR of `maybeNonNormalTerms` ∘
/// `maybeNotNfSubterms` (Norm.hs) over `nf'` (Norm.hs), but without
/// building the `BTreeSet` of every candidate: the OR needs no ordered
/// candidate list, and [`NfMemo`] carries the dedup.  The check runs
/// through `nf_via_session` — HS's `nf'` runs in the
/// `WithMaude` reader, and the handle is what lets `struleApplicable`
/// AC-match the user-`[AC]` cancellation equations (`xorr(x, x) = zeroo`).
fn any_non_nf(
    algebra: &tamarin_term::algebra_session::AlgebraSession,
    msig: &tamarin_term::maude_sig::MaudeSig,
    irreducible: &tamarin_utils::FastSet<tamarin_term::function_symbols::FunSym>,
    memo: &mut NfMemo,
    t: &tamarin_term::lterm::LNTerm,
) -> Result<bool, tamarin_term::algebra_session::AlgebraError> {
    use tamarin_term::term::Term;
    match t {
        // Constants and bare variables are always in normal form (`go_nf`
        // returns true for every `Lit`), so skip the NF-check call, except
        // on proved-only, which takes no verdict from Rust and asks the
        // proved normalizer about both.
        Term::Lit(_) if algebra.backend().may_decide_normal_forms_in_rust() => Ok(false),
        Term::App(sym, args) if irreducible.contains(sym) => {
            for a in args.iter() {
                if any_non_nf(algebra, msig, irreducible, memo, a)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Ok(!nf_memoized(msig, algebra, memo, t)?),
    }
}

/// `maybeNotNfSubterms` — collect subterms that might not be in
/// normal form.  Constants in NF; irreducible-headed apps recurse
/// into args; anything else (variables OR reducible-headed apps)
/// is returned as a candidate.  Leaving a constant out decides nothing on
/// any backend: [`SubstNfChecker`] asks only about a candidate the
/// substitution changes, and no substitution changes a constant.
///
/// Variables MUST be included — for `SubstNfChecker`'s nf check,
/// a variable `z` becomes a reducible term after the variant subst
/// (e.g. `{z → verify(s,m,pkA)}`).  Without including vars we miss
/// the SplitG variant filter and the picked variant pulls the
/// reducible term into the system unfiltered.
/// Mirrors Haskell `maybeNotNfSubterms` exactly (Norm.hs):
/// the `_` arm catches both `Lit (Var _)` and reducible `FApp`.
///
/// For `has_non_normal_terms` the variable case is harmless:
/// variables are structurally in NF under `nf_via_haskell`, so an
/// included bare variable never triggers a non-normal-term verdict.
fn maybe_not_nf_subterms(
    irreducible: &tamarin_utils::FastSet<tamarin_term::function_symbols::FunSym>,
    t: &tamarin_term::lterm::LNTerm,
    out: &mut std::collections::BTreeSet<tamarin_term::lterm::LNTerm>,
) {
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;
    match t {
        Term::Lit(Lit::Con(_)) => {}
        Term::App(sym, args) if irreducible.contains(sym) => {
            for a in args.iter() {
                maybe_not_nf_subterms(irreducible, a, out);
            }
        }
        _ => {
            out.insert(t.clone());
        }
    }
}

/// The `KD` chain view shared by `has_impossible_chain` and
/// `has_forbidden_chain`: HS `(DnK, t_start) <- kFactView $ nodeConcFact c
/// sys` and `(DnK, t_end) <- kFactView $ nodePremFact p sys`. Gives the
/// premise node's rule with both terms, or `None` when a node or fact is
/// missing or either fact is not a `KD` fact. Each lookup takes the FIRST
/// rule stored for a node id.
fn kd_chain_view<'a>(
    node_rule_map: &NodeRuleMap<'a>,
    c: &crate::constraint::constraints::NodeConc,
    p: &crate::constraint::constraints::NodePrem,
) -> Option<(
    &'a crate::rule::RuleACInst,
    &'a tamarin_term::lterm::LNTerm,
    &'a tamarin_term::lterm::LNTerm,
)> {
    let c_rule = node_rule_map.get(&c.0).copied()?;
    let p_rule = node_rule_map.get(&p.0).copied()?;
    let (KDir::Dn, t_start) = k_fact_view(c_rule.conclusions.get(c.1 .0)?)? else {
        return None;
    };
    let (KDir::Dn, t_end) = k_fact_view(p_rule.premises.get(p.1 .0)?)? else {
        return None;
    };
    Some((p_rule, t_start, t_end))
}

/// `hasImpossibleChain` — port of Haskell's
/// `Theory.Constraint.Solver.Contradictions.hasImpossibleChain`
/// (`Contradictions.hs`).
///
/// For every chain goal `(c, p)`:
///   - Collect the root symbols reachable from `t_start = c`'s
///     KD-conclusion term via deconstruction (`possible_root_syms`).
///   - Collect the possible root symbols of `t_end = p`'s KD-prem
///     term (`possible_end_syms` — the set of root symbols any
///     subterm of `t_end` could have).
///
/// If both sets are determined and don't intersect, the chain
/// can never be solved — declare contradictory.
///
/// The DH/BP-specific cases (FExp/FPMult/FEMap) are handled via
/// `dh_view` and the `viewTerm2` special-cases in `possible_end_syms`
/// / `possible_root_syms` (Contradictions.hs).
fn has_impossible_chain<'a>(
    ctx: &ProofContext,
    sys: &'a System,
    node_rules: &std::cell::OnceCell<NodeRuleMap<'a>>,
) -> bool {
    for (c, p) in sys.unsolved_chains() {
        // The first unsolved chain goal forces the shared map.
        let node_rule_map = node_rules.get_or_init(|| sys.node_rule_map());
        let Some((_, t_start, t_end)) = kd_chain_view(node_rule_map, &c, &p) else {
            continue;
        };
        let poss_opt = possible_root_syms(t_start);
        let Some(poss) = poss_opt else { continue };
        // Haskell:
        //   if pcTrueSubterm
        //      then do req_end <- rootSym t_end
        //              return $ not (req_end `elem` poss)
        //      else do req_end <- possibleEndSyms t_end
        //              return $ null (req_end `intersect` poss)
        // True branch: STRICT — fire if the chain-end's root sym is
        // not among the possible decomposition syms.
        // False branch: LENIENT — fire only if NO subterm sym of the
        // chain-end matches any possible decomposition sym.
        let fires = if ctx.pc_true_subterm {
            match root_sym(t_end) {
                Some(req) => !poss.iter().any(|s| s == &req),
                None => false,
            }
        } else {
            match possible_end_syms(t_end) {
                Some(req) => poss.iter().all(|s| !req.contains(s)),
                None => false,
            }
        };
        if fires {
            return true;
        }
    }
    false
}

/// Determines the root symbol of a term if it can be statically
/// fixed.  Mirrors Haskell's `rootSym`:
///   - `FApp sym _` → `Some(Right sym)`
///   - `Lit _` of sort Msg → `None` (a Msg-var could be anything)
///   - `Lit _` otherwise → `Some(Left sort)` (sort fixes the value)
///
/// Encoding in Rust: we use a tagged enum-like type expressed as
/// an `Option<RootSym>` where RootSym has both branches.
#[derive(Clone, PartialEq, Eq)]
enum RootSym {
    Sym(tamarin_term::function_symbols::FunSym),
    Sort(tamarin_term::lterm::LSort),
}

fn root_sym(t: &tamarin_term::lterm::LNTerm) -> Option<RootSym> {
    use tamarin_term::lterm::LSort;
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;
    match t {
        Term::App(sym, _) => Some(RootSym::Sym(*sym)),
        // HS's guard `Lit _ | sortOfLNTerm t == LSortMsg -> Nothing`
        // (Contradictions.hs) drops every message-sorted literal, constants
        // (`sortOfName`, LTerm.hs) included.
        Term::Lit(l) => {
            let s = match l {
                Lit::Var(v) => v.sort,
                Lit::Con(n) => tamarin_term::lterm::sort_of_name(n),
            };
            (s != LSort::Msg).then_some(RootSym::Sort(s))
        }
    }
}

/// Match DH-special cases (`FExp`, `FPMult`, `FEMap`) of HS's
/// `viewTerm2`.  Returns one of:
///   - `Some(DhKind::Exp(base))`: term is `exp(base, _)` — caller
///     should recurse into `base` only (the exponent isn't reachable
///     via subterm decomposition).
///   - `Some(DhKind::PMult(scalar_base))`: term is `pmult(_, base)` —
///     recurse into `base` only, prepend `[exp, pmult, emap]`.
///   - `Some(DhKind::EMap)`: term is `em(_, _)` — return `[emap]`.
///   - `None`: not a DH-special form; fall back to generic walk.
fn dh_view(t: &tamarin_term::lterm::LNTerm) -> Option<DhView<'_>> {
    use tamarin_term::function_symbols::{CSym, FunSym};
    use tamarin_term::term::Term;
    if let Term::App(sym, args) = t {
        match sym {
            FunSym::NoEq(s) if s.is_exp_sym() && args.len() == 2 => Some(DhView::Exp(&args[0])),
            FunSym::NoEq(s) if s.is_pmult_sym() && args.len() == 2 => Some(DhView::PMult(&args[1])),
            FunSym::C(CSym::EMap) => Some(DhView::EMap),
            _ => None,
        }
    } else {
        None
    }
}

enum DhView<'a> {
    Exp(&'a tamarin_term::lterm::LNTerm),
    PMult(&'a tamarin_term::lterm::LNTerm),
    EMap,
}

/// `possibleEndSyms`: HS-faithful port using `viewTerm2` to apply DH-
/// special cases (FExp/FPMult/FEMap).  Mirrors `possibleEndSyms` in
/// Contradictions.hs (defined locally inside `hasImpossibleChain`).
fn possible_end_syms(t: &tamarin_term::lterm::LNTerm) -> Option<Vec<RootSym>> {
    use tamarin_term::function_symbols::{exp_sym, pmult_sym, CSym, FunSym};
    use tamarin_term::term::Term;
    // HS `viewTerm2` special cases first:
    match dh_view(t) {
        Some(DhView::Exp(base)) => {
            // ((Right (NoEq expSym)):) <$> possibleEndSyms a
            let mut out = vec![RootSym::Sym(FunSym::NoEq(exp_sym()))];
            let rest = possible_end_syms(base)?;
            out.extend(rest);
            return Some(out);
        }
        Some(DhView::PMult(base)) => {
            // ((Right <$> [NoEq expSym, NoEq pmultSym, C EMap])++) <$> possibleEndSyms a
            let mut out = vec![
                RootSym::Sym(FunSym::NoEq(exp_sym())),
                RootSym::Sym(FunSym::NoEq(pmult_sym())),
                RootSym::Sym(FunSym::C(CSym::EMap)),
            ];
            let rest = possible_end_syms(base)?;
            out.extend(rest);
            return Some(out);
        }
        Some(DhView::EMap) => {
            return Some(vec![RootSym::Sym(FunSym::C(CSym::EMap))]);
        }
        None => {}
    }
    // Generic (non-DH) case.  HS:
    //   _ -> case viewTerm t of
    //          Lit _ -> (:[]) <$> rootSym t
    //          FApp o args -> ((Right o):) . concat <$> mapM possibleEndSyms args
    let head = root_sym(t)?;
    match t {
        Term::App(_, args) => {
            let mut out = vec![head];
            for a in args.iter() {
                let sub = possible_end_syms(a)?;
                out.extend(sub);
            }
            Some(out)
        }
        Term::Lit(_) => Some(vec![head]),
    }
}

/// `possibleRootSyms`: HS-faithful port using `viewTerm2` to apply DH-
/// special cases.  Mirrors `possibleRootSyms` in Contradictions.hs
/// (defined locally inside `hasImpossibleChain`).  Returns `Some([])`
/// (no possible decomposition) when the term cannot contain fresh
/// names or private functions — equivalent to
/// `isForbiddenDeconstruction`.
fn possible_root_syms(t: &tamarin_term::lterm::LNTerm) -> Option<Vec<RootSym>> {
    use tamarin_term::function_symbols::{exp_sym, pmult_sym, CSym, FunSym};
    use tamarin_term::term::Term;
    if never_contains_fresh_priv(t) {
        return Some(Vec::new());
    }
    // HS `viewTerm2` special cases first:
    match dh_view(t) {
        Some(DhView::Exp(base)) => {
            let mut out = vec![RootSym::Sym(FunSym::NoEq(exp_sym()))];
            let rest = possible_root_syms(base)?;
            out.extend(rest);
            return Some(out);
        }
        Some(DhView::PMult(base)) => {
            let mut out = vec![
                RootSym::Sym(FunSym::NoEq(exp_sym())),
                RootSym::Sym(FunSym::NoEq(pmult_sym())),
                RootSym::Sym(FunSym::C(CSym::EMap)),
            ];
            let rest = possible_root_syms(base)?;
            out.extend(rest);
            return Some(out);
        }
        Some(DhView::EMap) => {
            return Some(vec![RootSym::Sym(FunSym::C(CSym::EMap))]);
        }
        None => {}
    }
    // Generic case.
    let head = root_sym(t)?;
    match t {
        Term::App(_, args) => {
            let mut out = vec![head];
            for a in args.iter() {
                let sub = possible_root_syms(a)?;
                out.extend(sub);
            }
            Some(out)
        }
        Term::Lit(_) => Some(vec![head]),
    }
}

/// HS `hasForbiddenKD` (Contradictions.hs): a `KD(t)` conclusion where
/// `neverContainsFreshPriv t` (no private symbol, every literal of sort Pub,
/// Nat or Node), so the adversary could have built `t` instead. Haskell skips
/// it when `sDiffSystem` is set.
///
/// Current limitation: `sys.side` is not Haskell's `sDiffSystem` flag.
/// Trace systems have no side and run this check; implementing diff mode
/// requires a separate system-mode flag.
fn has_forbidden_kd(sys: &System) -> bool {
    use crate::fact::FactTag;
    if sys.side.is_some() {
        return false;
    }
    for (_, rule) in sys.nodes.iter() {
        for fa in &rule.conclusions {
            if !matches!(fa.tag, FactTag::Kd) {
                continue;
            }
            let Some(t) = fa.terms().first() else {
                continue;
            };
            if never_contains_fresh_priv(t) {
                return true;
            }
        }
    }
    false
}

/// True iff no instance of `t` can ever contain fresh names or
/// private function symbols.  Walks the term; rejects Msg/Fresh
/// literals (they could instantiate to anything) and any private
/// function symbol.
fn never_contains_fresh_priv(t: &tamarin_term::lterm::LNTerm) -> bool {
    use tamarin_term::lterm::{LSort, NameTag};
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;
    match t {
        Term::Lit(Lit::Var(v)) => !matches!(v.sort, LSort::Msg | LSort::Fresh),
        Term::Lit(Lit::Con(n)) => !matches!(n.tag, NameTag::Fresh),
        Term::App(sym, args) => {
            // Reject if the head is a private function symbol.
            if sym.is_private() {
                return false;
            }
            args.iter().all(never_contains_fresh_priv)
        }
    }
}

/// `hasForbiddenConstrChain` — port of Haskell's
/// `Theory.Constraint.Solver.Contradictions.hasForbiddenConstrChain`.
///
/// Detects non-normal chains linking two instances of the SAME AC-symbol
/// construction rule where the connected component contains at least two
/// "trivial" instances (a premise that is a plain msg-var KU fact, or the
/// same AC symbol applied to only msg-vars).  Union-find over the
/// `LessAtom … Adversary` edges between AC-constructor nodes whose
/// conclusion feeds the other's premise, run to a fixpoint.
fn has_forbidden_constr_chain<'a>(
    sys: &'a System,
    node_rules: &std::cell::OnceCell<NodeRuleMap<'a>>,
) -> bool {
    use crate::constraint::constraints::Reason;
    use crate::rule::is_ac_constr_rule;

    // Every candidate pair comes from an `Adversary` less-atom whose two
    // endpoints both carry AC-constructor rules, so lacking either one
    // `extracted` is empty and the fixpoint below cannot report a chain.  This
    // runs on every solver step, so bail out before touching the eq-store.
    if sys
        .less_atoms
        .iter()
        .all(|la| la.reason != Reason::Adversary)
    {
        return false;
    }
    if !sys.nodes.iter().any(|n| is_ac_constr_rule(&n.1).is_some()) {
        return false;
    }

    ac_constr_chain_fixpoint(&extract_ac_constr_pairs(sys, node_rules))
}

/// One `extractNodesAndRules` hit: the two linked node ids, each node's
/// (eq-store-substituted) premises, and the AC symbol both rules construct.
///
/// HS carries the whole `RuleACInst` at each endpoint; the fixpoint only ever
/// reads `rPrems`, so the pair holds those directly.
type AcConstrPair = (
    NodeId,
    Vec<crate::fact::LNFact>,
    NodeId,
    Vec<crate::fact::LNFact>,
    tamarin_term::function_symbols::FunSym,
);

/// `extractNodesAndRules` over `sLessAtoms`: for each `LessAtom n1 n2
/// Adversary` where both nodes carry AC-constructor rules of the same symbol
/// and r1's (single) conclusion appears among r2's premises, record the two
/// nodes' (substituted) premises and the symbol.
///
/// Both endpoints resolve through the pass-shared `node_rule_map` index (forced
/// here, i.e. AFTER [`has_forbidden_constr_chain`]'s early-outs, so the non-AC
/// fast path never builds it) — it is only `.get()`-ed, and it keeps the FIRST
/// rule per id, so it answers exactly as `node_rule_safe` does.
fn extract_ac_constr_pairs<'a>(
    sys: &'a System,
    node_rules: &std::cell::OnceCell<NodeRuleMap<'a>>,
) -> Vec<AcConstrPair> {
    use crate::constraint::constraints::Reason;
    use crate::rule::is_ac_constr_rule;

    let node_rules = node_rules.get_or_init(|| sys.node_rule_map());
    sys.less_atoms
        .iter()
        .filter_map(|la| {
            if la.reason != Reason::Adversary {
                return None;
            }
            let n1 = la.smaller;
            let n2 = la.larger;
            let r1 = node_rules.get(&n1).copied()?;
            let r2 = node_rules.get(&n2).copied()?;
            let name1 = is_ac_constr_rule(r1)?;
            let name2 = is_ac_constr_rule(r2)?;
            if name1 != name2 {
                return None;
            }
            let conc = r1.conclusions.first()?;
            if r2.premises.contains(conc) {
                Some((n1, r1.premises.clone(), n2, r2.premises.clone(), name1))
            } else {
                None
            }
        })
        .collect()
}

/// `fst finalMap`: `initialMap` plus the union-find fold
/// `fixpoint (\x -> foldr updateMap x extractedNodesAndRules) (False, initialMap)`.
///
/// True as soon as one component has accumulated two trivial instances.
fn ac_constr_chain_fixpoint(extracted: &[AcConstrPair]) -> bool {
    use tamarin_term::function_symbols::FunSym;

    // A node's union-find entry: its component root, the trivial instances
    // accumulated under that root, and the component's AC symbol.
    type NodeInfo = (NodeId, BTreeSet<NodeId>, FunSym);

    // `trivial r n iden`: the singleton {iden} iff some premise of `r` is a
    // trivial or nearly-trivial (same-symbol) KU fact.
    let trivial = |prems: &[crate::fact::LNFact], n: &FunSym, iden: NodeId| -> BTreeSet<NodeId> {
        if prems.iter().any(|fa| {
            crate::fact::is_trivial_ku_fact(fa) || crate::fact::is_nearly_trivial_ku_fact(n, fa)
        }) {
            BTreeSet::from([iden])
        } else {
            BTreeSet::new()
        }
    };

    // `initialMap`: every endpoint maps to (itself, its trivial set, symbol).
    let mut map: BTreeMap<NodeId, NodeInfo> = BTreeMap::new();
    for (n1, p1, n2, p2, n) in extracted {
        map.insert(*n1, (*n1, trivial(p1, n, *n1), *n));
        map.insert(*n2, (*n2, trivial(p2, n, *n2), *n));
    }

    // `finalMap = fixpoint (\x -> foldr updateMap x extracted) (False, initialMap)`.
    let mut found = false;
    loop {
        // Pre-pass value of every entry this pass writes (`None` = key absent).
        // Entries no insert touched cannot differ, so testing just these against
        // the map decides the whole-map `==` the fixpoint needs — and a pass
        // that writes an entry back to the value it started with still counts
        // as unchanged, exactly as a full comparison would have it.
        let mut before: BTreeMap<NodeId, Option<NodeInfo>> = BTreeMap::new();
        // `foldr` walks the list right-to-left.
        for (a, _, b, _, n) in extracted.iter().rev() {
            if found {
                break;
            }
            let (Some((_, t1, _)), Some((c, t2, n2))) = (map.get(a).cloned(), map.get(b).cloned())
            else {
                continue;
            };
            if *n != n2 {
                continue;
            }
            let mut nodes = map
                .get(&c)
                .map(|(_, t3, _)| t3.clone())
                .expect("ac_constr_chain_fixpoint: root must be mapped");
            nodes.extend(t1.iter().copied());
            nodes.extend(t2.iter().copied());
            if nodes.len() >= 2 {
                found = true;
            }
            // HS `M.insert c … $ M.insert b … $ M.insert a … m` applies
            // right-to-left, so when `b == c` (the root itself) the
            // root's accumulated `nodes` entry must win — insert it LAST.
            for (k, v) in [(*a, (c, t1, n2)), (*b, (c, t2, n2)), (c, (c, nodes, n2))] {
                let old = map.insert(k, v);
                before.entry(k).or_insert(old);
            }
        }
        // Once `found` is set the loop above breaks on its first statement, so
        // no later pass can touch the map or the verdict.
        if found || before.iter().all(|(k, v)| map.get(k) == v.as_ref()) {
            return found;
        }
    }
}

/// HS `hasForbiddenChain` (Contradictions.hs): an unsolved chain that starts
/// at a message variable, does not end in `IEquality`, and whose start term
/// is already a `KU` action before the chain start.
fn has_forbidden_chain<'a>(
    sys: &'a System,
    ab_adj: &crate::constraint::system::PrebuiltAdj,
    node_rules: &std::cell::OnceCell<NodeRuleMap<'a>>,
) -> bool {
    use tamarin_term::lterm::is_msg_var;

    // The `alwaysBefore` adjacency (`ab_adj`) is built once by the caller
    // (`contradictions`) and shared across all ordering checks; queried here
    // via `always_before_with` in the chain/node/goal loops below.
    for (c, p) in sys.unsolved_chains() {
        let node_rule_map = node_rules.get_or_init(|| sys.node_rule_map());
        let Some((p_rule, t_start, _)) = kd_chain_view(node_rule_map, &c, &p) else {
            continue;
        };
        // (1) Chain starts at a message variable.
        if !is_msg_var(t_start) {
            continue;
        }
        // (2) End rule is not IEquality.
        if matches!(
            &p_rule.info,
            crate::rule::RuleInfo::Intr(crate::rule::IntrRuleACInfo::IEquality)
        ) {
            continue;
        }
        // (3) Some KU(t_start) action precedes the chain start (HS
        // `allKUActions`, whose order `any` does not see). Only a KU of
        // exactly `t_start` counts.
        if sys
            .ku_actions()
            .any(|(id, _, t)| t == t_start && sys.always_before_with(ab_adj, &id, &c.0))
        {
            return true;
        }
    }
    false
}

/// HS-faithful port of `hasForbiddenExp`
/// (`Theory.Constraint.Solver.Contradictions`).
///
/// Detects an `Exp-down` (d_exp) rule instance whose conclusion is
/// not allowed in a normal dependency graph.
///
/// The check: for each node whose rule has shape
///   [ KD(p1 :: exp(_, _)), KU(b) ] -> [ KD(conc) ]
/// the rule is forbidden iff
///   (1) conc has shape `KD(exp(g, c))` AND
///       - `g` is simple (no fresh names/vars, no private syms)
///       - all `MsgVar` args of `g` are KU-known earlier than `i`
///       - every non-inverse factor of `c` is already a factor of `b`
///         (`niFactors c \\ niFactors b == []`)
///   OR
///   (2) conc has shape `KD(g)` (not an exp) AND
///       - `g` is simple
///       - all `MsgVar` args of `g` are KU-known earlier than `i`
fn has_forbidden_exp(sys: &System, ab_adj: &crate::constraint::system::PrebuiltAdj) -> bool {
    use crate::constraint::solver::goals::is_simple_term;
    use crate::rule::{IntrRuleACInfo, RuleInfo};
    use tamarin_term::function_symbols::FunSym;
    use tamarin_term::lterm::{frees, is_msg_var, LNTerm};
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;

    // `niFactors` / multiset-subset are shared at module scope
    // (`ni_factors` / `ni_factors_subset`).

    // `kFactView` is shared at module scope (returns `KDir`/term).
    // HS `viewTerm2 -> FExp`: `expSym` itself.
    fn view_exp(t: &LNTerm) -> Option<(&LNTerm, &LNTerm)> {
        if let Term::App(FunSym::NoEq(s), args) = t
            && s.is_exp_sym()
            && args.len() == 2
        {
            return Some((&args[0], &args[1]));
        }
        None
    }

    let all_ku = sys.all_ku_actions();

    // The `alwaysBefore` adjacency (`ab_adj`) is built once by the caller
    // (`contradictions`) and shared across all ordering checks; queried here
    // via `always_before_with` in the node loop and the `earlier_msg_vars`
    // scan below.
    // Mirror HS `forbiddenDExp` exactly.
    for (i, ru) in sys.nodes.iter() {
        // Only intruder DestrRules can be exp-down; cheap pre-filter.
        if !matches!(&ru.info, RuleInfo::Intr(IntrRuleACInfo::DestrRule { .. })) {
            continue;
        }
        if ru.premises.len() != 2 {
            continue;
        }
        if ru.conclusions.len() != 1 {
            continue;
        }
        let p1 = &ru.premises[0];
        let p2 = &ru.premises[1];
        let conc = &ru.conclusions[0];

        let (dt1, p1_term) = match k_fact_view(p1) {
            Some(x) => x,
            None => continue,
        };
        if dt1 != KDir::Dn {
            continue;
        }
        if view_exp(p1_term).is_none() {
            continue;
        }
        let (dt2, b) = match k_fact_view(p2) {
            Some(x) => x,
            None => continue,
        };
        if dt2 != KDir::Up {
            continue;
        }

        let (dtc, conc_term) = match k_fact_view(conc) {
            Some(x) => x,
            None => continue,
        };
        if dtc != KDir::Dn {
            continue;
        }

        // The "earlier MsgVars" set: KU-known terms which are MsgVars
        // whose node `j` is `alwaysBefore` `i`.
        let earlier_msg_vars = || -> Vec<LNTerm> {
            let mut out = Vec::new();
            for (j, _, t) in &all_ku {
                if !is_msg_var(t) {
                    continue;
                }
                if sys.always_before_with(ab_adj, j, i) {
                    out.push((*t).clone());
                }
            }
            out
        };
        let all_msg_vars_known_earlier = |g: &LNTerm| -> bool {
            let mvs = earlier_msg_vars();
            // `varTerm <$> frees g` then keep only MsgVars.
            for v in frees(g) {
                let vt: LNTerm = Term::Lit(Lit::Var(v));
                if !is_msg_var(&vt) {
                    continue;
                }
                if !mvs.contains(&vt) {
                    return false;
                }
            }
            true
        };

        let forbidden = if let Some((g, c)) = view_exp(conc_term) {
            // (1) conc = exp(g, c): g simple + all msg vars known earlier
            //     + niFactors c \\ niFactors b == []
            if !is_simple_term(g) || !all_msg_vars_known_earlier(g) {
                false
            } else {
                // niFactors c \\ niFactors b == [] (multiset subset).
                ni_factors_subset(c, b)
            }
        } else {
            // (2) conc = g (not exp-shaped)
            is_simple_term(conc_term) && all_msg_vars_known_earlier(conc_term)
        };

        if forbidden {
            return true;
        }
    }
    false
}

/// `hasForbiddenBP` — port of Haskell's
/// `Theory.Constraint.Solver.Contradictions.hasForbiddenBP`
/// (`Contradictions.hs`).  Gated on `enableBP` at the caller.
///
/// Detects three non-normal bilinear-pairing rule instance patterns:
///   1. `isForbiddenDPMult`: `Pmult-down` with redundant scalar
///      (Contradictions.hs `isForbiddenDPMult`).
///   2. `isForbiddenDEMap`:  `Emap-down` → `Exp-down` simplifiable
///      composition (Contradictions.hs `isForbiddenDEMap`).
///   3. `isForbiddenDEMapOrder`: `Emap-down` premise ordering
///      violating tag-priority normal form
///      (Contradictions.hs `isForbiddenDEMapOrder`).
///
/// First found case suffices to flag the system contradictory.
fn has_forbidden_bp(sys: &System) -> bool {
    if sys.nodes.iter().any(|(_, ru)| is_forbidden_d_pmult(ru)) {
        return true;
    }
    if sys
        .nodes
        .iter()
        .any(|(i, ru)| is_forbidden_d_emap(sys, i, ru))
    {
        return true;
    }
    if sys
        .nodes
        .iter()
        .any(|(i, ru)| is_forbidden_d_emap_order(sys, i, ru))
    {
        return true;
    }
    false
}

/// `isForbiddenDPMult` — Contradictions.hs.
///
/// A `Pmult-down` rule of shape `[KD(pmult(s,p)), KU(b)] → [KD(pmult(c,p))]`
/// is forbidden when:
///   - `p` never contains fresh/private terms, AND
///   - every non-inverse factor of `c` is also a non-inverse factor of `b`.
fn is_forbidden_d_pmult<I>(
    ru: &crate::rule::Rule<crate::rule::RuleInfo<I, crate::rule::IntrRuleACInfo>>,
) -> bool {
    if ru.premises.len() != 2 {
        return false;
    }
    if ru.conclusions.len() != 1 {
        return false;
    }

    let p1 = &ru.premises[0];
    let p2 = &ru.premises[1];
    let conc = &ru.conclusions[0];

    // p1 = KD(pmult(_, p))
    let (dt1, p1_term) = match k_fact_view(p1) {
        Some(x) => x,
        None => return false,
    };
    if dt1 != KDir::Dn {
        return false;
    }
    // Only p1's SHAPE matters here; HS matches `(DnK, FPMult _ _)` and
    // binds neither component.
    if bp_view_pmult(p1_term).is_none() {
        return false;
    }
    // p2 = KU(b)
    let (dt2, b) = match k_fact_view(p2) {
        Some(x) => x,
        None => return false,
    };
    if dt2 != KDir::Up {
        return false;
    }
    // conc = KD(pmult(c, p))
    let (dtc, conc_term) = match k_fact_view(conc) {
        Some(x) => x,
        None => return false,
    };
    if dtc != KDir::Dn {
        return false;
    }
    let (c, p_conc) = match bp_view_pmult(conc_term) {
        Some(x) => x,
        None => return false,
    };

    // HS `isForbiddenDPMult` (Contradictions.hs) gates ONLY on the
    // structural shape checked above (`[p1,p2]`/`[conc]`, `(DnK, FPMult _ _)`
    // for p1, `(UpK, b)` for p2, `(DnK, FPMult c p)` for conc) — there is no
    // `isDPMultRule` guard (contrast isForbiddenDEMap/Order which DO guard).
    if !never_contains_fresh_priv(p_conc) {
        return false;
    }
    ni_factors_subset(c, b)
}

/// `isForbiddenDEMap` — Contradictions.hs.
///
/// A `dExp` rule whose first premise's provider is a `dEMap` rule
/// instance, where the EMap's `[s]P / [r]Q` premises are
/// "overcomplicated" relative to the `dExp`'s `ke` exponent.
fn is_forbidden_d_emap(
    sys: &System,
    i: &crate::constraint::constraints::NodeId,
    ru_exp: &crate::rule::Rule<
        crate::rule::RuleInfo<crate::rule::ProtoRuleACInstInfo, crate::rule::IntrRuleACInfo>,
    >,
) -> bool {
    use crate::rule::is_d_emap_rule;
    use crate::rule::is_d_exp_rule;
    use crate::rule::PremIdx;
    if !is_d_exp_rule(ru_exp) {
        return false;
    }
    if ru_exp.premises.len() != 2 {
        return false;
    }

    // ke_f := premIdx 1 of the dExp rule
    let ke_f = &ru_exp.premises[1];
    let (dt_ke, ke) = match k_fact_view(ke_f) {
        Some(x) => x,
        None => return false,
    };
    if dt_ke != KDir::Up {
        return false;
    }

    // Find the edge ((ns,_) → (i, PremIdx 0)) i.e. the rule providing
    // the dExp's first premise (the dEMap rule).
    let edge_ns = sys.edges.iter().find_map(|e| {
        if e.tgt.0 == *i && e.tgt.1 == PremIdx(0) {
            Some(e.src.0)
        } else {
            None
        }
    });
    let Some(ns) = edge_ns else {
        return false;
    };
    let Some(ru_emap) = sys.node_rule_safe(&ns) else {
        return false;
    };
    if !is_d_emap_rule(ru_emap) {
        return false;
    }
    if ru_emap.premises.len() != 2 {
        return false;
    }

    let sp_f = &ru_emap.premises[0];
    let rq_f = &ru_emap.premises[1];
    let (dt_sp, sp_term) = match k_fact_view(sp_f) {
        Some(x) => x,
        None => return false,
    };
    if dt_sp != KDir::Dn {
        return false;
    }
    let (s_sc, p_pt) = match bp_view_pmult(sp_term) {
        Some(x) => x,
        None => return false,
    };
    let (dt_rq, rq_term) = match k_fact_view(rq_f) {
        Some(x) => x,
        None => return false,
    };
    if dt_rq != KDir::Dn {
        return false;
    }
    let (r_sc, q_pt) = match bp_view_pmult(rq_term) {
        Some(x) => x,
        None => return false,
    };

    bp_over_complicated(s_sc, p_pt, ke) || bp_over_complicated(r_sc, q_pt, ke)
}

/// `isForbiddenDEMapOrder` — Contradictions.hs.
///
/// For a `dEMap` rule instance whose conclusion has the canonical
/// shape `KD(exp(em(p,q), Mult([s,r])))`, find the two protocol
/// rules feeding its premises (through an intermediate `IRecv`).
/// Forbidden iff the first protocol rule's fact tags are strictly
/// greater than the second's (normal-form fact-tag ordering).
fn is_forbidden_d_emap_order(
    sys: &System,
    i: &crate::constraint::constraints::NodeId,
    ru: &crate::rule::Rule<
        crate::rule::RuleInfo<crate::rule::ProtoRuleACInstInfo, crate::rule::IntrRuleACInfo>,
    >,
) -> bool {
    use crate::rule::{is_d_emap_rule, PremIdx};
    use tamarin_term::function_symbols::{AcSym, CSym, FunSym};
    use tamarin_term::term::Term;
    if !is_d_emap_rule(ru) {
        return false;
    }
    if ru.premises.len() != 2 {
        return false;
    }
    if ru.conclusions.len() != 1 {
        return false;
    }

    let f_p0 = &ru.premises[0];
    let f_p1 = &ru.premises[1];
    let f_c0 = &ru.conclusions[0];

    let (dt0, t0) = match k_fact_view(f_p0) {
        Some(x) => x,
        None => return false,
    };
    if dt0 != KDir::Dn {
        return false;
    }
    let (s_sc, p_pt) = match bp_view_pmult(t0) {
        Some(x) => x,
        None => return false,
    };

    let (dt1, t1) = match k_fact_view(f_p1) {
        Some(x) => x,
        None => return false,
    };
    if dt1 != KDir::Dn {
        return false;
    }
    let (r_sc, q_pt) = match bp_view_pmult(t1) {
        Some(x) => x,
        None => return false,
    };

    let (dtc, tc) = match k_fact_view(f_c0) {
        Some(x) => x,
        None => return false,
    };
    if dtc != KDir::Dn {
        return false;
    }

    // tc = exp(em(p', q'), Mult([s', r', ...]))
    let (em_t, mult_arg) = match tc {
        Term::App(FunSym::NoEq(s), args) if s.is_exp_sym() && args.len() == 2 => {
            (&args[0], &args[1])
        }
        _ => return false,
    };
    let (p_p, q_p) = match em_t {
        Term::App(FunSym::C(CSym::EMap), args) if args.len() == 2 => (&args[0], &args[1]),
        _ => return false,
    };
    let mult_args: Vec<tamarin_term::lterm::LNTerm> = match mult_arg {
        Term::App(FunSym::Ac(AcSym::Mult), args) => args.iter().cloned().collect(),
        _ => return false,
    };

    // guard ((p,q) == (p',q') || (p,q) == (q',p'))
    let ok_pair = (p_pt == p_p && q_pt == q_p) || (p_pt == q_p && q_pt == p_p);
    if !ok_pair {
        return false;
    }
    // && (mult_args \\ [s,r] == [])  — every mult_arg appears among [s,r]
    let mut remaining: Vec<tamarin_term::lterm::LNTerm> = vec![s_sc.clone(), r_sc.clone()];
    for a in &mult_args {
        let Some(pos) = remaining.iter().position(|x| x == a) else {
            return false;
        };
        remaining.remove(pos);
    }
    // remaining can be non-empty (HS only checks mult_args ⊆ [s,r]).

    // For each premise of i, follow edge backwards through IRecv to
    // the protocol rule.
    let lookup_prem_provider = |k: &crate::constraint::constraints::NodeId,
                                pi: PremIdx|
     -> Option<crate::constraint::constraints::NodeId> {
        sys.edges.iter().find_map(|e| {
            if e.tgt.0 == *k && e.tgt.1 == pi {
                Some(e.src.0)
            } else {
                None
            }
        })
    };
    let j1 = lookup_prem_provider(i, PremIdx(0));
    let j2 = lookup_prem_provider(i, PremIdx(1));
    let (Some(j1), Some(j2)) = (j1, j2) else {
        return false;
    };

    let ru_proto1 = lookup_prem_provider(&j1, PremIdx(0)).and_then(|n| sys.node_rule_safe(&n));
    let ru_proto2 = lookup_prem_provider(&j2, PremIdx(0)).and_then(|n| sys.node_rule_safe(&n));
    let (Some(rp1), Some(rp2)) = (ru_proto1, ru_proto2) else {
        return false;
    };

    // isStandRule: standard protocol rule (not Intr/Fresh/Pub).
    use crate::rule::{ProtoRuleACInstInfo, ProtoRuleName, RuleInfo};
    let is_stand = |r: &crate::rule::Rule<
        RuleInfo<ProtoRuleACInstInfo, crate::rule::IntrRuleACInfo>,
    >|
     -> bool {
        match &r.info {
            RuleInfo::Proto(p) => matches!(p.name, ProtoRuleName::Stand(_)),
            _ => false,
        }
    };
    if !is_stand(rp1) || !is_stand(rp2) {
        return false;
    }

    // factTags ruProto1 > factTags ruProto2
    //   where factTags ru = map (map factTag) [rPrems ru, rConcs ru, rActs ru]
    // HS compares a list-OF-lists, so each fact group is a distinct inner
    // list whose length is significant — they must NOT be flattened into a
    // single sequence (that would cross group boundaries). Build
    // `[[prem tags], [conc tags], [act tags]]` and compare lexicographically.
    let tags_of = |r: &crate::rule::Rule<
        RuleInfo<ProtoRuleACInstInfo, crate::rule::IntrRuleACInfo>,
    >|
     -> Vec<Vec<crate::fact::FactTag>> {
        vec![
            r.premises.iter().map(|f| f.tag).collect(),
            r.conclusions.iter().map(|f| f.tag).collect(),
            r.actions.iter().map(|f| f.tag).collect(),
        ]
    };
    tags_of(rp1) > tags_of(rp2)
}

/// `kFactView`: returns (KDir, term) for KU / KD facts.
/// `KDir::Up` = KU (constructible), `KDir::Dn` = KD (destruction).
/// Shared by `has_forbidden_exp`, the BP contradiction checks and
/// `kd_chain_view`.
#[derive(Copy, Clone, PartialEq, Eq)]
enum KDir {
    Up,
    Dn,
}
fn k_fact_view(fa: &crate::fact::LNFact) -> Option<(KDir, &tamarin_term::lterm::LNTerm)> {
    use crate::fact::FactTag;
    if fa.arity() != 1 {
        return None;
    }
    match fa.tag {
        FactTag::Ku => Some((KDir::Up, &fa.terms()[0])),
        FactTag::Kd => Some((KDir::Dn, &fa.terms()[0])),
        _ => None,
    }
}

/// View `pmult(scalar, point)` — returns `(scalar, point)`.  HS
/// `viewTerm2 -> FPMult`: `pmultSym` itself.
fn bp_view_pmult(
    t: &tamarin_term::lterm::LNTerm,
) -> Option<(&tamarin_term::lterm::LNTerm, &tamarin_term::lterm::LNTerm)> {
    use tamarin_term::function_symbols::FunSym;
    use tamarin_term::term::Term;
    if let Term::App(FunSym::NoEq(s), args) = t
        && s.is_pmult_sym()
        && args.len() == 2
    {
        return Some((&args[0], &args[1]));
    }
    None
}

/// `niFactors`: HS Term/LTerm.hs.  The non-inverse factors of a
/// term.  `Mult(ts...)` → concat-map ni_factors; `Inv(t)` → ni_factors t;
/// else `[t]` (`viewTerm2`, so `Inv` is `invSym` itself).  Shared by
/// `has_forbidden_exp` and the BP checks.
fn ni_factors(t: &tamarin_term::lterm::LNTerm) -> Vec<tamarin_term::lterm::LNTerm> {
    use tamarin_term::function_symbols::{AcSym, FunSym};
    use tamarin_term::term::{is_inverse, Term};
    match t {
        Term::App(FunSym::Ac(AcSym::Mult), args) => {
            let mut out = Vec::new();
            for a in args.iter() {
                out.extend(ni_factors(a));
            }
            out
        }
        Term::App(_, args) if is_inverse(t) => ni_factors(&args[0]),
        _ => vec![t.clone()],
    }
}

/// `niFactors c \\ niFactors b == []`: every non-inverse factor of `c`
/// appears in `b`'s non-inverse factors (multiset semantics).
fn ni_factors_subset(c: &tamarin_term::lterm::LNTerm, b: &tamarin_term::lterm::LNTerm) -> bool {
    let nfc = ni_factors(c);
    let mut remaining = ni_factors(b);
    for x in &nfc {
        if let Some(pos) = remaining.iter().position(|y| y == x) {
            remaining.remove(pos);
        } else {
            return false;
        }
    }
    true
}

/// `overComplicated scalar point ke` — Contradictions.hs.
///   `(niFactors scalar \\ niFactors ke == []) && neverContainsFreshPriv point`
fn bp_over_complicated(
    scalar: &tamarin_term::lterm::LNTerm,
    point: &tamarin_term::lterm::LNTerm,
    ke: &tamarin_term::lterm::LNTerm,
) -> bool {
    ni_factors_subset(scalar, ke) && never_contains_fresh_priv(point)
}

/// Direct port of Haskell's `nonInjectiveFactInstances`
/// (`Theory.Constraint.Solver.Contradictions`).
///
/// For every edge `(i,_) → (k,_)` whose conclusion fact has an
/// injective tag and first term `t`, find every reachable node `j`
/// (via the raw less-relation) such that `j ≠ i, k` and `j`'s rule
/// produces or consumes a fact of the same tag with the same first
/// term, AND `k` is reachable from `j` (or `k` is a last node whose
/// rule instance cannot unify with `j`).
///
/// Such a `(i, j, k)` triple witnesses two simultaneous "live"
/// instances of the injective fact, contradicting injectivity.
fn non_injective_fact_instances<'a>(
    ctxt: &ProofContext,
    sys: &'a System,
    adj: &tamarin_utils::FastMap<NodeId, Vec<NodeId>>,
    node_rules: &std::cell::OnceCell<NodeRuleMap<'a>>,
    first_only: bool,
    out: &mut Vec<Contradiction>,
) -> Result<(), crate::prove::ProveError> {
    let candidates =
        injective_interference_candidates_with_graph(ctxt, sys, adj, node_rules, |_| true);
    let mut reach = BTreeMap::new();
    for (i, j, k) in candidates {
        let ordered = reach
            .entry(j)
            .or_insert_with(|| crate::constraint::solver::goals::reachable_set_adj(adj, &j, false))
            .contains(&k);
        let incompatible_last = if !ordered && sys.last_atom == Some(k) {
            let rules = node_rules.get_or_init(|| sys.node_rule_map());
            crate::constraint::solver::simplify::non_unifiable_nodes(&ctxt.algebra, rules, &j, &k)
                .map_err(|error| crate::prove::ProveError::maude("last-node unification", error))?
        } else {
            false
        };
        if ordered || incompatible_last {
            out.push(Contradiction::NonInjectiveFactInstance(i, j, k));
            if first_only {
                break;
            }
        }
    }
    Ok(())
}

/// Upstream aec550a2: identify interference independently of the final-node
/// contradiction test so simplification can merge compatible final events.
pub(crate) fn injective_interference_candidates(
    ctxt: &ProofContext,
    sys: &System,
    adj: &crate::constraint::system::PrebuiltAdj,
    endpoint: impl Fn(NodeId) -> bool,
) -> Vec<(NodeId, NodeId, NodeId)> {
    injective_interference_candidates_with_graph(
        ctxt,
        sys,
        adj.map(),
        &std::cell::OnceCell::new(),
        endpoint,
    )
}

fn injective_interference_candidates_with_graph<'a>(
    ctxt: &ProofContext,
    sys: &'a System,
    adj: &tamarin_utils::FastMap<NodeId, Vec<NodeId>>,
    node_rules: &std::cell::OnceCell<NodeRuleMap<'a>>,
    endpoint: impl Fn(NodeId) -> bool,
) -> Vec<(NodeId, NodeId, NodeId)> {
    let mut out = Vec::new();
    if ctxt.injective_fact_insts.is_empty() {
        return out;
    }

    // `adj` is the raw less-relation (`rawLessRel`: less + edges + unsolved
    // chains), built once by the caller (`contradictions`) and shared. We
    // enumerate reachable sets here rather than reuse always_before, which
    // only queries a single pair.
    // `adj` is invariant across this function, so memoize each node's
    // reachable set: `reachable(i)` is taken once per edge and `reachable(j)`
    // once per reachable `j`, with the same `j` recurring across edges.
    // Cached reachable sets exclude the starting node.
    fn reachable(
        cache: &mut BTreeMap<NodeId, Rc<BTreeSet<NodeId>>>,
        adj: &tamarin_utils::FastMap<NodeId, Vec<NodeId>>,
        from: &NodeId,
    ) -> Rc<BTreeSet<NodeId>> {
        if let Some(cached) = cache.get(from) {
            return Rc::clone(cached);
        }
        // Strictly-reachable set (seed removed) via the shared routine.
        let out = Rc::new(crate::constraint::solver::goals::reachable_set_adj(
            adj, from, false,
        ));
        cache.insert(*from, Rc::clone(&out));
        out
    }
    let mut reach_cache: BTreeMap<NodeId, Rc<BTreeSet<NodeId>>> = BTreeMap::new();
    // Resolve node-id → rule via the pass-shared map (forced here, after
    // the injective-tag early-out) instead of a linear `nodes.iter().find`
    // per `i`/`j`.
    let node_rule_map = node_rules.get_or_init(|| sys.node_rule_map());
    let lookup_node =
        |id: &NodeId| -> Option<&crate::rule::RuleACInst> { node_rule_map.get(id).copied() };

    let mut edges: Vec<_> = sys.edges.iter().collect();
    edges.sort();
    for e in edges {
        let (i, conc_idx) = (e.src.0, e.src.1);
        let k = e.tgt.0;
        if !endpoint(k) {
            continue;
        }
        // Look up the conclusion fact at (i, conc_idx).
        let i_rule = match lookup_node(&i) {
            Some(r) => r,
            None => continue,
        };
        let k_fa_prem = match i_rule.conclusions.get(conc_idx.0) {
            Some(f) => f,
            None => continue,
        };
        if !ctxt.is_injective_tag(&k_fa_prem.tag) {
            continue;
        }
        let k_term = k_fa_prem.terms().first();
        // Reachable set from i.
        let reach = reachable(&mut reach_cache, adj, &i);
        for j in reach.iter() {
            if j == &i || j == &k {
                continue;
            }
            let j_rule = match lookup_node(j) {
                Some(r) => r,
                None => continue,
            };
            // Conflicting fact in j's prems or concs.
            let conflicting = |fa: &crate::fact::LNFact| -> bool {
                fa.tag == k_fa_prem.tag && fa.terms().first() == k_term
            };
            let has_conflict = j_rule.premises.iter().any(conflicting)
                || j_rule.conclusions.iter().any(conflicting);
            if !has_conflict {
                continue;
            }
            out.push((i, *j, k));
        }
    }
    out
}

/// Has the system's formula list been forced to ⊥?
fn has_false_formula(sys: &System) -> bool {
    use crate::guarded::Guarded;
    sys.formulas
        .iter()
        .any(|f| matches!(f.as_ref(), Guarded::Disj(v) if v.is_empty()))
}

/// HS `nodesAfterLast` (Contradictions.hs): in-trace nodes reachable from
/// the last node through `rawLessRel`.
fn node_after_last(
    sys: &System,
    adj: &tamarin_utils::FastMap<NodeId, Vec<NodeId>>,
    first_only: bool,
    out: &mut Vec<Contradiction>,
) {
    let Some(last) = sys.last_atom else {
        return;
    };
    // `adj` is `rawLessRel`; `j /= i` drops the seed.
    let visited = crate::constraint::solver::goals::reachable_set_adj(adj, &last, false);
    let after = visited
        .into_iter()
        .filter(|n| sys.is_in_trace(n))
        .map(|after| Contradiction::NodeAfterLast(last, after));
    if first_only {
        out.extend(after.take(1));
    } else {
        out.extend(after);
    }
}

/// `maybeNonNormalTerms`: walk all node facts + new_vars, returning every
/// subterm that could be non-normal under some substitution.  Used by
/// [`SubstNfChecker`] below.  Mirrors Haskell's
/// `Contradictions.maybeNonNormalTerms` (Contradictions.hs).
///
/// The walk reads only the system's `nodes`, so a shared [`SubstNfChecker`]
/// can pin an O(1) `Arc<Vec<(NodeId, RuleACInst)>>` snapshot and force the
/// identical walk lazily.  The `BTreeSet` dedup is load-bearing for workload
/// downstream — it must stay.
pub fn maybe_non_normal_terms_nodes(
    nodes: &[(NodeId, crate::rule::RuleACInst)],
    irreducible: &tamarin_utils::FastSet<tamarin_term::function_symbols::FunSym>,
) -> Vec<tamarin_term::lterm::LNTerm> {
    let mut candidates: std::collections::BTreeSet<tamarin_term::lterm::LNTerm> =
        std::collections::BTreeSet::new();
    for (_, rule) in nodes.iter() {
        for f in rule
            .premises
            .iter()
            .chain(&rule.conclusions)
            .chain(&rule.actions)
        {
            for t in f.terms().iter() {
                maybe_not_nf_subterms(irreducible, t, &mut candidates);
            }
        }
        for t in &rule.new_vars {
            maybe_not_nf_subterms(irreducible, t, &mut candidates);
        }
    }
    candidates.into_iter().collect()
}

/// Shared-state port of Haskell's `Contradictions.substCreatesNonNormalTerms`
/// (Contradictions.hs): `true` if applying `vfresh_subst` to the system's
/// `maybe-non-normal` terms (already substituted by `fsubst`) creates a
/// non-normal-form term.  Used by `simp_minimize` to filter SplitG variants
/// that would violate the nf-respecting trace semantics.
///
/// ```haskell
/// substCreatesNonNormalTerms hnd sys fsubst =
///     \subst -> any (not . nfApply subst) terms
///   where terms = apply fsubst $ maybeNonNormalTerms hnd sys
///         nfApply subst0 t = t == t' || nf' t' `runReader` hnd
///           where tvars = freesList t
///                 subst = restrictVFresh tvars subst0
///                 t'    = apply (freshToFreeAvoidingFast subst tvars) t
/// ```
///
/// The HS definition is CURRIED: `substCreatesNonNormalTerms hnd sys` shares
/// the `maybeNonNormalTerms hnd sys` whole-system walk across every
/// `fsubst`/`subst` probe (GHC full laziness floats it out of the `fsubst`
/// lambda), and `terms` — the fsubst-applied list — is shared across every
/// candidate `subst` that `simpMinimize` probes within one `simp1` iteration
/// (`isContr (get eqsSubst eqs)`, EquationStore.hs).  This type provides that
/// sharing (production code constructs it directly, e.g. in `reduction.rs`).
///
/// `base` — the `maybeNonNormalTerms hnd sys` walk — is pinned as an
/// O(1) `Arc` node snapshot at construction and forced lazily on the
/// first `check()` that reaches a probe (mirroring HS's unforced
/// thunk).  The fsubst application is recomputed only when
/// the free-subst VALUE changes (at most once per `simp1` iteration:
/// `EquationStore::simp` snapshots `self.subst` per iteration and
/// probes every candidate against that same snapshot). The predicate does
/// not advance the fresh counter.
pub struct SubstNfChecker {
    algebra: tamarin_term::algebra_session::AlgebraSession,
    /// O(1) `Arc` snapshot of `sys.nodes`, pinned at construction.
    /// `System.nodes` is `Arc`-COW (mutations go through `Arc::make_mut`
    /// or wholesale replacement), so this snapshot cannot change under
    /// the lazy `base` force below: forcing walks exactly the nodes the
    /// construction-time system held.
    nodes: std::sync::Arc<Vec<(NodeId, crate::rule::RuleACInst)>>,
    /// `maybeNonNormalTerms hnd sys` — forced lazily on the first
    /// `check()` that reaches a candidate probe.  HS keeps this an
    /// unforced thunk (curried `substCreatesNonNormalTerms hnd sys`, only
    /// forced when `simpMinimize` actually probes a subst); the common
    /// empty-conj steady state never probes, so the whole-system walk is
    /// dead there.  Pure predicate — deferral moves no fresh-counter idx
    /// and changes no output byte.  `OnceCell` keeps the checker `Send` +
    /// `!Sync` (matching `applied`'s `RefCell`), so the compiler still
    /// rejects any cross-thread `&`-sharing under the web rayon fan-out;
    /// each thread forces its own pinned snapshot independently.
    base: std::cell::OnceCell<std::sync::Arc<[tamarin_term::lterm::LNTerm]>>,
    /// Per-snapshot cache keyed by the free subst (see [`AppliedTerms`]).
    applied: std::cell::RefCell<Option<AppliedTerms>>,
}

thread_local! {
    /// The last `maybeNonNormalTerms` walk a [`SubstNfChecker`] forced on
    /// this thread.  Consecutive checkers often pin the same node snapshot
    /// (one simplification step solves several equations before the nodes
    /// change), and they share its walk.
    static LAST_WALK: std::cell::RefCell<Option<LastWalk>> =
        const { std::cell::RefCell::new(None) };
}

/// A forced `maybeNonNormalTerms` walk with the node snapshot and signature
/// it read.  It is the walk of any live snapshot at the same address: a
/// `Weak` keeps the allocation from being reused while the entry stands, and
/// `System.nodes` is changed only through `Arc::make_mut` or replaced, and
/// `make_mut` moves the value to a new allocation while a `Weak` points at
/// it, so the snapshot at that address is the one walked.  The signature
/// (whose irreducible set the walk reads) is fixed per handle and matched
/// the same way.
struct LastWalk {
    nodes: std::sync::Weak<Vec<(NodeId, crate::rule::RuleACInst)>>,
    sig: std::sync::Weak<tamarin_term::maude_sig::MaudeSig>,
    base: std::sync::Arc<[tamarin_term::lterm::LNTerm]>,
    /// The applied terms, with their verdicts, that the last checker on
    /// this walk left when it was dropped, for the next one to start from:
    /// they were computed from this `base` and are valid for any checker
    /// that shares it.
    applied: Option<AppliedTerms>,
}

impl LastWalk {
    fn walked(
        &self,
        nodes: &std::sync::Arc<Vec<(NodeId, crate::rule::RuleACInst)>>,
        sig: &std::sync::Arc<tamarin_term::maude_sig::MaudeSig>,
    ) -> bool {
        std::ptr::eq(self.nodes.as_ptr(), std::sync::Arc::as_ptr(nodes))
            && std::ptr::eq(self.sig.as_ptr(), std::sync::Arc::as_ptr(sig))
    }
}

thread_local! {
    /// The `maybeNonNormalTerms` walk of each fact the last walked snapshots
    /// on this thread held (see [`FactWalks`]).
    static FACT_WALKS: std::cell::RefCell<Option<FactWalks>> =
        const { std::cell::RefCell::new(None) };
}

/// Facts kept walked beyond those of the last snapshot.
const FACT_WALKS_SPARE: usize = 1 << 12;

/// [`maybe_non_normal_terms_nodes`], rebuilt from the walk of the last
/// snapshot on this thread: only the facts that snapshot did not hold are
/// walked, and only the candidates of the facts that came or went are
/// counted in or out. With debug assertions the full walk is compared.
fn maybe_non_normal_terms_by_fact(
    nodes: &[(NodeId, crate::rule::RuleACInst)],
    sig: &std::sync::Arc<tamarin_term::maude_sig::MaudeSig>,
) -> Vec<tamarin_term::lterm::LNTerm> {
    let base =
        FACT_WALKS.with(|walks| FactWalks::of(&mut walks.borrow_mut(), sig).walk(nodes, sig));
    debug_assert_eq!(
        base,
        maybe_non_normal_terms_nodes(nodes, &sig.irreducible_fun_syms_fast)
    );
    base
}

/// The `maybeNonNormalTerms` walk by fact. The walk of a snapshot is the set
/// union of the candidates of each fact's terms and of each rule's
/// `new_vars`, and a fact's terms are immutable while a `Weak` holds their
/// list: a list changes only through `Arc::make_mut` or by replacement, and
/// `make_mut` moves the value to a new allocation while a `Weak` points at
/// it, so a list at a held address is the one walked, and no other list can
/// take that address. So the candidates are kept per list, with how often
/// the last snapshot held it (`held`), and `counts` holds every candidate of
/// the held lists with the number of fact occurrences that contribute it:
/// its keys are the union over the facts.
struct FactWalks {
    sig: std::sync::Weak<tamarin_term::maude_sig::MaudeSig>,
    facts: tamarin_utils::FastMap<usize, FactWalk>,
    /// How often the last snapshot held each list, by address.
    held: tamarin_utils::FastMap<usize, usize>,
    counts: std::collections::BTreeMap<tamarin_term::lterm::LNTerm, usize>,
}

/// One fact's terms, walked.
struct FactWalk {
    /// Holds the address of the list (see [`FactWalks`]).
    _terms: std::sync::Weak<[tamarin_term::lterm::LNTerm]>,
    /// `maybeNotNfSubterms` of the terms, ascending and distinct.
    candidates: Box<[tamarin_term::lterm::LNTerm]>,
}

impl FactWalks {
    /// The walks of this signature, emptied if they were another's.
    fn of<'a>(
        slot: &'a mut Option<FactWalks>,
        sig: &std::sync::Arc<tamarin_term::maude_sig::MaudeSig>,
    ) -> &'a mut FactWalks {
        if !slot
            .as_ref()
            .is_some_and(|w| std::ptr::eq(w.sig.as_ptr(), std::sync::Arc::as_ptr(sig)))
        {
            *slot = Some(FactWalks {
                sig: std::sync::Arc::downgrade(sig),
                facts: Default::default(),
                held: Default::default(),
                counts: Default::default(),
            });
        }
        slot.as_mut().unwrap()
    }

    /// `maybeNonNormalTerms` of `nodes`, ascending and distinct.
    fn walk(
        &mut self,
        nodes: &[(NodeId, crate::rule::RuleACInst)],
        sig: &tamarin_term::maude_sig::MaudeSig,
    ) -> Vec<tamarin_term::lterm::LNTerm> {
        use std::collections::BTreeSet;
        type Terms = std::sync::Arc<[tamarin_term::lterm::LNTerm]>;
        let irreducible = &sig.irreducible_fun_syms_fast;
        let mut held: tamarin_utils::FastMap<usize, (&Terms, usize)> = Default::default();
        let mut new_vars: BTreeSet<tamarin_term::lterm::LNTerm> = BTreeSet::new();
        for (_, rule) in nodes {
            for f in rule
                .premises
                .iter()
                .chain(&rule.conclusions)
                .chain(&rule.actions)
            {
                let terms = f.terms_arc();
                let address = std::sync::Arc::as_ptr(terms) as *const () as usize;
                held.entry(address).or_insert((terms, 0)).1 += 1;
            }
            for t in &rule.new_vars {
                maybe_not_nf_subterms(irreducible, t, &mut new_vars);
            }
        }
        let FactWalks {
            facts,
            held: last,
            counts,
            ..
        } = self;
        // Count out the lists held fewer times than before.
        for (address, before) in last.iter() {
            let now = held.get(address).map_or(0, |(_, n)| *n);
            if now < *before {
                let gone = before - now;
                for c in facts[address].candidates.iter() {
                    let count = counts.get_mut(c).expect("a counted candidate");
                    *count -= gone;
                    if *count == 0 {
                        counts.remove(c);
                    }
                }
            }
        }
        // Count in the lists held more times than before, walking new ones.
        let mut now_held: tamarin_utils::FastMap<usize, usize> =
            tamarin_utils::FastMap::with_capacity_and_hasher(held.len(), Default::default());
        for (address, (terms, now)) in held {
            let before = last.get(&address).copied().unwrap_or(0);
            if now > before {
                let fact = facts.entry(address).or_insert_with(|| {
                    let mut candidates = BTreeSet::new();
                    for t in terms.iter() {
                        maybe_not_nf_subterms(irreducible, t, &mut candidates);
                    }
                    FactWalk {
                        _terms: std::sync::Arc::downgrade(terms),
                        candidates: candidates.into_iter().collect(),
                    }
                });
                for c in fact.candidates.iter() {
                    *counts.entry(c.clone()).or_insert(0) += now - before;
                }
            }
            now_held.insert(address, now);
        }
        *last = now_held;
        // Forget the walks of lists no longer held, beyond a spare number.
        if facts.len() > last.len() + FACT_WALKS_SPARE {
            facts.retain(|address, _| last.contains_key(address));
        }
        // The union with the candidates of `new_vars`, ascending.
        let mut out = Vec::with_capacity(counts.len() + new_vars.len());
        let mut extra = new_vars.into_iter().peekable();
        for c in counts.keys() {
            while extra.peek().is_some_and(|e| e < c) {
                out.push(extra.next().unwrap());
            }
            if extra.peek() == Some(c) {
                extra.next();
            }
            out.push(c.clone());
        }
        out.extend(extra);
        out
    }
}

/// What [`SubstNfChecker::check`] derives from one free substitution: HS's
/// `terms = apply fsubst $ maybeNonNormalTerms hnd sys`, with the pure data
/// every probe against those terms consumes.  All of it is fixed until the
/// free substitution changes, so it is computed once per snapshot instead of
/// once per candidate probe.
struct AppliedTerms {
    fsubst: crate::tools::equation_store::LNSubst,
    /// The `fsubst`-applied terms, in `base` order.
    terms: Vec<AppliedTerm>,
    /// For each variable of the terms, the positions in `terms` of the terms
    /// whose `tvars` hold it, ascending.  A probe reads exactly the terms
    /// listed under the variables of its domain.
    by_var: tamarin_utils::FastMap<tamarin_term::lterm::LVar, Vec<u32>>,
}

/// One `fsubst`-applied term `t` of [`AppliedTerms`].
struct AppliedTerm {
    term: tamarin_term::lterm::LNTerm,
    /// `fx_hash_one(term)`, for [`CheckMemo`] keys.
    hash: u64,
    /// `tvars = freesList t`: sorted and distinct.
    tvars: Vec<tamarin_term::lterm::LVar>,
    /// `nfApply` verdicts already obtained for `t`, keyed by the probe's
    /// restriction to `tvars` (see [`Restriction`]).  `nfApply subst0 t`
    /// reads `subst0` only through that restriction: `t'` is a function of
    /// `t` and it, and `t == t' || nf' t'` of `t'`, with `nf'` a pure query.
    /// A probe whose restriction equals a key here would rebuild the same
    /// `t'` and ask the same question again, so it takes the verdict instead.
    verdicts: tamarin_utils::FastMap<Restriction, Verdict>,
}

/// An [`AppliedTerm`]'s `t == t' || nf' t'` for one [`Restriction`].
struct Verdict {
    is_nf: bool,
}

/// `restrictVFresh tvars subst0` for one term's `tvars`, as its (variable,
/// image) pairs in domain order, compared and hashed up to an
/// order-preserving renaming of the indices of the variables in the images:
/// each such index stands for its rank among them.
///
/// The images' variables are fresh: `freshToFreeAvoidingFast subst tvars`
/// ([`tamarin_term::subst_vfresh::SubstVFresh::fresh_to_free_avoiding_vars`])
/// renames them, keeping names and sorts, either by the uniform shift that
/// puts the least of them just above `tvars`, or, when that shift does not
/// fit in `u64`, onto the indices `tvars` leaves unused, in order. Two
/// restrictions equal in this sense, taking the same branch ([`Self::uniform`]),
/// give `t'` that are the same up to a renaming of the images' variables
/// that keeps their names, sorts and the order of their indices among
/// themselves and above every other variable of `t'` (in the second branch
/// the very same `t'`). Terms order variables by index, then sort, then
/// name, so such a renaming keeps every AC argument list in order: the two
/// `t'` have the same shape, and `t == t' || nf' t'` has the same answer on
/// both. On every backend `nf'` reads a term's variables only through that
/// order, equality, names and sorts; the proved normalizer on proved-only
/// receives the term's words, in which variables are numbered by first
/// occurrence, so it is asked the very same question for both (its own memo
/// of verdicts by words rests on this, see `ReductionTable::normal`).
struct Restriction {
    pairs: Vec<(tamarin_term::lterm::LVar, tamarin_term::lterm::LNTerm)>,
    /// The distinct indices of the variables in the images.
    indices: Indices,
    /// Whether `t'` renames the images by a uniform shift.
    uniform: bool,
}

impl Restriction {
    /// The pairs of `subst` on the sorted `tvars`, in domain order.
    fn new(
        subst: &crate::tools::equation_store::LNSubstVFresh,
        tvars: &[tamarin_term::lterm::LVar],
    ) -> Self {
        let pairs: Vec<_> = tvars
            .iter()
            .filter_map(|v| subst.image_of(v).map(|image| (*v, image.clone())))
            .collect();
        let indices = Indices::of(&pairs);
        // `IndexRenaming::uniform_bounds` with `fresh_to_free_avoiding_vars`'s
        // start.
        let uniform = match indices.bounds() {
            Some((min, max)) => tvars
                .iter()
                .map(|v| v.idx)
                .max()
                .map_or(Some(0), |m| m.checked_add(1))
                .and_then(|start| start.checked_add(max - min))
                .is_some(),
            None => true,
        };
        Restriction {
            pairs,
            indices,
            uniform,
        }
    }

    /// The rank of an image variable's index.
    fn rank(&self, idx: u64) -> u64 {
        self.indices.rank(idx)
    }

    /// `t' = apply (freshToFreeAvoidingFast subst tvars) t`, for the `t`
    /// whose `tvars` this restricts to.
    fn t_prime(
        &self,
        t: &tamarin_term::lterm::LNTerm,
        tvars: &[tamarin_term::lterm::LVar],
    ) -> tamarin_term::lterm::LNTerm {
        // `restrictVFresh tvars subst`: `restrict` keeps the same pairs.
        let restricted =
            crate::tools::equation_store::LNSubstVFresh::from_list(self.pairs.iter().cloned());
        // HS `freshToFreeAvoidingFast subst tvars` (Term/Substitution.hs)
        // renames the range vars avoiding `tvars`. Its witnesses are
        // private to this probe and draw nothing from any fresh supply.
        let free_subst = restricted.fresh_to_free_avoiding_vars(tvars);
        tamarin_term::subst::apply_vterm(&free_subst, t.clone())
    }
}

/// Hashes the shape and the ranks of the images' variable indices only: a
/// part of what `eq` compares, so equal restrictions hash alike. Names,
/// sorts and function symbols are left to `eq`; hashing their bytes cost
/// more than the rare collision they would avoid.
impl std::hash::Hash for Restriction {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        fn hash_term<H: std::hash::Hasher>(
            t: &tamarin_term::lterm::LNTerm,
            r: &Restriction,
            state: &mut H,
        ) {
            use tamarin_term::term::Term;
            use tamarin_term::vterm::Lit;
            match t {
                Term::Lit(Lit::Con(_)) => state.write_u8(0),
                Term::Lit(Lit::Var(v)) => {
                    state.write_u8(1);
                    state.write_u64(r.rank(v.idx));
                }
                Term::App(_, args) => {
                    state.write_u8(2);
                    state.write_usize(args.len());
                    for a in args.iter() {
                        hash_term(a, r, state);
                    }
                }
            }
        }
        state.write_u8(self.uniform as u8);
        state.write_usize(self.pairs.len());
        for (v, image) in &self.pairs {
            state.write_u64(v.idx);
            hash_term(image, self, state);
        }
    }
}

impl PartialEq for Restriction {
    fn eq(&self, other: &Self) -> bool {
        fn eq_term(
            a: &tamarin_term::lterm::LNTerm,
            ra: &Restriction,
            b: &tamarin_term::lterm::LNTerm,
            rb: &Restriction,
            same_indices: bool,
        ) -> bool {
            use tamarin_term::term::Term;
            use tamarin_term::vterm::Lit;
            match (a, b) {
                (Term::Lit(Lit::Con(x)), Term::Lit(Lit::Con(y))) => x == y,
                (Term::Lit(Lit::Var(x)), Term::Lit(Lit::Var(y))) => {
                    ra.rank(x.idx) == rb.rank(y.idx) && x.sort == y.sort && x.name == y.name
                }
                (Term::App(f, xs), Term::App(g, ys)) => {
                    f == g
                        && xs.len() == ys.len()
                        && ((same_indices && std::sync::Arc::ptr_eq(xs, ys))
                            || xs
                                .iter()
                                .zip(ys.iter())
                                .all(|(x, y)| eq_term(x, ra, y, rb, same_indices)))
                }
                _ => false,
            }
        }
        let same_indices = self.indices == other.indices;
        self.uniform == other.uniform
            && self.indices.count() == other.indices.count()
            && self.pairs.len() == other.pairs.len()
            && self
                .pairs
                .iter()
                .zip(&other.pairs)
                .all(|((v, x), (w, y))| v == w && eq_term(x, self, y, other, same_indices))
    }
}

impl Eq for Restriction {}

/// The distinct indices of a [`Restriction`]'s image variables, ascending.
#[derive(PartialEq)]
enum Indices {
    /// `len` consecutive indices from `min` (none when `len` is 0).
    Run { min: u64, len: u64 },
    /// Any other set.
    Listed(Vec<u64>),
}

impl Indices {
    fn of(pairs: &[(tamarin_term::lterm::LVar, tamarin_term::lterm::LNTerm)]) -> Self {
        use tamarin_term::lterm::HasFrees;
        // Few distinct indices are collected without allocating.
        const INLINE: usize = 16;
        let mut inline = [0u64; INLINE];
        let mut n = 0;
        let mut spilled: Vec<u64> = Vec::new();
        for (_, image) in pairs {
            image.for_each_free(&mut |v| {
                if n < INLINE {
                    if !inline[..n].contains(&v.idx) {
                        inline[n] = v.idx;
                        n += 1;
                    }
                } else {
                    spilled.push(v.idx);
                }
            });
        }
        let mut all: Vec<u64>;
        let distinct: &mut [u64] = if spilled.is_empty() {
            &mut inline[..n]
        } else {
            all = inline.to_vec();
            all.append(&mut spilled);
            all.sort_unstable();
            all.dedup();
            &mut all
        };
        distinct.sort_unstable();
        match (distinct.first(), distinct.last()) {
            (None, _) | (_, None) => Indices::Run { min: 0, len: 0 },
            (Some(&min), Some(&max)) if max - min + 1 == distinct.len() as u64 => Indices::Run {
                min,
                len: distinct.len() as u64,
            },
            _ => Indices::Listed(distinct.to_vec()),
        }
    }

    /// The least and greatest index.
    fn bounds(&self) -> Option<(u64, u64)> {
        match self {
            Indices::Run { len: 0, .. } => None,
            Indices::Run { min, len } => Some((*min, min + (len - 1))),
            Indices::Listed(v) => Some((v[0], v[v.len() - 1])),
        }
    }

    fn count(&self) -> u64 {
        match self {
            Indices::Run { len, .. } => *len,
            Indices::Listed(v) => v.len() as u64,
        }
    }

    /// The rank of one of the indices.
    fn rank(&self, idx: u64) -> u64 {
        match self {
            Indices::Run { min, .. } => idx - min,
            Indices::Listed(v) => v
                .binary_search(&idx)
                .expect("an index of an image variable") as u64,
        }
    }
}

impl AppliedTerms {
    /// Apply `fsubst` to `base`.  A term that comes out as it was under
    /// `previous` (built from the same `base`) keeps its verdicts, which
    /// depend on the term alone.
    fn new(
        base: &[tamarin_term::lterm::LNTerm],
        fsubst: &crate::tools::equation_store::LNSubst,
        previous: Option<AppliedTerms>,
    ) -> Self {
        use tamarin_term::subst::apply_vterm;
        use tamarin_term::vterm::vars_vterm;
        let mut previous = previous.map(|p| p.terms.into_iter());
        let terms: Vec<AppliedTerm> = base
            .iter()
            .map(|t| {
                let term = apply_vterm(fsubst, t.clone());
                match previous.as_mut().and_then(Iterator::next) {
                    Some(old) if old.term == term => old,
                    _ => AppliedTerm {
                        tvars: vars_vterm(&term),
                        hash: tamarin_utils::fx_hash_one(&term),
                        term,
                        verdicts: Default::default(),
                    },
                }
            })
            .collect();
        let mut by_var: tamarin_utils::FastMap<tamarin_term::lterm::LVar, Vec<u32>> =
            Default::default();
        for (pos, term) in terms.iter().enumerate() {
            for v in &term.tvars {
                by_var.entry(*v).or_default().push(pos as u32);
            }
        }
        AppliedTerms {
            fsubst: fsubst.clone(),
            terms,
            by_var,
        }
    }

    /// The positions of the terms that a probe of `vfresh_subst` reads,
    /// ascending: those with a `tvar` in its domain.  For every other term
    /// the restriction is empty and leaves the term unchanged.
    fn probed(&self, vfresh_subst: &crate::tools::equation_store::LNSubstVFresh) -> Vec<u32> {
        let mut positions: Vec<u32> = Vec::new();
        for v in vfresh_subst.dom() {
            if let Some(list) = self.by_var.get(v) {
                positions.extend_from_slice(list);
            }
        }
        positions.sort_unstable();
        positions.dedup();
        positions
    }
}

thread_local! {
    /// Answers of [`SubstNfChecker::check`] on this thread, by their inputs
    /// (see [`CheckMemo`]).
    static CHECK_MEMO: std::cell::RefCell<Option<CheckMemo>> =
        const { std::cell::RefCell::new(None) };
}

/// Entries per generation of [`CheckMemo`].
const CHECK_MEMO_GENERATION: usize = 1 << 14;

/// Answers of [`SubstNfChecker::check`], keyed by everything an answer reads:
/// the probe `vfresh_subst`, the `fsubst`-applied terms it reads (those of
/// [`AppliedTerms::probed`], in base order), and the signature and backend
/// of the session.
///
/// `check` answers whether some read term `t` has `t != t'` and `t'` not in
/// normal form, where `t'` is a function of `t` and the probe alone, and the
/// normal-form query is a pure function of `t'` on a backend for a
/// signature. So equal inputs have equal answers, wherever in the proof
/// they recur and whatever node snapshot the terms came from: different
/// snapshots often share the terms a probe reads.  Answers are kept only
/// while the session's backend status is good, and taken only then, so a
/// failed backend is asked as before.
///
/// Two generations bound it: when the current one is full it becomes the
/// previous one, whose entries are moved back on use.  A hash holds one
/// entry; a later answer under the same hash replaces it.
struct CheckMemo {
    sig: std::sync::Weak<tamarin_term::maude_sig::MaudeSig>,
    backend: tamarin_term::algebra_backend::AlgebraBackend,
    current: tamarin_utils::FastMap<u64, CheckMemoEntry>,
    previous: tamarin_utils::FastMap<u64, CheckMemoEntry>,
}

/// The inputs of one answer of [`CheckMemo`], and the answer.
struct CheckMemoEntry {
    /// The probe's pairs, in domain order.
    vfresh_subst: Box<[(tamarin_term::lterm::LVar, tamarin_term::lterm::LNTerm)]>,
    /// The terms it read, in base order.
    terms: Box<[tamarin_term::lterm::LNTerm]>,
    creates_non_normal: bool,
}

impl CheckMemoEntry {
    fn new(
        vfresh_subst: &crate::tools::equation_store::LNSubstVFresh,
        applied: &AppliedTerms,
        probed: &[u32],
        creates_non_normal: bool,
    ) -> Self {
        CheckMemoEntry {
            vfresh_subst: vfresh_subst.iter().map(|(v, t)| (*v, t.clone())).collect(),
            terms: probed
                .iter()
                .map(|&p| applied.terms[p as usize].term.clone())
                .collect(),
            creates_non_normal,
        }
    }

    /// Whether this entry holds the inputs of a probe.
    fn is(
        &self,
        vfresh_subst: &crate::tools::equation_store::LNSubstVFresh,
        applied: &AppliedTerms,
        probed: &[u32],
    ) -> bool {
        self.terms.len() == probed.len()
            && self.vfresh_subst.len() == vfresh_subst.len()
            && self
                .terms
                .iter()
                .zip(probed)
                .all(|(t, &p)| *t == applied.terms[p as usize].term)
            && self
                .vfresh_subst
                .iter()
                .zip(vfresh_subst.iter())
                .all(|((v, t), (w, u))| v == w && t == u)
    }
}

impl CheckMemo {
    /// The memo of this signature and backend, emptied if it was another's.
    fn of<'a>(
        slot: &'a mut Option<CheckMemo>,
        sig: &std::sync::Arc<tamarin_term::maude_sig::MaudeSig>,
        backend: tamarin_term::algebra_backend::AlgebraBackend,
    ) -> &'a mut CheckMemo {
        let same = slot.as_ref().is_some_and(|m| {
            std::ptr::eq(m.sig.as_ptr(), std::sync::Arc::as_ptr(sig)) && m.backend == backend
        });
        if !same {
            *slot = Some(CheckMemo {
                sig: std::sync::Arc::downgrade(sig),
                backend,
                current: Default::default(),
                previous: Default::default(),
            });
        }
        slot.as_mut().unwrap()
    }

    /// The hash of a probe's inputs.
    fn hash(
        vfresh_subst: &crate::tools::equation_store::LNSubstVFresh,
        applied: &AppliedTerms,
        probed: &[u32],
    ) -> u64 {
        let mut h = tamarin_utils::fx_hash_one(vfresh_subst);
        for &p in probed {
            h = (h.rotate_left(5) ^ applied.terms[p as usize].hash)
                .wrapping_mul(0x517c_c1b7_2722_0a95);
        }
        h
    }

    fn get(
        &mut self,
        hash: u64,
        vfresh_subst: &crate::tools::equation_store::LNSubstVFresh,
        applied: &AppliedTerms,
        probed: &[u32],
    ) -> Option<bool> {
        if let Some(entry) = self.current.get(&hash) {
            return entry
                .is(vfresh_subst, applied, probed)
                .then_some(entry.creates_non_normal);
        }
        let entry = self.previous.remove(&hash)?;
        let answer = entry
            .is(vfresh_subst, applied, probed)
            .then_some(entry.creates_non_normal);
        if answer.is_some() {
            self.insert(hash, entry);
        }
        answer
    }

    fn insert(&mut self, hash: u64, entry: CheckMemoEntry) {
        if self.current.len() >= CHECK_MEMO_GENERATION {
            self.previous = std::mem::take(&mut self.current);
        }
        self.current.insert(hash, entry);
    }
}

impl SubstNfChecker {
    pub fn new(algebra: &tamarin_term::algebra_session::AlgebraSession, sys: &System) -> Self {
        SubstNfChecker {
            algebra: algebra.clone(),
            nodes: sys.nodes.clone(),
            base: std::cell::OnceCell::new(),
            applied: std::cell::RefCell::new(None),
        }
    }

    /// `substCreatesNonNormalTerms hnd sys fsubst vfresh_subst`, with
    /// the walk + fsubst application shared as in HS (see type docs).
    pub fn check(
        &self,
        fsubst: &crate::tools::equation_store::LNSubst,
        vfresh_subst: &crate::tools::equation_store::LNSubstVFresh,
    ) -> Result<bool, tamarin_term::algebra_session::AlgebraError> {
        // Force the `maybeNonNormalTerms` walk lazily over the pinned node
        // snapshot (see field docs).  Reads only `self.nodes` plus the
        // fixed signature's irreducible set, so the forced base equals the
        // construction-time eager walk.
        let base = {
            let nodes = &self.nodes;
            let algebra = &self.algebra;
            self.base.get_or_init(|| {
                let sig = algebra.maude_sig();
                LAST_WALK.with(|last| {
                    let mut last = last.borrow_mut();
                    if let Some(walk) = last.as_mut().filter(|walk| walk.walked(nodes, &sig)) {
                        *self.applied.borrow_mut() = walk.applied.take();
                        return walk.base.clone();
                    }
                    let base: std::sync::Arc<[tamarin_term::lterm::LNTerm]> =
                        maybe_non_normal_terms_by_fact(nodes, &sig).into();
                    *last = Some(LastWalk {
                        nodes: std::sync::Arc::downgrade(nodes),
                        sig: std::sync::Arc::downgrade(&sig),
                        base: base.clone(),
                        applied: None,
                    });
                    base
                })
            })
        };
        if base.is_empty() {
            return Ok(false);
        }
        let mut applied = self.applied.borrow_mut();
        if applied.as_ref().is_none_or(|a| &a.fsubst != fsubst) {
            *applied = Some(AppliedTerms::new(base, fsubst, applied.take()));
        }
        let applied = applied.as_mut().unwrap();
        let probed = applied.probed(vfresh_subst);
        if probed.is_empty() {
            return Ok(false);
        }
        let sig = self.algebra.maude_sig();
        let backend = self.algebra.backend();
        let hash = CheckMemo::hash(vfresh_subst, applied, &probed);
        if self.algebra.check_backend_status().is_ok() {
            let hit = CHECK_MEMO.with(|memo| {
                CheckMemo::of(&mut memo.borrow_mut(), &sig, backend).get(
                    hash,
                    vfresh_subst,
                    applied,
                    &probed,
                )
            });
            if let Some(creates_non_normal) = hit {
                // The memo's claim, checked where assertions run: the probe
                // gives the same answer.
                #[cfg(debug_assertions)]
                assert_eq!(
                    self.probe(applied, &probed, vfresh_subst, &sig)?,
                    creates_non_normal,
                    "check memo for {vfresh_subst:?}"
                );
                return Ok(creates_non_normal);
            }
        }
        let creates_non_normal = self.probe(applied, &probed, vfresh_subst, &sig)?;
        if self.algebra.check_backend_status().is_ok() {
            let entry = CheckMemoEntry::new(vfresh_subst, applied, &probed, creates_non_normal);
            CHECK_MEMO.with(|memo| {
                CheckMemo::of(&mut memo.borrow_mut(), &sig, backend).insert(hash, entry)
            });
        }
        Ok(creates_non_normal)
    }

    /// `any (not . nfApply subst) terms` over the terms at `probed`, in
    /// order: the terms a probe reads (see [`AppliedTerms::probed`]).
    fn probe(
        &self,
        applied: &mut AppliedTerms,
        probed: &[u32],
        vfresh_subst: &crate::tools::equation_store::LNSubstVFresh,
        sig: &tamarin_term::maude_sig::MaudeSig,
    ) -> Result<bool, tamarin_term::algebra_session::AlgebraError> {
        for &p in probed {
            let AppliedTerm {
                term: t,
                tvars,
                verdicts,
                ..
            } = &mut applied.terms[p as usize];
            // `dom(restrictVFresh tvars subst) == ∅` ⟺ no `tvar` is in the
            // subst's domain; such a term is not probed: the restriction is
            // empty and leaves `t` unchanged, so `t == t'` holds.
            debug_assert!(tvars.iter().any(|v| vfresh_subst.image_of(v).is_some()));
            let restriction = Restriction::new(vfresh_subst, tvars);
            let is_nf = match verdicts.get(&restriction) {
                Some(verdict) => {
                    // The key's claim, checked where assertions run: this
                    // restriction's `t'` has the verdict.
                    #[cfg(debug_assertions)]
                    {
                        let t_prime = restriction.t_prime(t, tvars);
                        assert_eq!(
                            t_prime == *t
                                || tamarin_term::norm::is_normal_on_backend(
                                    sig,
                                    &self.algebra,
                                    &t_prime
                                )?,
                            verdict.is_nf
                        );
                    }
                    verdict.is_nf
                }
                None => {
                    let t_prime = restriction.t_prime(t, tvars);
                    // Fast path: if subst doesn't change the term, it's still NF.
                    // Slow path: structural NF check (HS-faithful).  Mirrors HS
                    // `nfApply subst0 t = t == t' || nf' t' \`runReader\` hnd`
                    // where `nf' = nfViaHaskell` (Norm.hs) — run with the
                    // handle, as HS does: the st-rule arm needs Maude AC matching
                    // for rules whose LHS contains an Ac-/C-headed subterm, including
                    // user `[AC]` cancellation equations. This is
                    // the STRUCTURAL check, NOT `maude.reduce(t) == t`.  The
                    // distinction matters because Maude canonicalises AC operator
                    // arguments (multiset / mult / xor / nat-plus), so
                    // `mult(tid, x)` and `mult(x, tid)` are different `Eq`
                    // representations but both in NF.
                    let is_nf = t_prime == *t
                        || tamarin_term::norm::is_normal_on_backend(sig, &self.algebra, &t_prime)?;
                    verdicts.insert(restriction, Verdict { is_nf });
                    is_nf
                }
            };
            if !is_nf {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// Leave the applied terms to the next checker on the same walk (see
/// [`LastWalk::applied`]).
impl Drop for SubstNfChecker {
    fn drop(&mut self) {
        let (Some(base), Some(applied)) = (self.base.get(), self.applied.get_mut().take()) else {
            return;
        };
        // A thread being torn down has nothing left to hand on to.
        let _ = LAST_WALK.try_with(|last| {
            if let Some(walk) = last
                .borrow_mut()
                .as_mut()
                .filter(|walk| std::sync::Arc::ptr_eq(&walk.base, base))
            {
                walk.applied = Some(applied);
            }
        });
    }
}

#[cfg(test)]
#[path = "contradictions_tests.rs"]
mod tests;
