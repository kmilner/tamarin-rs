// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of `Theory.Constraint.Solver.Simplify`: `simplifySystem` applies
//! the non-splitting CR-rules (`SIMPLIFY_PASSES`, in Haskell's non-diff
//! order) until a whole iteration changes nothing. Branch and fresh-counter
//! ownership follows `constraint/solver/BRANCHING.md`.

use crate::constraint::solver::reduction::{
    continue_in_arms, ChangeIndicator, GoalCases, Reduction, SystemBranch, SystemOutcome,
};
use crate::tools::equation_store::LNSubst;
use crate::tools::subterm_store::nat_subterm_equalities;
use tamarin_utils::fresh::after_index;

type Pass = fn(&mut Reduction<'_>) -> Result<SystemOutcome, crate::prove::ProveError>;

const SIMPLIFY_PASSES: &[Pass] = &[
    enforce_fresh_node_uniqueness_pass,
    enforce_kd_fact_uniqueness_pass,
    enforce_ku_action_uniqueness_pass,
    enforce_edge_uniqueness_pass,
    solve_unique_actions_pass_fan_out,
    reduce_formulas_pass,
    eval_formula_atoms_pass,
    enforce_fresh_ordering_pass,
    propagate_subterm_obvious,
    simp_injective_fact_eq_mon_pass,
    merge_last_injective_fact_nodes,
    insert_implied_formulas_pass,
];

/// Upstream aec550a2: interfering nodes at the end of an injective fact's
/// lifetime must denote the same final event, unless strict order forbids it.
fn merge_last_injective_fact_nodes(
    red: &mut Reduction,
) -> Result<SystemOutcome, crate::prove::ProveError> {
    use crate::constraint::solver::contradictions::injective_interference_candidates;
    use crate::constraint::solver::goals::reachable_set_adj;
    use tamarin_term::rewriting::Equal;
    let Some(last) = red.sys.last_atom else {
        return Ok(SystemOutcome::Linear);
    };
    // Every candidate comes from an edge into `last` out of a conclusion
    // with an injective fact tag; with no such edge there is none, and the
    // before relation need not be built.
    if !has_injective_edge_into(red.ctx, &red.sys, last) {
        return Ok(SystemOutcome::Linear);
    }
    let adj = red.sys.build_always_before_adj();
    let candidates = injective_interference_candidates(red.ctx, &red.sys, &adj, |k| k == last);
    if candidates.is_empty() {
        return Ok(SystemOutcome::Linear);
    }
    let mut equations = Vec::new();
    for (_, j, k) in candidates {
        if reachable_set_adj(adj.map(), &j, false).contains(&k)
            || reachable_set_adj(adj.map(), &k, false).contains(&j)
        {
            red.mark_contradictory();
            return Ok(SystemOutcome::Contradictory);
        }
        let eq = Equal { lhs: j, rhs: k };
        if !equations.contains(&eq) {
            equations.push(eq);
        }
    }
    let result = red.solve_node_id_eqs(&equations);
    complete_solve(red, result)
}

/// Whether an edge into `k` leaves a conclusion whose fact tag is
/// injective, on some node with the edge's source id: the edges
/// `injective_interference_candidates` can draw a candidate into `k` from,
/// whichever of a repeated id's rules it reads.
fn has_injective_edge_into(
    ctx: &crate::constraint::solver::context::ProofContext,
    sys: &crate::constraint::system::System,
    k: crate::constraint::constraints::NodeId,
) -> bool {
    !ctx.injective_fact_insts.is_empty()
        && sys.edges.iter().any(|e| {
            e.tgt.0 == k
                && sys.nodes.iter().any(|(id, rule)| {
                    *id == e.src.0
                        && rule
                            .conclusions
                            .get(e.src.1 .0)
                            .is_some_and(|fa| ctx.is_injective_tag(&fa.tag))
                })
        })
}

/// The non-diff tail of HS `simplifySystem` (Simplify.hs), run once after
/// the fixpoint loop: `exploitUniqueMsgOrder`, `removeSolvedSplitGoals`,
/// `addNonInjectiveFactInstances`.
fn simp_post_loop_steps(red: &mut Reduction) -> Result<(), crate::prove::ProveError> {
    exploit_unique_msg_order(red);
    red.remove_solved_split_goals();
    add_non_injective_fact_instances(red)
}

/// Port of HS `simplifySystem` (Simplify.hs), returning every branch
/// produced by its goal and equality solves after running each to a fixpoint.
pub(crate) fn simplify_system_with_fanout(
    ctx: &crate::constraint::solver::context::ProofContext,
    sys: crate::constraint::system::System,
) -> Result<Vec<crate::constraint::system::System>, crate::prove::ProveError> {
    simplify_system_with_fanout_seeded(ctx, sys, 0)
}

/// Like [`simplify_system_with_fanout`] but continues from the producing
/// branch's fresh-counter position. `seed = 0` starts a detached reduction.
pub(crate) fn simplify_system_with_fanout_seeded(
    ctx: &crate::constraint::solver::context::ProofContext,
    sys: crate::constraint::system::System,
    seed: u64,
) -> Result<Vec<crate::constraint::system::System>, crate::prove::ProveError> {
    Ok(
        simplify_system_with_fanout_seeded_with_counters(ctx, sys, seed)?
            .into_iter()
            .map(|branch| branch.sys)
            .collect(),
    )
}

/// Counter-preserving form used by source saturation.
pub(crate) fn simplify_system_with_fanout_seeded_with_counters(
    ctx: &crate::constraint::solver::context::ProofContext,
    sys: crate::constraint::system::System,
    seed: u64,
) -> Result<Vec<SystemBranch>, crate::prove::ProveError> {
    use crate::constraint::solver::reduction::Reduction;
    let mut red = Reduction::new_inheriting(ctx, sys, seed);
    simplify_system_fan_out_inner_with_passes(&mut red, SIMPLIFY_PASSES)
}

/// Inner driver — mirrors the body of `simplify_system` but propagates
/// fan-out from two sources:
///   1. `solve_unique_actions_pass_fan_out` — when `solveGoal (ActionG)`
///      returns `GoalCases::Cases`.
///   2. `SystemOutcome::Cases` from any branching simplify pass.
///
/// Each branch continues with its own system and inherited FreshT counter,
/// including allocations that are no longer visible in the system.
fn simplify_system_fan_out_inner_with_passes(
    red: &mut Reduction,
    passes: &[Pass],
) -> Result<Vec<SystemBranch>, crate::prove::ProveError> {
    // Explicit fixpoint loop so we can break out on fan-out.
    // HS-faithful (Simplify.hs): no iteration cap — the loop
    // terminates only when a full pass reports `Unchanged`.
    loop {
        super::search::check_cancelled()?;
        red.subst_system()?;
        // Substitution is idempotent and is not one of the upstream pass
        // changes used to decide whether existential implications are stable.
        red.changed = ChangeIndicator::Unchanged;
        if let Some(branches) = continue_simplify_iteration(red, passes, 0)? {
            return Ok(branches);
        }
        if red.changed == ChangeIndicator::Unchanged {
            break;
        }
    }
    // Post-loop steps — same as `simplify_system`.
    simp_post_loop_steps(red)?;
    Ok(vec![SystemBranch {
        sys: std::mem::replace(&mut red.sys, crate::constraint::system::System::empty()),
        counter: red.fresh.next_index(),
    }])
}

/// Continue from the operation immediately after a split. Haskell's DisjT
/// resumes the lexical continuation before starting the next fixpoint
/// iteration; restarting at `substSystem` here changes both pass order and
/// fresh-allocation order.
fn continue_simplify_iteration(
    red: &mut Reduction,
    passes: &[Pass],
    mut next_pass: usize,
) -> Result<Option<Vec<SystemBranch>>, crate::prove::ProveError> {
    while let Some(pass) = passes.get(next_pass) {
        super::search::check_cancelled()?;
        let outcome = pass(red)?;
        next_pass += 1;
        let arms = match outcome {
            SystemOutcome::Linear => continue,
            SystemOutcome::Contradictory => return Ok(Some(Vec::new())),
            SystemOutcome::Cases(arms) => arms,
        };
        let changed = red.changed.or(ChangeIndicator::Changed);
        return Ok(Some(continue_simplify_branches(
            arms, red.ctx, passes, next_pass, changed,
        )?));
    }
    Ok(None)
}

fn continue_simplify_branches(
    arms: Vec<SystemBranch>,
    ctx: &crate::constraint::solver::context::ProofContext,
    passes: &[Pass],
    next_pass: usize,
    changed: ChangeIndicator,
) -> Result<Vec<SystemBranch>, crate::prove::ProveError> {
    let arms = arms
        .into_iter()
        .filter(|arm| !arm.sys.eq_store().is_false())
        .collect();
    continue_in_arms(ctx, arms, |branch| {
        branch.changed = changed;
        Ok(
            match continue_simplify_iteration(branch, passes, next_pass)? {
                Some(branches) => SystemOutcome::Cases(branches),
                None if branch.changed == ChangeIndicator::Changed => {
                    SystemOutcome::Cases(simplify_system_fan_out_inner_with_passes(branch, passes)?)
                }
                None => {
                    simp_post_loop_steps(branch)?;
                    SystemOutcome::Linear
                }
            },
        )
    })
}

/// `noContradictoryEqStore` after an equality solve: mark a failed solve
/// contradictory, pass every other outcome through.
fn complete_solve(
    red: &mut Reduction,
    res: std::result::Result<SystemOutcome, crate::prove::ProveError>,
) -> Result<SystemOutcome, crate::prove::ProveError> {
    let outcome = res?;
    if matches!(outcome, SystemOutcome::Contradictory) {
        red.mark_contradictory();
    }
    Ok(outcome)
}

/// HS `nonUnifiableNodes i j` (Simplify.hs, Contradictions.hs): both nodes
/// exist and their rule instances do not unify, so they are distinct in every
/// model.
pub(crate) fn non_unifiable_nodes(
    algebra: &tamarin_term::algebra_session::AlgebraSession,
    rules: &crate::constraint::system::NodeRuleMap<'_>,
    i: &crate::constraint::constraints::NodeId,
    j: &crate::constraint::constraints::NodeId,
) -> Result<bool, tamarin_term::algebra_session::AlgebraError> {
    non_unifiable_rules(algebra, rules.get(i).copied(), rules.get(j).copied())
}

/// [`non_unifiable_nodes`] over the two nodes' rules, already looked up:
/// `false` when either node is missing.
fn non_unifiable_rules(
    algebra: &tamarin_term::algebra_session::AlgebraSession,
    i: Option<&crate::rule::RuleACInst>,
    j: Option<&crate::rule::RuleACInst>,
) -> Result<bool, tamarin_term::algebra_session::AlgebraError> {
    match (i, j) {
        (Some(a), Some(b)) => Ok(!crate::rule::unifiable_rule_ac_insts(algebra, a, b)?),
        _ => Ok(false),
    }
}

/// Direct port of Haskell `addNonInjectiveFactInstances`
/// (Simplify.hs): collects (smaller, larger) pairs from
/// `nonInjectiveFactInstances` (Simplify.hs) and inserts each as
/// `LessAtom(smaller, larger, InjectiveFacts)`.
pub(crate) fn add_non_injective_fact_instances(
    red: &mut Reduction,
) -> Result<(), crate::prove::ProveError> {
    use crate::constraint::constraints::{LessAtom, Reason};
    let pairs = non_injective_fact_instances_pairs(red)?;
    for (a, b) in pairs {
        red.insert_less(LessAtom::new(a, b, Reason::InjectiveFacts));
    }
    Ok(())
}

/// Direct port of Haskell `Simplify.nonInjectiveFactInstances`
/// (Simplify.hs) — returns the (j, i) or (k, j) less-relation
/// pairs that should be added when injective facts are duplicated
/// across the system.  Distinct from
/// `Contradictions.nonInjectiveFactInstances` (used in our
/// `contradictions::contradictions` to detect the *contradiction*
/// case): the simplify variant infers a less-relation Haskell can
/// use to make progress without contradicting yet.
fn non_injective_fact_instances_pairs(
    red: &Reduction,
) -> Result<
    Vec<(
        crate::constraint::constraints::NodeId,
        crate::constraint::constraints::NodeId,
    )>,
    crate::prove::ProveError,
> {
    use crate::constraint::constraints::NodeId;
    let sys = &red.sys;
    let ctxt = red.ctx;
    let mut out: Vec<(NodeId, NodeId)> = Vec::new();
    if ctxt.injective_fact_insts.is_empty() {
        return Ok(out);
    }

    // Resolve node-id → rule via a once-built map instead of a linear
    // `nodes.iter().find` per lookup (see `System::node_rule_map`).
    let node_rule_map = sys.node_rule_map();
    let lookup_node =
        |id: &NodeId| -> Option<&crate::rule::RuleACInst> { node_rule_map.get(id).copied() };
    // HS runs the unifier purely, so a failed backend aborts the pass.
    let non_unifiable_nodes = |i: &NodeId, j: &NodeId| {
        non_unifiable_nodes(&ctxt.algebra, &node_rule_map, i, j)
            .map_err(|error| crate::prove::ProveError::maude("injective-fact unification", error))
    };
    // HS walks `S.toList sEdges` and `M.toList sNodes`.
    let edges_sorted = sys.edges_in_set_order();
    let nodes_sorted = sys.nodes_in_map_order();
    // The `alwaysBefore` adjacency is invariant across the edge/node loop
    // (`sys` is read-only), so build it once and query with
    // `always_before_with` instead of rebuilding the relation per pair.
    let ab_adj = sys.build_always_before_adj();
    // Every node is asked whether it reaches the edge's target `k`: one
    // reverse search per distinct `k` answers all of them. Built on the first
    // edge that gets that far.
    let mut reaching: Option<crate::constraint::system::ReachingSets> = None;
    for e in &edges_sorted {
        let (i, conc_idx) = (e.src.0, e.src.1);
        let k = e.tgt.0;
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
        let k_term = match k_fa_prem.terms().first() {
            Some(t) => t,
            None => continue,
        };
        let conflicting = |fa: &crate::fact::LNFact| -> bool {
            fa.tag == k_fa_prem.tag && fa.terms().first() == Some(k_term)
        };
        let reaching_k = reaching
            .get_or_insert_with(|| {
                crate::constraint::system::ReachingSets::new(
                    &ab_adj,
                    nodes_sorted.iter().map(|(j, _)| j),
                )
            })
            .row(&k);
        for ((j, j_rule), &j_reaches_k) in nodes_sorted.iter().zip(reaching_k) {
            if j == &i || j == &k {
                continue;
            }
            // Haskell's `guard (k ∈ reachableSet [j] less)` runs
            // *before* the case dispatch — so we require it up-front.
            // `j != k`, so this is `always_before_with(&ab_adj, j, &k)`.
            debug_assert_eq!(j_reaches_k, sys.always_before_with(&ab_adj, j, &k));
            if !j_reaches_k {
                continue;
            }
            let has_conflict = j_rule.premises.iter().any(conflicting)
                || j_rule.conclusions.iter().any(conflicting);
            if !has_conflict {
                continue;
            }
            // checkRuleJK: j<k and nonUnifiable(j, i) — return (j, i)
            if non_unifiable_nodes(j, &i)? {
                out.push((*j, i));
                continue;
            }
            // checkRuleIJ: i<j and nonUnifiable(k, j) — return (k, j)
            // Haskell's IJ branch uses `D.reachableSet [i] less`; we
            // mirror that with `i < j`.
            if sys.always_before_with(&ab_adj, &i, j) && non_unifiable_nodes(&k, j)? {
                out.push((k, *j));
            }
        }
    }
    Ok(out)
}

/// CR-rule *N6*, HS `exploitUniqueMsgOrder` (Simplify.hs): a term that is
/// both a KD conclusion and a KU action is deconstructed before it is
/// constructed. Each `M.fromList` keeps the last node for a repeated term.
///
/// The insertion is unconditional, including the reflexive `i < i` when one
/// node concludes `KD(m)` and acts `KU(m)`; the resulting cycle prunes source
/// cases from rules that misuse the reserved K facts (regression/trace/
/// issue515.spthy).
fn exploit_unique_msg_order(red: &mut Reduction) {
    use crate::constraint::constraints::{LessAtom, Reason};
    use std::collections::BTreeMap;
    let kd_concs: BTreeMap<_, _> = red
        .sys
        .all_kd_concs()
        .into_iter()
        .map(|(i, _, m)| (m.clone(), i))
        .collect();
    let ku_actions: BTreeMap<_, _> = red
        .sys
        .all_ku_actions()
        .into_iter()
        .map(|(i, _, m)| (m.clone(), i))
        .collect();
    let lesses: Vec<LessAtom> = kd_concs
        .iter()
        .filter_map(|(m, i)| {
            ku_actions
                .get(m)
                .map(|j| LessAtom::new(*i, *j, Reason::NormalForm))
        })
        .collect();
    for less in lesses {
        red.insert_less(less);
    }
}

/// CR-rule pass: `evalFormulaAtoms` (Haskell). Walks every guarded
/// formula in `sFormulas`, applies `partial_atom_valuation` to its
/// atoms, and re-inserts the simplified result. Atoms that evaluate
/// to a known truth value collapse to `gtrue`/`gfalse`, dropping
/// out of disjunctions or short-circuiting conjunctions.
pub(crate) fn eval_formula_atoms_pass(
    red: &mut Reduction,
) -> Result<SystemOutcome, crate::prove::ProveError> {
    use crate::guarded::{simplify_guarded_with, Guarded};
    // HS iterates `Stored.toList sFormulas`.
    let formulas = crate::constraint::system::formulas_in_set_order(&red.sys.formulas);
    // `applyChangeList`: every change is computed against the pre-pass
    // `valuation`, then applied in order.
    let mut change_list: Vec<(Guarded, Guarded)> = Vec::new();
    {
        let algebra = red.ctx.algebra.clone();
        let views = AtomViews::new(&red.sys);
        let reducible = algebra.maude_sig().reducible_fun_syms_fast.clone();
        let subterms =
            crate::tools::subterm_store::StoreValuation::new(&reducible, &red.sys.subterm_store);
        let val = |a: &crate::atom::Atom<tamarin_term::lterm::LNTerm>| {
            partial_atom_valuation_with(&red.sys, &algebra, &views, &subterms, a)
        };
        for fm in formulas.into_iter() {
            let simp = simplify_guarded_with(fm, &val)?;
            if &simp == fm {
                continue;
            }
            change_list.push((fm.clone(), simp));
        }
    }
    apply_formula_atom_changes(red, &change_list)
}

/// Continue the frozen evalFormulaAtoms change list in every equality branch.
/// Returning immediately on a split defers the remaining changes until after
/// substSystem, reopening knowledge goals under an intermediate substitution.
fn apply_formula_atom_changes(
    red: &mut Reduction,
    mut changes: &[(crate::guarded::Guarded, crate::guarded::Guarded)],
) -> Result<SystemOutcome, crate::prove::ProveError> {
    use crate::guarded::Guarded;
    while let Some(((fm, simp), rest)) = changes.split_first() {
        // Mark a disjunction's split goal solved before moving the original
        // formula to solved_formulas and inserting its simplified replacement.
        if let Guarded::Disj(items) = &fm {
            let disj_goal = crate::constraint::constraints::Goal::Disj(
                crate::constraint::constraints::Disj::new(items.to_vec()),
            );
            for (g, st) in red.sys.goals_mut().iter_mut() {
                if g == &disj_goal && !st.solved {
                    st.solved = true;
                    break;
                }
            }
        }
        // Remove the original formula and route the simplified one
        // through `insert_formula` — mirrors Haskell's
        // `evalFormulaAtoms` (Simplify.hs):
        //   modM sFormulas       $ S.delete fm
        //   modM sSolvedFormulas $ S.insert fm
        //   insertFormula fm'
        //
        // Critical: route `simp` through `insert_formula` so its atom
        // decomposition runs. A bare `Atom(Last(k))` must go through
        // `insertAtom`'s `last_atom` side effect; bypassing it leads to a
        // vacuous Simplify step downstream where Haskell goes straight to
        // Solve (injectivity_check class).
        red.sys.invalidate_max_var_idx_cache();
        red.sys.formulas_mut().retain(|f| **f != *fm);
        red.sys.insert_solved_formula(fm.clone());
        // `evalFormulaAtoms` (Simplify.hs) inserts every evaluated result.
        // This includes gtrue: `insertFormula` records the empty conjunction
        // as solved, so later passes recognize the completed formula.
        red.changed = ChangeIndicator::Changed;
        match red.insert_formula(simp.clone())? {
            SystemOutcome::Linear => changes = rest,
            SystemOutcome::Contradictory => return Ok(SystemOutcome::Contradictory),
            SystemOutcome::Cases(arms) => {
                return red
                    .continue_in_arms(arms, |branch| apply_formula_atom_changes(branch, rest));
            }
        }
    }
    Ok(SystemOutcome::Linear)
}

/// The two relations of a system that [`partial_atom_valuation_with`] reads,
/// each built when an atom first needs it: building them reads the system
/// only, so a pass that never asks pays for neither.
pub(super) struct AtomViews<'s> {
    sys: &'s crate::constraint::system::System,
    before: std::cell::OnceCell<crate::constraint::system::PrebuiltAdj>,
    rules: std::cell::OnceCell<crate::constraint::system::NodeRuleMap<'s>>,
}

impl<'s> AtomViews<'s> {
    pub(super) fn new(sys: &'s crate::constraint::system::System) -> Self {
        AtomViews {
            sys,
            before: std::cell::OnceCell::new(),
            rules: std::cell::OnceCell::new(),
        }
    }

    /// The pass's `rawLessRel`, HS's shared `before`.
    fn before(&self) -> &crate::constraint::system::PrebuiltAdj {
        self.before
            .get_or_init(|| self.sys.build_always_before_adj())
    }

    /// Each node id's rule.
    fn rules(&self) -> &crate::constraint::system::NodeRuleMap<'s> {
        self.rules.get_or_init(|| self.sys.node_rule_map())
    }
}

/// HS `partialAtomValuation` (Simplify.hs): `Some(b)` when the atom has truth
/// value `b` in every model of the system, `None` when unknown. `views` are
/// relations of `sys`.  HS runs its unifier purely, so a failed backend is an
/// error, never "unknown".
fn partial_atom_valuation_with(
    sys: &crate::constraint::system::System,
    algebra: &tamarin_term::algebra_session::AlgebraSession,
    views: &AtomViews<'_>,
    subterms: &crate::tools::subterm_store::StoreValuation<'_>,
    atom: &crate::atom::Atom<tamarin_term::lterm::LNTerm>,
) -> Result<Option<bool>, crate::prove::ProveError> {
    use crate::atom::ProtoAtom;
    let failed = |error| crate::prove::ProveError::maude("atom valuation unification", error);
    let non_unifiable_nodes =
        |i: &crate::constraint::constraints::NodeId, j: &crate::constraint::constraints::NodeId| {
            non_unifiable_nodes(algebra, views.rules(), i, j).map_err(failed)
        };
    Ok(match atom {
        ProtoAtom::Less(i, j) => {
            let (Some(ni), Some(nj)) = (eq_node_id(i), eq_node_id(j)) else {
                return Ok(None);
            };
            // HS guard order: `j before i` wins over `i before j` on a cycle.
            if ni == nj {
                return Ok(Some(false));
            }
            if sys.always_before_with(views.before(), &nj, &ni) {
                return Ok(Some(false));
            }
            if sys.always_before_with(views.before(), &ni, &nj) {
                return Ok(Some(true));
            }
            if sys.is_last(&ni) && sys.is_in_trace(&nj) {
                return Ok(Some(false));
            }
            if sys.is_last(&nj) && sys.is_in_trace(&ni) && non_unifiable_nodes(&ni, &nj)? {
                return Ok(Some(true));
            }
            None
        }
        ProtoAtom::EqE(x, y) => {
            if x == y {
                return Ok(Some(true));
            }
            // HS asks `unifiableLNTerms` before reading node ids.
            let unifiable = algebra
                .unifiable(&[tamarin_term::rewriting::Equal {
                    lhs: x.clone(),
                    rhs: y.clone(),
                }])
                .map_err(failed)?;
            if !unifiable {
                return Ok(Some(false));
            }
            use tamarin_term::lterm::lterm_node_id;
            let (Some(ni), Some(nj)) = (lterm_node_id(x), lterm_node_id(y)) else {
                return Ok(None);
            };
            if sys.always_before_with(views.before(), &ni, &nj)
                || sys.always_before_with(views.before(), &nj, &ni)
                || non_unifiable_nodes(&ni, &nj)?
            {
                return Ok(Some(false));
            }
            None
        }
        ProtoAtom::Action(t, lnfa) => {
            let Some(n) = eq_node_id(t) else {
                return Ok(None);
            };
            // `ActionG i fa` membership counts solved goals too.
            for (g, _st) in sys.goals.iter() {
                if let crate::constraint::constraints::Goal::Action(gi, gfa) = g
                    && gi == &n
                    && gfa == lnfa
                {
                    return Ok(Some(true));
                }
            }
            let Some(rule) = views.rules().get(&n).copied() else {
                return Ok(None);
            };
            if rule.actions.iter().any(|a| a == lnfa) {
                return Ok(Some(true));
            }
            // False when no action unifies with `fa`.
            for a in &rule.actions {
                if crate::rule::unifiable_ln_facts(algebra, lnfa, a).map_err(failed)? {
                    return Ok(None);
                }
            }
            Some(false)
        }
        ProtoAtom::Last(t) => {
            let Some(n) = eq_node_id(t) else {
                return Ok(None);
            };
            // HS `Last i` (Simplify.hs); `nodesAfter` walks `rawLessRel`,
            // which includes unsolved chains.
            if sys.is_last(&n) {
                return Ok(Some(true));
            }
            if crate::constraint::solver::goals::reachable_set_adj(views.before().map(), &n, false)
                .iter()
                .any(|j| sys.is_in_trace(j))
            {
                return Ok(Some(false));
            }
            // Final fallback: if there's a recorded last_atom and it's
            // non-unifiable with n, then n cannot be last.
            if let Some(la) = &sys.last_atom
                && non_unifiable_nodes(&n, la)?
            {
                return Ok(Some(false));
            }
            None
        }
        // HS `Subterm small big -> isTrueFalse reducible (Just sst) (small, big)`
        // (Simplify.hs).
        ProtoAtom::Subterm(small, big) => subterms.is_true_false(small, big),
        _ => None,
    })
}

/// The node id `partial_atom_valuation_with` reads out of a timepoint term
/// (HS `ltermNodeId'`): any variable leaf, coerced to `LSort::Node` where
/// Haskell errors on another sort.
fn eq_node_id(t: &tamarin_term::lterm::LNTerm) -> Option<crate::constraint::constraints::NodeId> {
    let tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(v)) = t else {
        return None;
    };
    Some(tamarin_term::lterm::LVar::new(
        v.name,
        tamarin_term::lterm::LSort::Node,
        v.idx,
    ))
}

/// Checking mode for semi-naive matching (`TAM_IMPLIED_CHECK` set): every
/// run of the implied-formulas pass also enumerates every assignment and
/// asserts that it adds the same instances in the same order.
static IMPLIED_CHECK: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("TAM_IMPLIED_CHECK").is_some());

/// Actions matched against guards by one run of the implied-formulas pass
/// from which on the system keeps a record of the run (see
/// `implied_record`).
const MATCHING_WORTH_RECORDING: u64 = 16;

/// CR-rule *S_∀*, HS `insertImpliedFormulas` (Simplify.hs) over
/// `impliedFormulas` (System.hs): instantiate each universal formula and
/// lemma at every matching assignment of the system's actions. Assignments
/// that an earlier run on the system already enumerated are skipped (see
/// `implied_record`).
fn insert_implied_formulas_pass(
    red: &mut Reduction,
) -> Result<SystemOutcome, crate::prove::ProveError> {
    use crate::atom::Atom as AAtom;
    use crate::atom::ProtoAtom;
    use crate::formula::Quantifier;
    use crate::guarded::Guarded;
    use tamarin_term::lterm::{LNTerm, LVar};

    fn has_existential(formula: &Guarded) -> bool {
        match formula {
            Guarded::Atom(_) => false,
            Guarded::GGuarded { qua, body, .. } => *qua == Quantifier::Ex || has_existential(body),
            Guarded::Disj(items) | Guarded::Conj(items) => items.iter().any(has_existential),
        }
    }
    // Temporary duplicate nodes can otherwise repeatedly generate witnesses
    // for the same existential obligation. Match upstream's stable-pass gate.
    let stable = red.changed == ChangeIndicator::Unchanged;
    let seed = after_index(crate::constraint::solver::reduction::bounds_max(&red.sys));

    // `impliedFormulas` (System.hs) opens every universal, including
    // residual formulas with no binders. `openGuarded` (Guarded.hs) freshens
    // bound variables throughout the guards and body before matching.
    // All binders in this pass share one FreshT-style counter seeded beyond
    // the live system and ambient fresh-variable supply.
    let mut fresh = tamarin_utils::fresh::FastFreshState::seeded(seed);
    // `Stored.toList sFormulas ++ Stored.toList sLemmas`, as stored.
    fn in_set_order(store: &[std::sync::Arc<Guarded>]) -> Vec<&std::sync::Arc<Guarded>> {
        let mut ordered: Vec<&std::sync::Arc<Guarded>> = store.iter().collect();
        // `Arc`'s order is its value's.
        ordered.sort();
        ordered
    }
    type Opened<'f> = (
        &'f std::sync::Arc<Guarded>,
        Vec<LVar>,
        Vec<AAtom<LNTerm>>,
        Guarded,
    );
    let universals: Vec<Opened<'_>> = in_set_order(&red.sys.formulas)
        .into_iter()
        .chain(in_set_order(&red.sys.lemmas))
        .filter(|f| stable || !has_existential(f))
        .filter_map(|closed| match &**closed {
            f @ Guarded::GGuarded {
                qua: Quantifier::All,
                ..
            } => {
                let (_, xs, new_guards, new_body) = crate::guarded::open_guarded(f, &mut fresh)
                    .expect("the arm matched a universal GGuarded");
                Some((closed, xs, new_guards, new_body))
            }
            // Upstream #958: non-universal safety assumptions (including
            // false and ground Boolean formulas) still require reduction.
            // An empty matching prefix emits the formula itself through the
            // same dedup/insertion path. Existential reuse lemmas are not
            // assumptions that may be forced into every proof state.
            f if crate::guarded::is_safety_formula(f) => {
                Some((closed, Vec::new(), Vec::new(), f.clone()))
            }
            _ => None,
        })
        .collect();
    if universals.is_empty() {
        return Ok(SystemOutcome::Linear);
    }

    // HS `allActions` (System.hs).
    let sys_actions = red.sys.all_actions();

    // Lookup-only index of `sys_actions` by fact tag (HS `matchFact` compares
    // whole tags, so `!Mark` never matches `Mark`), ascending within a tag,
    // so matching visits the same actions in the same order.
    let mut actions_by_tag: tamarin_utils::FastMap<crate::fact::FactTag, Vec<u32>> =
        tamarin_utils::FastMap::default();
    for (ai, (_, fa)) in sys_actions.iter().enumerate() {
        actions_by_tag.entry(fa.tag).or_default().push(ai as u32);
    }

    // Semi-naive matching against the system's last run (see
    // `implied_record`).
    let previous = red.sys.implied_record.clone();
    let mut record_run = super::implied_record::RecordRun::new(
        previous.as_deref(),
        &sys_actions,
        &red.sys.formulas,
        &red.sys.solved_formulas,
    );

    let algebra = red.ctx.algebra.clone();
    let mut new_formulas: Vec<Guarded> = Vec::new();
    let mut attempts = 0;
    // Stored formulas are kept in stored normal form, so a normalised
    // candidate is compared structurally, as `Stored.notMember` does.
    debug_assert!(red
        .sys
        .formulas
        .iter()
        .chain(red.sys.solved_formulas.iter())
        .all(|f| crate::guarded::normalise_stored_formula_cow(f).is_none()));
    let check = *IMPLIED_CHECK;
    let mut full_formulas: Vec<Guarded> = Vec::new();
    for (closed, vars, guards, body) in &universals {
        // HS `prepare` / `sortGAtoms` (System.hs, Guarded.hs): actions, then
        // equalities, drive matching in that order; the remaining atoms
        // become preconditions of the instance.
        let action_guards: Vec<&AAtom<LNTerm>> = guards
            .iter()
            .filter(|a| matches!(a, ProtoAtom::Action(_, _)))
            .collect();
        let eq_guards: Vec<&AAtom<LNTerm>> = guards
            .iter()
            .filter(|a| matches!(a, ProtoAtom::EqE(_, _)))
            .collect();
        let mut driving_guards: Vec<&AAtom<LNTerm>> = Vec::new();
        driving_guards.extend(action_guards);
        driving_guards.extend(eq_guards);
        let other_guards: Vec<&AAtom<LNTerm>> = guards
            .iter()
            .filter(|a| !matches!(a, ProtoAtom::Action(_, _) | ProtoAtom::EqE(_, _)))
            .collect();

        // The leaves of earlier runs that this run need not visit again.
        let plan = record_run.plan(closed, &sys_actions);
        let seminaive = plan.novelty.as_ref().map(|novelty| {
            let mut new_from = vec![false; driving_guards.len() + 1];
            for j in (0..driving_guards.len()).rev() {
                new_from[j] = new_from[j + 1]
                    || matches!(driving_guards[j], ProtoAtom::Action(_, fa) if novelty.new_tags.contains(&fa.tag));
            }
            SemiNaive {
                is_new: &novelty.is_new,
                new_from,
            }
        });
        let mut visited = Vec::new();
        // With no driving guards this emits the single empty-substitution
        // instance `gall [] otherAtoms succedent`.
        GuardWalk {
            algebra: &algebra,
            vars,
            pattern_vars: vars.iter().map(|v| (v.name, v.idx)).collect(),
            guards: &driving_guards,
            sys_actions: &sys_actions,
            actions_by_tag: &actions_by_tag,
            body,
            sys: &red.sys,
            other_guards: &other_guards,
            out: &mut new_formulas,
            seminaive,
            leaves: Some(&mut visited),
            slots: &record_run.slots,
            path: Vec::new(),
            attempts: 0,
        }
        .run()
        .map(|n| attempts += n)?;
        if check {
            try_match_all_guards(
                &algebra,
                vars,
                &driving_guards,
                &sys_actions,
                &actions_by_tag,
                body,
                &red.sys,
                &other_guards,
                &mut full_formulas,
            )?;
        }
        // A leaf that still mentions a binder of this run would be built
        // differently by the next.
        let exact = visited
            .iter()
            .all(|leaf| crate::guarded::max_var_idx(&leaf.instance) < seed);
        record_run.enumerated(closed, plan.carried, visited, exact);
    }
    if check {
        assert_eq!(
            new_formulas, full_formulas,
            "semi-naive implied formulas differ from full enumeration"
        );
    }
    // A record is kept where matching costs more than keeping it: on a
    // system that has one, or after a run that matched enough actions.
    let record = (record_run.continues() || attempts >= MATCHING_WORTH_RECORDING).then(|| {
        // Universals an unstable run leaves out stay recorded while the
        // system holds them.
        let held: tamarin_utils::FastSet<*const Guarded> = if stable {
            Default::default()
        } else {
            red.sys
                .formulas
                .iter()
                .chain(red.sys.lemmas.iter())
                .map(std::sync::Arc::as_ptr)
                .collect()
        };
        std::sync::Arc::new(
            record_run.finish(&sys_actions, |f| held.contains(&std::sync::Arc::as_ptr(f))),
        )
    });
    if new_formulas.is_empty() {
        red.sys.implied_record = record;
        return Ok(SystemOutcome::Linear);
    }
    red.sys.implied_record = record;
    red.changed = ChangeIndicator::Changed;
    red.insert_formulas(new_formulas)
}

/// Try every assignment of system actions to the universal's action
/// guards. For each consistent assignment that binds all universal
/// vars, instantiate the body and add to `new_formulas`.
pub(crate) fn try_match_all_guards(
    algebra: &tamarin_term::algebra_session::AlgebraSession,
    vars: &[tamarin_term::lterm::LVar],
    action_guards: &[&crate::atom::Atom<tamarin_term::lterm::LNTerm>],
    sys_actions: &[(crate::constraint::constraints::NodeId, &crate::fact::LNFact)],
    // Pass-invariant name index over `sys_actions` (see
    // `insert_implied_formulas_pass`): the Action-guard arm iterates only the
    // name-equal group, in original `sys_actions` order.
    actions_by_tag: &tamarin_utils::FastMap<crate::fact::FactTag, Vec<u32>>,
    body: &crate::guarded::Guarded,
    sys: &crate::constraint::system::System,
    other_guards: &[&crate::atom::Atom<tamarin_term::lterm::LNTerm>],
    out: &mut Vec<crate::guarded::Guarded>,
) -> Result<(), crate::prove::ProveError> {
    GuardWalk {
        algebra,
        vars,
        pattern_vars: vars.iter().map(|v| (v.name, v.idx)).collect(),
        guards: action_guards,
        sys_actions,
        actions_by_tag,
        body,
        sys,
        other_guards,
        out,
        seminaive: None,
        leaves: None,
        slots: &[],
        path: Vec::new(),
        attempts: 0,
    }
    .run()
    .map(|_| ())
}

/// Which assignments a semi-naive walk may skip (see `implied_record`): those
/// using only actions some recorded action equals.
struct SemiNaive<'a> {
    /// Per system action: no recorded action equals it.
    is_new: &'a [bool],
    /// Per guard index `j` (and one past the last): whether some action guard
    /// at `j` or later shares its fact tag with a new action, so that an
    /// assignment completed from `j` on can still use a new action.
    new_from: Vec<bool>,
}

/// [`try_match_all_guards`]'s enumeration, which can skip the assignments of
/// a [`SemiNaive`] and record the instance of every assignment it visits.
struct GuardWalk<'a, 'o> {
    algebra: &'a tamarin_term::algebra_session::AlgebraSession,
    vars: &'a [tamarin_term::lterm::LVar],
    /// The universal's bound variables, as `(name, idx)`.
    pattern_vars: std::collections::BTreeSet<(&'static str, u64)>,
    guards: &'a [&'a crate::atom::Atom<tamarin_term::lterm::LNTerm>],
    sys_actions: &'a [(
        crate::constraint::constraints::NodeId,
        &'a crate::fact::LNFact,
    )],
    actions_by_tag: &'a tamarin_utils::FastMap<crate::fact::FactTag, Vec<u32>>,
    body: &'a crate::guarded::Guarded,
    sys: &'a crate::constraint::system::System,
    other_guards: &'a [&'a crate::atom::Atom<tamarin_term::lterm::LNTerm>],
    out: &'o mut Vec<crate::guarded::Guarded>,
    seminaive: Option<SemiNaive<'a>>,
    leaves: Option<&'o mut Vec<super::implied_record::Leaf>>,
    /// The record slot of each system action, when recording leaves.
    slots: &'a [u32],
    /// The slots of the actions of the assignment being built, in guard
    /// order.
    path: Vec<u32>,
    /// Actions matched against a guard so far.
    attempts: u64,
}

impl GuardWalk<'_, '_> {
    /// Enumerate, returning the number of actions matched against a guard.
    fn run(mut self) -> Result<u64, crate::prove::ProveError> {
        // Without a semi-naive restriction every assignment counts as using
        // a new action.
        let uses_new = self.seminaive.is_none();
        self.rec(0, &Bindings::default(), uses_new)?;
        Ok(self.attempts)
    }

    fn rec(
        &mut self,
        guard_idx: usize,
        acc: &Bindings,
        uses_new: bool,
    ) -> Result<(), crate::prove::ProveError> {
        use crate::atom::ProtoAtom;
        use crate::guarded::subst_guarded;
        if !uses_new
            && self
                .seminaive
                .as_ref()
                .is_some_and(|sn| !sn.new_from[guard_idx])
        {
            return Ok(());
        }
        if guard_idx == self.guards.len() {
            // Every driving guard matched: the instance is
            // `gall [] otherAtoms succedent` under the substitution. Atom
            // valuation is left to `evalFormulaAtoms`, as in Haskell.
            let surviving_gatoms: Vec<crate::atom::Atom<crate::formula::BLNTerm>> = self
                .other_guards
                .iter()
                .map(|g| {
                    crate::guarded::lift_free_atom(&crate::atom::map_atom(g, &mut |t| {
                        tamarin_term::apply::Apply::apply(t.clone(), acc)
                    }))
                })
                .collect();
            let body_subst = subst_guarded(self.body, &acc.to_subst());
            // HS `insertImpliedFormulas` normalises each instance before its
            // membership test against both stores (150f5eba).
            let implied = crate::guarded::normalise_stored_formula_owned(crate::guarded::gall(
                Vec::new(),
                surviving_gatoms,
                body_subst,
            ));
            let stored = super::implied_record::find_stored(
                &self.sys.formulas,
                &self.sys.solved_formulas,
                &implied,
            );
            if let Some(leaves) = self.leaves.as_deref_mut() {
                leaves.push(super::implied_record::Leaf::new(
                    &implied,
                    self.path.as_slice().into(),
                    stored.clone(),
                ));
            }
            if stored.is_none() && !self.out.contains(&implied) {
                self.out.push(implied);
            }
            return Ok(());
        }
        match self.guards[guard_idx] {
            ProtoAtom::Action(g_time, g_fact) => {
                // `applySkAction subst (a, fa)` (System.hs).
                let g_fact_subst = tamarin_term::apply::Apply::apply(g_fact.clone(), acc);
                let g_time_subst = tamarin_term::apply::Apply::apply(g_time.clone(), acc);
                let tag_group = self
                    .actions_by_tag
                    .get(&g_fact_subst.tag)
                    .map(|v| v.as_slice())
                    .unwrap_or(&[]);
                for &ai in tag_group {
                    let (i, fa_sys) = &self.sys_actions[ai as usize];
                    if g_fact_subst.arity() != fa_sys.arity() {
                        continue;
                    }
                    let uses_new_here = uses_new
                        || self
                            .seminaive
                            .as_ref()
                            .is_some_and(|sn| sn.is_new[ai as usize]);
                    // An assignment without a new action so far that cannot
                    // take one later is skipped before matching.
                    if !uses_new_here
                        && self
                            .seminaive
                            .as_ref()
                            .is_some_and(|sn| !sn.new_from[guard_idx + 1])
                    {
                        continue;
                    }
                    // Each AC matcher is its own candidate (`candidateSubsts`).
                    self.attempts += 1;
                    let substs_here = match_atom_bindings(
                        self.algebra,
                        self.vars,
                        &self.pattern_vars,
                        &g_fact_subst,
                        &g_time_subst,
                        i,
                        fa_sys.terms(),
                    )?;
                    for subst_here in substs_here {
                        let Some(combined) = combine_substs(acc, &subst_here) else {
                            continue;
                        };
                        if self.leaves.is_some() {
                            self.path.push(self.slots[ai as usize]);
                        }
                        let result = self.rec(guard_idx + 1, &combined, uses_new_here);
                        if self.leaves.is_some() {
                            self.path.pop();
                        }
                        result?;
                    }
                }
            }
            ProtoAtom::EqE(s, t) => {
                // `candidateSubsts subst ((GEqE s' t'):as)` (System.hs): the
                // side without unbound pattern variables is the subject.
                let s_subst = tamarin_term::apply::Apply::apply(s.clone(), acc);
                let t_subst = tamarin_term::apply::Apply::apply(t.clone(), acc);
                let s_has_pat = atom_has_unbound_pattern_var(&s_subst, self.vars);
                let t_has_pat = atom_has_unbound_pattern_var(&t_subst, self.vars);
                let (subj_term, pat_term) = match (s_has_pat, t_has_pat) {
                    (false, _) => (s_subst, t_subst),
                    (true, false) => (t_subst, s_subst),
                    // Haskell errors here (`formulaToGuarded` rules it out);
                    // drop the assignment.
                    (true, true) => return Ok(()),
                };
                // `matchTerm term pat` (Guarded.hs).
                for m in
                    match_skolemized(self.algebra, &self.pattern_vars, &[(&subj_term, &pat_term)])?
                {
                    let subst_here = Bindings::from_list(m);
                    let Some(combined) = combine_substs(acc, &subst_here) else {
                        continue;
                    };
                    self.rec(guard_idx + 1, &combined, uses_new)?;
                }
            }
            _ => (),
        }
        Ok(())
    }
}

/// A substitution as its bindings in ascending variable order, none binding
/// a variable to itself: the contents of an `LNSubst`, kept in a vector for
/// the guard walk, which builds one per matcher and per step. It answers
/// every lookup as the `LNSubst` with these bindings does, so a term or fact
/// rewritten with it is the one the `LNSubst` gives.
#[derive(Debug, Clone, Default, PartialEq)]
struct Bindings(Vec<(tamarin_term::lterm::LVar, tamarin_term::lterm::LNTerm)>);

impl Bindings {
    /// `LNSubst::from_list`: trivial bindings are dropped, then a later
    /// binding of a variable replaces an earlier one.
    fn from_list(
        pairs: impl IntoIterator<Item = (tamarin_term::lterm::LVar, tamarin_term::lterm::LNTerm)>,
    ) -> Self {
        Self::last_wins(pairs.into_iter().filter(|(v, t)| !binds_to_itself(v, t)))
    }

    /// `LNSubst::from_map` of a map built by inserting `pairs` in order: a
    /// later binding of a variable replaces an earlier one, then trivial
    /// bindings are dropped.
    fn from_inserts(
        pairs: impl IntoIterator<Item = (tamarin_term::lterm::LVar, tamarin_term::lterm::LNTerm)>,
    ) -> Self {
        let mut bindings = Self::last_wins(pairs);
        bindings.0.retain(|(v, t)| !binds_to_itself(v, t));
        bindings
    }

    /// The bindings sorted by variable, keeping the last of each variable.
    fn last_wins(
        pairs: impl IntoIterator<Item = (tamarin_term::lterm::LVar, tamarin_term::lterm::LNTerm)>,
    ) -> Self {
        let mut pairs: Vec<_> = pairs.into_iter().collect();
        // Stable, so the bindings of one variable keep their order.
        pairs.sort_by_key(|a| a.0);
        let mut out: Vec<(tamarin_term::lterm::LVar, tamarin_term::lterm::LNTerm)> =
            Vec::with_capacity(pairs.len());
        for (v, t) in pairs {
            match out.last_mut() {
                Some(last) if last.0 == v => last.1 = t,
                _ => out.push((v, t)),
            }
        }
        Bindings(out)
    }

    /// The `LNSubst` with these bindings.
    fn to_subst(&self) -> LNSubst {
        LNSubst::from_map(self.0.iter().cloned().collect())
    }

    /// The binding of `v`, if any.
    fn image_of(&self, v: &tamarin_term::lterm::LVar) -> Option<&tamarin_term::lterm::LNTerm> {
        self.0
            .binary_search_by(|(k, _)| k.cmp(v))
            .ok()
            .map(|at| &self.0[at].1)
    }
}

impl tamarin_term::apply::LeafSubst for Bindings {
    type Const = tamarin_term::lterm::Name;
    type Var = tamarin_term::lterm::LVar;

    fn image_of(&self, v: &tamarin_term::lterm::LVar) -> Option<&tamarin_term::lterm::LNTerm> {
        Bindings::image_of(self, v)
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl crate::fact::FactSubst for Bindings {}

/// Whether `t` is the variable `v` itself, a binding `LNSubst` drops.
fn binds_to_itself(v: &tamarin_term::lterm::LVar, t: &tamarin_term::lterm::LNTerm) -> bool {
    matches!(t, tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(w)) if w == v)
}

/// Combine two substitutions. If they map the same key to different
/// terms, return None. Otherwise return the union.
///
/// Both iterate in key order, so the union is merged in one pass. Neither
/// binds a variable to itself, so neither does the union.
fn combine_substs(a: &Bindings, b: &Bindings) -> Option<Bindings> {
    use std::cmp::Ordering;
    let mut merged: Vec<(tamarin_term::lterm::LVar, tamarin_term::lterm::LNTerm)> =
        Vec::with_capacity(a.0.len() + b.0.len());
    let mut a_items = a.0.iter().peekable();
    let mut b_items = b.0.iter().peekable();
    loop {
        let next = match (a_items.peek(), b_items.peek()) {
            (Some((ka, _)), Some((kb, _))) => ka.cmp(kb),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => break,
        };
        let (k, v) = match next {
            Ordering::Less => a_items.next()?,
            Ordering::Greater => b_items.next()?,
            Ordering::Equal => {
                let (_, va) = a_items.next()?;
                let binding = b_items.next()?;
                if *va != binding.1 {
                    return None;
                }
                binding
            }
        };
        merged.push((*k, v.clone()));
    }
    Some(Bindings(merged))
}

/// True iff a term mentions any `LVar` whose `(name, idx)` is in `vars` —
/// i.e. there's a pattern variable that hasn't yet been substituted.  Used by
/// the `EqE` guard arm of `try_match_all_guards` to pick which side of the
/// equality is the pattern (the side with unbound pattern vars).
fn atom_has_unbound_pattern_var(
    t: &tamarin_term::lterm::LNTerm,
    vars: &[tamarin_term::lterm::LVar],
) -> bool {
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;
    match t {
        Term::Lit(Lit::Var(v)) => vars.iter().any(|p| p.name == v.name && p.idx == v.idx),
        Term::Lit(Lit::Con(_)) => false,
        Term::App(_, args) => args.iter().any(|a| atom_has_unbound_pattern_var(a, vars)),
    }
}

/// [`match_atom_bindings`] as `LNSubst`s.
#[cfg(test)]
fn match_atom_via_session(
    algebra: &tamarin_term::algebra_session::AlgebraSession,
    vars: &[tamarin_term::lterm::LVar],
    pattern_vars: &std::collections::BTreeSet<(&'static str, u64)>,
    g_fact: &crate::fact::LNFact,
    g_time: &tamarin_term::lterm::LNTerm,
    i: &crate::constraint::constraints::NodeId,
    sys_args: &[tamarin_term::lterm::LNTerm],
) -> Result<Vec<LNSubst>, crate::prove::ProveError> {
    Ok(
        match_atom_bindings(algebra, vars, pattern_vars, g_fact, g_time, i, sys_args)?
            .iter()
            .map(Bindings::to_subst)
            .collect(),
    )
}

/// HS `matchAction` (Guarded.hs) for one guard against one system action:
/// the matchers binding the universal's variables (`pattern_vars`).
fn match_atom_bindings(
    algebra: &tamarin_term::algebra_session::AlgebraSession,
    vars: &[tamarin_term::lterm::LVar],
    pattern_vars: &std::collections::BTreeSet<(&'static str, u64)>,
    g_fact: &crate::fact::LNFact,
    g_time: &tamarin_term::lterm::LNTerm,
    i: &crate::constraint::constraints::NodeId,
    sys_args: &[tamarin_term::lterm::LNTerm],
) -> Result<Vec<Bindings>, crate::prove::ProveError> {
    use tamarin_term::term::Term as LTerm;
    use tamarin_term::vterm::Lit as LLit;
    // The time's binding, if the time is a universal's variable.
    let mut base_subst: Option<(tamarin_term::lterm::LVar, tamarin_term::lterm::LNTerm)> = None;

    // The time is matched with the fact: an unbound universal binds to `i`;
    // a time already bound by an earlier guard (a skolem constant in
    // Haskell) must be `i` itself.
    let LTerm::Lit(LLit::Var(g_t)) = g_time else {
        return Ok(Vec::new());
    };
    if vars.iter().any(|v| v.name == g_t.name && v.idx == g_t.idx) {
        // `i.name` is interned already, so the variable is built in place
        // rather than through `LVar::new`, which would intern it again.
        base_subst = Some((
            *g_t,
            tamarin_term::vterm::var_term(tamarin_term::lterm::LVar {
                name: i.name,
                sort: tamarin_term::lterm::LSort::Node,
                idx: i.idx,
            }),
        ));
    } else if !(g_t.name == i.name && g_t.idx == i.idx) {
        // Bound (ground) time that is not this system node — no match.
        return Ok(Vec::new());
    }

    // HS `matchFact` (Guarded.hs): one problem over all argument pairs.
    let pairs: Vec<(&tamarin_term::lterm::LNTerm, &tamarin_term::lterm::LNTerm)> =
        sys_args.iter().zip(g_fact.terms().iter()).collect();
    Ok(match_skolemized(algebra, pattern_vars, &pairs)?
        .into_iter()
        .map(|m| Bindings::from_inserts(base_subst.iter().cloned().chain(m)))
        .collect())
}

/// HS `solveMatchLTerm` on skolemised `(subject, pattern)` pairs
/// (`matchAction` / `matchTerm`, Guarded.hs): only the universal's variables
/// (`pattern_vars`) bind, and only an AC problem goes to Maude. Returns each
/// matcher's bindings of those variables.
fn match_skolemized(
    algebra: &tamarin_term::algebra_session::AlgebraSession,
    pattern_vars: &std::collections::BTreeSet<(&'static str, u64)>,
    pairs: &[(&tamarin_term::lterm::LNTerm, &tamarin_term::lterm::LNTerm)],
) -> Result<
    Vec<Vec<(tamarin_term::lterm::LVar, tamarin_term::lterm::LNTerm)>>,
    crate::prove::ProveError,
> {
    use tamarin_term::algebra_provenance::SolverAnswer;
    use tamarin_term::unification::{solve_match_pairs, MatchOutcome};
    // An empty problem has the empty matcher on every backend.
    if pairs.is_empty() {
        return Ok(vec![Vec::new()]);
    }
    let bindable = |v: &tamarin_term::lterm::LVar| pattern_vars.contains(&(v.name, v.idx));
    // Proved-only asks the matcher every time
    // (`AlgebraBackend::may_settle_matches_in_rust`).
    let local = if algebra.backend().may_settle_matches_in_rust() {
        solve_match_pairs(
            &tamarin_term::lterm::sort_of_name,
            &bindable,
            pairs.iter().copied(),
        )
    } else {
        MatchOutcome::NeedsAc
    };
    algebra.record_solver(match local {
        MatchOutcome::NeedsAc => SolverAnswer::GuardMatchSentOn,
        _ => SolverAnswer::GuardMatchLocal,
    });
    match local {
        MatchOutcome::Matched(s) => Ok(vec![s.iter().map(|(v, t)| (*v, t.clone())).collect()]),
        MatchOutcome::NoMatcher => Ok(Vec::new()),
        MatchOutcome::NeedsAc => {
            let eqs: Vec<_> = pairs
                .iter()
                .map(|(subject, pattern)| tamarin_term::rewriting::Equal {
                    lhs: (*pattern).clone(),
                    rhs: (*subject).clone(),
                })
                .collect();
            // A Maude failure is an error, never an absent match.
            let matches = algebra
                .match_eqs_skolemize_both(&eqs, pattern_vars)
                .map_err(|error| crate::prove::ProveError::maude("", error))?;
            Ok(matches
                .into_iter()
                .map(|m| m.into_iter().filter(|(v, _)| bindable(v)).collect())
                .collect())
        }
    }
}

/// HS `merge solver candidates` (Simplify.hs) over `(key, payload, node)`
/// candidates: group by key (ascending, stable), keep each group's first
/// entry, and solve the payload equalities with `solve_payload_eqs` and the
/// node-id equalities in every resulting branch.
fn merge_candidates<K, P, F>(
    red: &mut Reduction,
    candidates: Vec<(K, P, crate::constraint::constraints::NodeId)>,
    solve_payload_eqs: F,
) -> Result<SystemOutcome, crate::prove::ProveError>
where
    K: Ord,
    P: Clone + PartialEq,
    F: Fn(
        &mut Reduction,
        &[tamarin_term::rewriting::Equal<P>],
    ) -> std::result::Result<SystemOutcome, crate::prove::ProveError>,
{
    use crate::constraint::constraints::NodeId;
    if candidates.len() < 2 {
        return Ok(SystemOutcome::Linear);
    }
    let mut by_key: std::collections::BTreeMap<K, Vec<(NodeId, P)>> =
        std::collections::BTreeMap::new();
    for (key, payload, i) in candidates {
        by_key.entry(key).or_default().push((i, payload));
    }
    let mut groups = Vec::new();
    for (_key, group) in by_key {
        if group.len() < 2 {
            continue;
        }
        let mut node_eqs: Vec<tamarin_term::rewriting::Equal<NodeId>> = Vec::new();
        let mut payload_eqs: Vec<tamarin_term::rewriting::Equal<P>> = Vec::new();
        let (keep_id, keep_payload) = &group[0];
        for (i, payload) in group.iter().skip(1) {
            if i != keep_id {
                node_eqs.push(tamarin_term::rewriting::Equal {
                    lhs: *keep_id,
                    rhs: *i,
                });
            }
            if payload != keep_payload {
                payload_eqs.push(tamarin_term::rewriting::Equal {
                    lhs: keep_payload.clone(),
                    rhs: payload.clone(),
                });
            }
        }
        if !node_eqs.is_empty() || !payload_eqs.is_empty() {
            groups.push((payload_eqs, node_eqs));
        }
    }
    if groups.is_empty() {
        return Ok(SystemOutcome::Linear);
    }
    merge_candidate_groups(red, &groups, &solve_payload_eqs)
}

type MergeGroup<P> = (
    Vec<tamarin_term::rewriting::Equal<P>>,
    Vec<tamarin_term::rewriting::Equal<crate::constraint::constraints::NodeId>>,
);

fn merge_candidate_groups<P, F>(
    red: &mut Reduction,
    mut groups: &[MergeGroup<P>],
    solve_payload_eqs: &F,
) -> Result<SystemOutcome, crate::prove::ProveError>
where
    P: Clone,
    F: Fn(
        &mut Reduction,
        &[tamarin_term::rewriting::Equal<P>],
    ) -> std::result::Result<SystemOutcome, crate::prove::ProveError>,
{
    while let Some(((payload_eqs, node_eqs), rest)) = groups.split_first() {
        match merge_candidate_group(red, payload_eqs, node_eqs, solve_payload_eqs)? {
            SystemOutcome::Linear => groups = rest,
            SystemOutcome::Contradictory => return Ok(SystemOutcome::Contradictory),
            SystemOutcome::Cases(arms) => {
                return red.continue_in_arms(arms, |branch| {
                    merge_candidate_groups(branch, rest, solve_payload_eqs)
                });
            }
        }
    }
    Ok(SystemOutcome::Linear)
}

fn merge_candidate_group<P, F>(
    red: &mut Reduction,
    payload_eqs: &[tamarin_term::rewriting::Equal<P>],
    node_eqs: &[tamarin_term::rewriting::Equal<crate::constraint::constraints::NodeId>],
    solve_payload_eqs: &F,
) -> Result<SystemOutcome, crate::prove::ProveError>
where
    P: Clone,
    F: Fn(
        &mut Reduction,
        &[tamarin_term::rewriting::Equal<P>],
    ) -> std::result::Result<SystemOutcome, crate::prove::ProveError>,
{
    if payload_eqs.is_empty() {
        return merge_candidate_node_eqs(red, node_eqs);
    }
    let res = solve_payload_eqs(red, payload_eqs);
    Ok(match complete_solve(red, res)? {
        SystemOutcome::Linear => merge_candidate_node_eqs(red, node_eqs)?,
        SystemOutcome::Contradictory => SystemOutcome::Contradictory,
        SystemOutcome::Cases(arms) if node_eqs.is_empty() => SystemOutcome::Cases(arms),
        SystemOutcome::Cases(arms) => {
            red.continue_in_arms(arms, |branch| merge_candidate_node_eqs(branch, node_eqs))?
        }
    })
}

fn merge_candidate_node_eqs(
    red: &mut Reduction,
    node_eqs: &[tamarin_term::rewriting::Equal<crate::constraint::constraints::NodeId>],
) -> Result<SystemOutcome, crate::prove::ProveError> {
    if node_eqs.is_empty() {
        return Ok(SystemOutcome::Linear);
    }
    let res = red.solve_node_id_eqs(node_eqs);
    complete_solve(red, res)
}

/// CR-rule *DG4* (HS `enforceNodeUniqueness`, Simplify.hs): identical Fresh
/// rule instances are one node. Only the node ids are equated; the next
/// `substSystem` merges the nodes.
fn enforce_fresh_node_uniqueness_pass(
    red: &mut Reduction,
) -> Result<SystemOutcome, crate::prove::ProveError> {
    use crate::rule::{ProtoRuleName, RuleInfo};
    // Group by the rule instance (no `Ord` on `RuleACInst`, so linearly).
    let mut buckets: Vec<(
        crate::rule::RuleACInst,
        Vec<crate::constraint::constraints::NodeId>,
    )> = Vec::new();
    for (id, rule) in red.sys.nodes.iter() {
        let is_fresh = matches!(&rule.info,
            RuleInfo::Proto(p) if p.name == ProtoRuleName::Fresh);
        if !is_fresh {
            continue;
        }
        if let Some(slot) = buckets.iter_mut().find(|(r, _)| r == rule) {
            slot.1.push(*id);
        } else {
            buckets.push((rule.clone(), vec![*id]));
        }
    }
    for (_rule, mut ids) in buckets {
        if ids.len() < 2 {
            continue;
        }
        // `M.toList sNodes` order keeps the lowest node id.
        ids.sort();
        let keep = ids[0];
        let eqs: Vec<_> = ids
            .into_iter()
            .skip(1)
            .map(|i| tamarin_term::rewriting::Equal { lhs: keep, rhs: i })
            .collect();
        let res = red.solve_node_id_eqs(&eqs);
        match complete_solve(red, res)? {
            SystemOutcome::Linear => {}
            outcome => return Ok(outcome),
        }
    }
    Ok(SystemOutcome::Linear)
}

/// CR-rule *N5_u* (HS `enforceNodeUniqueness`, Simplify.hs): the KU actions
/// of a term are one action, merged with `solveFactEqs SplitNow`.
fn enforce_ku_action_uniqueness_pass(
    red: &mut Reduction,
) -> Result<SystemOutcome, crate::prove::ProveError> {
    use crate::constraint::constraints::NodeId;
    use crate::fact::LNFact;
    use tamarin_term::lterm::LNTerm;

    // Merging needs two KU actions of one term; when none can share one,
    // the grouping below finds no group and the pass changes nothing.
    if !ku_terms_may_repeat(&red.sys) {
        return Ok(SystemOutcome::Linear);
    }
    // HS `allKUActions`: unsolved goals precede node actions, so a goal's
    // node id is kept within a term group.
    let acts: Vec<(LNTerm, LNFact, NodeId)> = red
        .sys
        .all_ku_actions()
        .into_iter()
        .map(|(i, fa, m)| (m.clone(), fa.clone(), i))
        .collect();
    // Haskell's `enforceFreshAndKuNodeUniqueness` merges the KU actions with
    // `solveFactEqs SplitNow` as the `merge` solver.
    merge_candidates(red, acts, |red, eqs| {
        red.solve_fact_eqs(
            crate::constraint::solver::reduction::SplitStrategy::SplitNow,
            eqs,
        )
    })
}

/// Whether two KU actions of `sys` may carry the same term, judged by a
/// key that equal terms share: the bloom and the maximum index of the
/// term's variables (the fact's caches when they are known, else computed)
/// and [`shallow_term_key`].  `false` proves that the grouping of
/// [`enforce_ku_action_uniqueness_pass`] finds no group of two.  A KU action
/// of any other arity than one answers `true`: its caches cover more than
/// the grouped term.
pub(super) fn ku_terms_may_repeat(sys: &crate::constraint::system::System) -> bool {
    let mut keys: Vec<(u64, u64, u64)> = Vec::new();
    for (_, fa, m) in sys.ku_actions() {
        if fa.arity() != 1 {
            return true;
        }
        let (bloom, max) = match fa.max_var_cached() {
            Some(max) if fa.bloom() != u64::MAX => (fa.bloom(), max),
            _ => crate::fact::fact_fingerprints(std::slice::from_ref(m)),
        };
        keys.push((bloom, max, shallow_term_key(m)));
    }
    keys.sort_unstable();
    keys.windows(2).any(|w| w[0] == w[1])
}

/// A hash of a term's head and its arguments' heads, equal for equal terms.
fn shallow_term_key(t: &tamarin_term::lterm::LNTerm) -> u64 {
    use tamarin_term::term::Term;
    use tamarin_utils::fx_hash_one;
    let head = |t: &tamarin_term::lterm::LNTerm| match t {
        Term::Lit(l) => fx_hash_one(l),
        Term::App(f, args) => fx_hash_one(f) ^ (args.len() as u64).rotate_left(32),
    };
    match t {
        Term::Lit(_) => head(t),
        Term::App(_, args) => args.iter().fold(head(t), |h, a| h.rotate_left(7) ^ head(a)),
    }
}

/// CR-rule *S_@* (`solveUniqueActions`). Mirrors HS's
/// `solveUniqueActions` (Simplify.hs) running inside the
/// `Reduction = StateT System (FreshT (DisjT ...))` monad — when
/// `solveGoal (ActionG i fa)` internally calls `disjunctionOfList`
/// (over source-cases / variants / rule actions / Maude unifiers),
/// the resulting `Disj` fans the entire simplify computation out into
/// multiple branches. The caller continues the simplify loop for each
/// branch independently.
///
/// A fan-out carries complete systems after the remaining captured action
/// goals have been processed in each arm.
fn solve_unique_actions_pass_fan_out(
    red: &mut Reduction,
) -> Result<SystemOutcome, crate::prove::ProveError> {
    let candidates = collect_unique_action_candidates(red);
    execute_captured_actions(red, &candidates)
}

/// Execute one Haskell `mapM trySolve actionAtoms` continuation.
///
/// `remaining` is the pre-pass snapshot of the unique action atoms.  Keep
/// walking that borrowed snapshot after a split: re-collecting from a branch
/// would observe substitutions that Haskell does not apply until the next
/// outer simplify iteration.
fn execute_captured_actions(
    red: &mut Reduction<'_>,
    mut remaining: &[(crate::constraint::constraints::NodeId, crate::fact::LNFact)],
) -> Result<SystemOutcome, crate::prove::ProveError> {
    while let Some(((i, fa), suffix)) = remaining.split_first() {
        // `solveUniqueActions` (Simplify.hs) processes every captured atom,
        // even if an earlier solve substituted its live goal key. The goal
        // solver labels a missing node or unifies an existing node's actions;
        // filtering against the updated goal map would skip required work.
        let outcome = crate::constraint::solver::goals::solve_goal(
            red,
            &crate::constraint::constraints::Goal::Action(*i, fa.clone()),
        )?;
        match outcome {
            GoalCases::Contradictory => return Ok(SystemOutcome::Contradictory),
            GoalCases::LinearNamed(_) => {
                // `red.sys` is already mutated in place by the goal solver.
                remaining = suffix;
            }
            GoalCases::Cases(cases) => {
                // HS-faithful fan-out (Simplify.hs):
                //   solveUniqueActions = do
                //     ...
                //     actionAtoms <- gets unsolvedActionAtoms
                //     mconcat <$> mapM trySolve actionAtoms
                //
                // The list `actionAtoms` is captured ONCE pre-mapM.  When
                // a `trySolve` call's inner `solveGoal (ActionG i fa)`
                // produces a DisjT fan-out (via `disjunctionOfList arms`
                // in `solveFactEqs SplitNow`), every subsequent
                // `trySolve` runs INSIDE the fanned branch using the
                // SAME captured (i, fa) — NOT a re-substituted version.
                //
                // Do NOT return immediately on fan-out and let the caller
                // re-collect candidates per-case from the (substituted)
                // goal set: the substituted term may carry a Union that
                // `is_unique` rejects, dropping a goal HS keeps (captured
                // pre-substitution).  HS produces N×M simplify cases where
                // re-collection would yield N×1.
                //
                // Fix: process the REMAINING captured candidates in
                // EACH fanned arm using the ORIGINAL (i, fa) values
                // (not re-collected from the substituted goal set).
                // Continue over the borrowed suffix in each arm.
                // Deliberately no `subst_system`: Haskell applies it only at
                // the start of the next outer simplify iteration.
                let arms = cases
                    .into_iter()
                    .filter(|branch| !branch.sys.eq_store().is_false())
                    .map(|branch| SystemBranch {
                        sys: branch.sys,
                        counter: branch.counter,
                    })
                    .collect();
                return red
                    .continue_in_arms(arms, |branch| execute_captured_actions(branch, suffix));
            }
        }
    }
    Ok(SystemOutcome::Linear)
}

/// The action atoms `solveUniqueActions` (Simplify.hs) solves: unsolved
/// action goals in `M.toList sGoals` order whose `(tag, arity)` occurs once
/// among the rule actions and that have no top-level multiset-union term.
fn collect_unique_action_candidates(
    red: &Reduction,
) -> Vec<(crate::constraint::constraints::NodeId, crate::fact::LNFact)> {
    use crate::constraint::constraints::Goal;
    use crate::fact::LNFact;

    if !red
        .sys
        .goals
        .iter()
        .any(|(g, st)| matches!(g, Goal::Action(_, _)) && !st.solved)
    {
        return Vec::new();
    }

    let is_unique = |fa: &LNFact| -> bool {
        for t in fa.terms().iter() {
            if has_funion_head(t) {
                return false;
            }
        }
        red.ctx.unique_action_shapes.contains(&(fa.tag, fa.arity()))
    };

    let mut candidates: Vec<(crate::constraint::constraints::NodeId, LNFact)> = red
        .sys
        .goals
        .iter()
        .filter_map(|(g, st)| match g {
            Goal::Action(i, fa) if !st.solved && is_unique(fa) => Some((*i, fa.clone())),
            _ => None,
        })
        .collect();
    candidates.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    candidates
}

/// HS `FUnion _ <- viewTerm2 t`: the term's top-level symbol (only) is the
/// multiset union.
fn has_funion_head(t: &tamarin_term::lterm::LNTerm) -> bool {
    use tamarin_term::function_symbols::{AcSym, FunSym};
    use tamarin_term::term::Term;
    matches!(t, Term::App(FunSym::Ac(AcSym::Union), _))
}

/// CR-rule *N5_d* (HS `enforceNodeUniqueness`, Simplify.hs): the KD
/// conclusions of a term come from one node, merged with
/// `solveRuleEqs SplitNow`.
fn enforce_kd_fact_uniqueness_pass(
    red: &mut Reduction,
) -> Result<SystemOutcome, crate::prove::ProveError> {
    use crate::constraint::constraints::NodeId;
    use crate::rule::RuleACInst;
    use tamarin_term::lterm::LNTerm;

    let kd_concs: Vec<(LNTerm, RuleACInst, NodeId)> = red
        .sys
        .all_kd_concs()
        .into_iter()
        .map(|(i, ru, m)| (m.clone(), ru.clone(), i))
        .collect();
    merge_candidates(red, kd_concs, |red, eqs| {
        red.solve_rule_eqs(
            crate::constraint::solver::reduction::SplitStrategy::SplitNow,
            eqs,
        )
    })
}

fn plain_route(
    start: crate::constraint::constraints::NodeId,
    single_linear_conc: &std::collections::BTreeSet<crate::constraint::constraints::NodeId>,
    edge_map: &std::collections::BTreeMap<
        crate::constraint::constraints::NodeConc,
        crate::constraint::constraints::NodeId,
    >,
) -> Vec<crate::constraint::constraints::NodeId> {
    let mut route = Vec::new();
    let mut visited = std::collections::BTreeSet::new();
    let mut current = start;
    loop {
        // Valid constraint systems are acyclic, but stopping at a repeated
        // node makes malformed input finite without truncating valid routes.
        if !visited.insert(current) {
            break;
        }
        route.push(current);
        if !single_linear_conc.contains(&current) {
            break;
        }
        let Some(next) = edge_map.get(&(current, crate::rule::ConcIdx(0))) else {
            break;
        };
        current = *next;
    }
    route
}

type FreshSubtermGraph = std::collections::BTreeMap<tamarin_term::lterm::LNTerm, Vec<usize>>;

/// Build HS `freshOrdering`'s shared graph once.  Each right-hand term maps
/// to the positive subterm edges whose left side contains it without crossing
/// a reducible head.  Fresh roots are keys too (HS adds `(fresh, fresh)` fake
/// edges); those self-edges need not be stored because each traversal seeds
/// its root explicitly.
fn fresh_subterm_graph(
    raw_subterms: &[(tamarin_term::lterm::LNTerm, tamarin_term::lterm::LNTerm)],
    fresh_roots: impl IntoIterator<Item = tamarin_term::lterm::LNTerm>,
    reducible: &tamarin_utils::FastSet<tamarin_term::function_symbols::FunSym>,
) -> FreshSubtermGraph {
    let mut keys: std::collections::BTreeSet<_> =
        raw_subterms.iter().map(|(_, big)| big.clone()).collect();
    keys.extend(fresh_roots);
    keys.into_iter()
        .map(|key| {
            let successors = raw_subterms
                .iter()
                .enumerate()
                .filter_map(|(index, (small, _))| {
                    crate::tools::subterm_store::elem_not_below_reducible(reducible, &key, small)
                        .then_some(index)
                })
                .collect();
            (key, successors)
        })
        .collect()
}

/// HS `freshOrdering`'s `floodFill`: all right-hand terms transitively
/// reachable from the fake `(fresh, fresh)` edge through the shared graph.
fn terms_containing_fresh(
    fresh: &tamarin_term::lterm::LNTerm,
    raw_subterms: &[(tamarin_term::lterm::LNTerm, tamarin_term::lterm::LNTerm)],
    graph: &FreshSubtermGraph,
) -> Vec<tamarin_term::lterm::LNTerm> {
    let mut containing = std::collections::BTreeSet::from([fresh.clone()]);
    let mut visited = std::collections::BTreeSet::new();
    let mut pending: Vec<_> = graph.get(fresh).into_iter().flatten().copied().collect();
    while let Some(index) = pending.pop() {
        if !visited.insert(index) {
            continue;
        }
        let edge = &raw_subterms[index];
        containing.insert(edge.1.clone());
        if let Some(successors) = graph.get(&edge.1) {
            pending.extend(successors.iter().copied());
        }
    }
    containing.into_iter().collect()
}

/// For each supplied fresh variable, the positions of the nodes whose
/// premises or actions contain it not below a reducible symbol, ascending and
/// without repeats. Position `idx` is listed under `v` exactly when the walk
/// of [`for_each_fresh_var_not_below_reducible`] over node `idx`'s premise and
/// action terms visits `v`.
///
/// [`for_each_fresh_var_not_below_reducible`]: crate::tools::subterm_store::for_each_fresh_var_not_below_reducible
fn fresh_var_occurrences(
    nodes: &[(
        crate::constraint::constraints::NodeId,
        crate::rule::RuleACInst,
    )],
    suppliers: &[(
        crate::constraint::constraints::NodeId,
        tamarin_term::lterm::LVar,
    )],
    reducible: &tamarin_utils::FastSet<tamarin_term::function_symbols::FunSym>,
) -> tamarin_utils::FastMap<tamarin_term::lterm::LVar, Vec<usize>> {
    let reducible = crate::tools::subterm_store::ReducibleSyms::new(reducible);
    let mut occurrences: tamarin_utils::FastMap<_, Vec<usize>> = suppliers
        .iter()
        .map(|(_, fresh_var)| (*fresh_var, Vec::new()))
        .collect();
    for (idx, (_, rule)) in nodes.iter().enumerate() {
        for fact in rule.premises.iter().chain(rule.actions.iter()) {
            for term in fact.terms().iter() {
                crate::tools::subterm_store::for_each_fresh_var_not_below_reducible(
                    &reducible,
                    term,
                    &mut |fresh_var| {
                        if let Some(positions) = occurrences.get_mut(&fresh_var)
                            && positions.last() != Some(&idx)
                        {
                            positions.push(idx);
                        }
                    },
                );
            }
        }
    }
    occurrences
}

/// A node id as a hash key: equality is the id's, the hash reads only its
/// index (which equal ids share), so a lookup does not hash the name.
#[derive(Clone, Copy, PartialEq, Eq)]
struct NodeKey(crate::constraint::constraints::NodeId);

impl std::hash::Hash for NodeKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.idx.hash(state);
    }
}

/// HS's `M.lookup v sNodes` for the fresh-ordering pass: each node id's
/// first rule, like [`crate::constraint::system::NodeRuleMap`], with its
/// [`crate::rule::unifiability_key`].
type NodeIdRules<'a> = tamarin_utils::FastMap<NodeKey, KeyedRule<'a>>;

/// A rule with its [`crate::rule::unifiability_key`].
type KeyedRule<'a> = (&'a crate::rule::RuleACInst, u64);

/// HS's `M.lookup v sNodes` for the fresh-ordering pass, by node position
/// and by node id: the first rule of each id, with its
/// [`crate::rule::unifiability_key`], built on first use. With strictly
/// ascending ids (no id repeats) a position's rule is its own and an id is
/// found by binary search; otherwise both go through a map from id to its
/// first rule.
struct NodeRules<'a> {
    nodes: &'a [(
        crate::constraint::constraints::NodeId,
        crate::rule::RuleACInst,
    )],
    ascending: bool,
    by_id: std::cell::OnceCell<NodeIdRules<'a>>,
    by_position: std::cell::OnceCell<Vec<KeyedRule<'a>>>,
}

impl<'a> NodeRules<'a> {
    fn new(
        nodes: &'a [(
            crate::constraint::constraints::NodeId,
            crate::rule::RuleACInst,
        )],
    ) -> Self {
        NodeRules {
            nodes,
            ascending: nodes.windows(2).all(|w| w[0].0 < w[1].0),
            by_id: std::cell::OnceCell::new(),
            by_position: std::cell::OnceCell::new(),
        }
    }

    /// Each id's first rule.
    fn by_id(&self) -> &NodeIdRules<'a> {
        self.by_id.get_or_init(|| {
            let mut rules = NodeIdRules::default();
            rules.reserve(self.nodes.len());
            for (id, rule) in self.nodes {
                rules
                    .entry(NodeKey(*id))
                    .or_insert_with(|| (rule, crate::rule::unifiability_key(rule)));
            }
            rules
        })
    }

    /// The first rule of the id of the node at position `at`.
    fn at(&self, at: usize) -> KeyedRule<'a> {
        self.by_position.get_or_init(|| {
            if self.ascending {
                self.nodes
                    .iter()
                    .map(|(_, rule)| (rule, crate::rule::unifiability_key(rule)))
                    .collect()
            } else {
                let rules = self.by_id();
                self.nodes
                    .iter()
                    .map(|(id, _)| rules[&NodeKey(*id)])
                    .collect()
            }
        })[at]
    }

    /// The first rule of `id`, if a node has it.
    fn of(&self, id: &crate::constraint::constraints::NodeId) -> Option<KeyedRule<'a>> {
        if self.ascending {
            self.nodes
                .binary_search_by(|(other, _)| other.cmp(id))
                .ok()
                .map(|at| self.at(at))
        } else {
            self.by_id().get(&NodeKey(*id)).copied()
        }
    }
}

/// CR-rule *S_fresh-order*, HS `freshOrdering` (Simplify.hs): the node with
/// premise `Fr(~x)` precedes every non-unifiable node whose premises or
/// actions contain `~x` (directly or through positive subterms) outside a
/// reducible symbol, and so does the end of its linear route.
pub(crate) fn enforce_fresh_ordering_pass(
    red: &mut Reduction,
) -> Result<SystemOutcome, crate::prove::ProveError> {
    use crate::constraint::constraints::{LessAtom, Reason};
    use crate::fact::FactTag;
    use tamarin_term::lterm::LVar;
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;

    // `getFreshVars`: `(i, ~x)` for every premise `Fr(~x)` of node `i`.
    let mut suppliers: Vec<(crate::constraint::constraints::NodeId, LVar)> = Vec::new();
    // The node position of each supplier.
    let mut supplier_at: Vec<usize> = Vec::new();
    for (at, (id, rule)) in red.sys.nodes.iter().enumerate() {
        for prem in &rule.premises {
            if !matches!(prem.tag, FactTag::Fresh) {
                continue;
            }
            if let Some(Term::Lit(Lit::Var(v))) = prem.terms().first()
                && v.sort == tamarin_term::lterm::LSort::Fresh
            {
                suppliers.push((*id, *v));
                supplier_at.push(at);
            }
        }
    }
    if suppliers.is_empty() {
        return Ok(SystemOutcome::Linear);
    }

    // `newLesses`. The node snapshot is an `Arc` handle, so `insert_less`
    // below cannot disturb it.
    let nodes_snapshot = red.sys.nodes.clone();
    // Built on the first unifiability query: most runs find no candidate.
    let node_rules = NodeRules::new(&nodes_snapshot);
    let rule_at = |at: usize| node_rules.at(at);
    let rule_of = |id: &crate::constraint::constraints::NodeId| node_rules.of(id);
    let algebra = red.ctx.algebra.clone();
    // HS runs the unifier purely, so a dead or cancelled backend aborts the
    // pass rather than reading as "unifiable". Rules whose unifiability keys
    // differ are not unifiable, as `unifiable_rule_ac_insts` would answer
    // without asking the algebra.
    let non_unifiable = |i: Option<KeyedRule<'_>>, j: Option<KeyedRule<'_>>| match (i, j) {
        (Some((_, i_key)), Some((_, j_key))) if i_key != j_key => Ok(true),
        _ => non_unifiable_rules(&algebra, i.map(|(r, _)| r), j.map(|(r, _)| r))
            .map_err(|error| crate::prove::ProveError::maude("fresh-ordering unification", error)),
    };

    // `(i, j)` with the index of `i` among the suppliers and the node
    // position of `j`.
    let mut new_lesses: Vec<(
        crate::constraint::constraints::NodeId,
        crate::constraint::constraints::NodeId,
        usize,
        usize,
    )> = Vec::new();

    // Containment is `elemNotBelowReducible`, through the `floodFill` of the
    // positive subterm graph.
    let reducible = &algebra.maude_sig().reducible_fun_syms_fast;
    let raw_subterms: Vec<_> = red
        .sys
        .subterm_store
        .subterms
        .iter()
        .map(|constraint| (constraint.small.clone(), constraint.big.clone()))
        .collect();
    let graph = if raw_subterms.is_empty() {
        FreshSubtermGraph::new()
    } else {
        fresh_subterm_graph(
            &raw_subterms,
            suppliers
                .iter()
                .map(|(_, fresh_var)| Term::Lit(Lit::Var(*fresh_var))),
            reducible,
        )
    };
    let mut containing_by_fresh = std::collections::BTreeMap::new();
    if !raw_subterms.is_empty() {
        for (_, fresh_var) in &suppliers {
            containing_by_fresh.entry(*fresh_var).or_insert_with(|| {
                let fresh_term = Term::Lit(Lit::Var(*fresh_var));
                terms_containing_fresh(&fresh_term, &raw_subterms, &graph)
            });
        }
    }
    // The nodes whose premises or actions contain each supplied fresh
    // variable directly (not below a reducible symbol), in ascending node
    // position. Only a supplier whose flood-fill reaches additional terms
    // needs the general term checks against every node.
    let direct_occurrences = fresh_var_occurrences(&nodes_snapshot, &suppliers, reducible);
    let node_terms: std::cell::OnceCell<Vec<Vec<&tamarin_term::lterm::LNTerm>>> =
        std::cell::OnceCell::new();

    // Lazily built dedup index for the less-atom inserts below.
    let mut less_idx: Option<crate::constraint::system::LessIndex> = None;

    // Candidate node positions of the current supplier, ascending.
    let mut candidates: Vec<usize> = Vec::new();
    for (supplier, (sup_id, fresh_var)) in suppliers.iter().enumerate() {
        let direct = &direct_occurrences[fresh_var];
        candidates.clear();
        match containing_by_fresh
            .get(fresh_var)
            .filter(|containing| containing.len() > 1)
        {
            // Every node is a candidate when it contains the fresh variable
            // directly or one of the terms the flood-fill reached.
            Some(containing) => {
                let node_terms = node_terms.get_or_init(|| {
                    nodes_snapshot
                        .iter()
                        .map(|(_, rule)| {
                            rule.premises
                                .iter()
                                .chain(rule.actions.iter())
                                .flat_map(|fact| fact.terms().iter())
                                .collect()
                        })
                        .collect()
                });
                candidates.extend((0..nodes_snapshot.len()).filter(|idx| {
                    direct.binary_search(idx).is_ok()
                        || containing.iter().any(|term| {
                            node_terms[*idx].iter().any(|outer| {
                                crate::tools::subterm_store::elem_not_below_reducible(
                                    reducible, term, outer,
                                )
                            })
                        })
                }));
            }
            // Otherwise exactly the nodes containing it directly.
            None => candidates.extend_from_slice(direct),
        }
        // Looked up on the first candidate that is another node.
        let mut sup_rule = None;
        for idx in &candidates {
            let other_id = &nodes_snapshot[*idx].0;
            if other_id == sup_id {
                continue;
            }
            let sup_rule = *sup_rule.get_or_insert_with(|| rule_at(supplier_at[supplier]));
            if !non_unifiable(Some(sup_rule), Some(rule_at(*idx)))? {
                continue;
            }
            if less_idx.is_none() {
                less_idx = Some(red.sys.build_less_index());
            }
            if red.sys.add_less_indexed(
                LessAtom::new(*sup_id, *other_id, Reason::Fresh),
                less_idx.as_mut().unwrap(),
            ) {
                red.changed = ChangeIndicator::Changed;
            }
            new_lesses.push((*sup_id, *other_id, supplier, *idx));
        }
    }
    if new_lesses.is_empty() {
        return Ok(SystemOutcome::Linear);
    }

    // `enhancedLesses`: `last (route i) < j` when the whole route tail is
    // non-unifiable with `j` (csf23-subterms FreshOrderingTest::Order2).
    // Every `i` in `new_lesses` is a supplier (a `frI`).
    // `getRoute` follows nodes with a single linear conclusion.
    let single_linear_conc: std::collections::BTreeSet<crate::constraint::constraints::NodeId> =
        nodes_snapshot
            .iter()
            .filter(|(_, r)| r.conclusions.len() == 1 && r.conclusions[0].is_linear())
            .map(|(id, _)| *id)
            .collect();
    let edge_map: std::collections::BTreeMap<
        crate::constraint::constraints::NodeConc,
        crate::constraint::constraints::NodeId,
    > = red.sys.edges.iter().map(|e| (e.src, e.tgt.0)).collect();
    // A route, and the rules of its tail nodes, depend on the supplier only.
    type Route<'r> = (
        Vec<crate::constraint::constraints::NodeId>,
        Vec<Option<KeyedRule<'r>>>,
    );
    let mut routes: Vec<Option<Route<'_>>> = vec![None; suppliers.len()];
    for (i, j, supplier, j_at) in &new_lesses {
        let (rs, tail_rules) = routes[*supplier].get_or_insert_with(|| {
            let rs = plain_route(*i, &single_linear_conc, &edge_map);
            let tail_rules = rs.iter().skip(1).map(rule_of).collect();
            (rs, tail_rules)
        });
        if rs.len() <= 1 {
            continue;
        }
        // Side condition: `all (nonUnifiableNodes j) (tail rs)`.
        let rule_j = Some(rule_at(*j_at));
        let mut all_non_unifiable = true;
        for rule_t in tail_rules.iter() {
            if !non_unifiable(rule_j, *rule_t)? {
                all_non_unifiable = false;
                break;
            }
        }
        if !all_non_unifiable {
            continue;
        }
        let last = match rs.last() {
            Some(l) => *l,
            None => continue,
        };
        if less_idx.is_none() {
            less_idx = Some(red.sys.build_less_index());
        }
        if red.sys.add_less_indexed(
            LessAtom::new(last, *j, Reason::Fresh),
            less_idx.as_mut().unwrap(),
        ) {
            red.changed = ChangeIndicator::Changed;
        }
    }
    Ok(SystemOutcome::Linear)
}

/// CR-rules *DG2_1* and *DG3*, HS `enforceEdgeUniqueness` (Simplify.hs): a
/// premise has one incoming edge, and a linear conclusion one outgoing edge.
fn enforce_edge_uniqueness_pass(
    red: &mut Reduction,
) -> Result<SystemOutcome, crate::prove::ProveError> {
    let node_eqs = {
        // HS `proveLinearConc`: the conclusion exists and is a linear fact.
        let rules = std::cell::OnceCell::new();
        let linear = |(v, i): &crate::constraint::constraints::NodeConc| {
            rules
                .get_or_init(|| red.sys.node_rule_map())
                .get(v)
                .and_then(|ru| ru.conclusions.get(i.0))
                .is_some_and(|fa| fa.is_linear())
        };
        edge_uniqueness_eqs(&red.sys.edges_in_set_order(), linear)
    };
    let Some(mut node_eqs) = node_eqs else {
        red.mark_contradictory();
        return Ok(SystemOutcome::Contradictory);
    };
    node_eqs.retain(|e| e.lhs != e.rhs);
    if node_eqs.is_empty() {
        return Ok(SystemOutcome::Linear);
    }
    let res = red.solve_node_id_eqs(&node_eqs);
    red.changed = ChangeIndicator::Changed;
    complete_solve(red, res)
}

/// The node equations of [`enforce_edge_uniqueness_pass`] over `edges` in set
/// order, or `None` on an index clash: `mergeNodes eSrc eTgt edges`, then
/// `mergeNodes eTgt eSrc` on the edges out of conclusions `linear` accepts.
/// Each group of edges into one premise (out of one conclusion) equates the
/// first edge's source (target) node with every other's; groups are taken in
/// premise (conclusion) order and their edges in set order. `linear` is asked
/// only of conclusions with two or more outgoing edges.
fn edge_uniqueness_eqs(
    edges: &[&crate::constraint::constraints::Edge],
    linear: impl Fn(&crate::constraint::constraints::NodeConc) -> bool,
) -> Option<Vec<tamarin_term::rewriting::Equal<crate::constraint::constraints::NodeId>>> {
    use tamarin_term::rewriting::Equal;
    let mut node_eqs = Vec::new();
    // In set order the edges out of one conclusion are adjacent, in premise
    // order; a stable sort by premise makes the edges into one premise
    // adjacent, in conclusion order.
    let mut by_tgt = edges.to_vec();
    by_tgt.sort_by_key(|a| a.tgt);
    let mut clash = false;
    for group in by_tgt.chunk_by(|a, b| a.tgt == b.tgt) {
        let [keep, others @ ..] = group else {
            continue;
        };
        for other in others {
            if keep.src.1 != other.src.1 {
                clash = true;
                continue;
            }
            node_eqs.push(Equal {
                lhs: keep.src.0,
                rhs: other.src.0,
            });
        }
    }
    if clash {
        return None;
    }
    for group in edges.chunk_by(|a, b| a.src == b.src) {
        let [keep, others @ ..] = group else {
            continue;
        };
        if others.is_empty() || !linear(&keep.src) {
            continue;
        }
        for other in others {
            if keep.tgt.1 != other.tgt.1 {
                clash = true;
                continue;
            }
            node_eqs.push(Equal {
                lhs: keep.tgt.0,
                rhs: other.tgt.0,
            });
        }
    }
    (!clash).then_some(node_eqs)
}

/// Lift a `NodeId` (an `LVar` of sort Node) to an `LNTerm` variable —
/// HS `varTerm (Free i)` for a node-id.
fn node_id_to_lnterm(n: &crate::constraint::constraints::NodeId) -> tamarin_term::lterm::LNTerm {
    tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(*n))
}

/// HS `simpInjectiveFactEqMon` (Simplify.hs): for two nodes using the same
/// injective fact instance, emit the cases (1)-(5) equalities, inequalities
/// and orderings implied by each position's monotonic behaviour. Cases (6)
/// and (6.1) are commented out upstream.
fn simp_injective_fact_eq_mon_pass(
    red: &mut Reduction,
) -> Result<SystemOutcome, crate::prove::ProveError> {
    use crate::tools::injective_fact_instances::MonotonicBehaviour;

    if red.ctx.injective_fact_insts.is_empty() {
        return Ok(SystemOutcome::Linear);
    }
    // HS `getPairs`: per injective tag (in set order), `behaviourTerms` maps
    // each node, in `M.toList` order, to its `trimmedPairTerms` premises
    // (`mapMaybe`: a premise whose terms do not fit the shape is dropped).
    // A node without such premises pairs with nothing, so it is left out.
    // So is a premise whose leaves are all `Unstable` or `Unspecified`:
    // `simpSingle` yields nothing for those, and both sides of a pair share
    // the tag's behaviours, so none of its pairs can contribute.
    type BehaviourTerms = Vec<(
        tamarin_term::lterm::LNTerm,
        Vec<(MonotonicBehaviour, tamarin_term::lterm::LNTerm)>,
    )>;
    let per_tag: Vec<Vec<(crate::constraint::constraints::NodeId, BehaviourTerms)>> = red
        .ctx
        .injective_fact_insts
        .iter()
        .map(|(tag, behaviours)| {
            red.sys
                .nodes_in_map_order()
                .into_iter()
                .filter_map(|(id, rule)| {
                    let terms: BehaviourTerms = rule
                        .premises
                        .iter()
                        .filter(|prem| prem.tag == *tag)
                        .filter_map(|prem| {
                            crate::tools::injective_fact_instances::trimmed_pair_terms(
                                prem, behaviours,
                            )
                        })
                        .filter(|(_, pairs)| {
                            pairs.iter().any(|(bh, _)| {
                                !matches!(
                                    bh,
                                    MonotonicBehaviour::Unstable | MonotonicBehaviour::Unspecified
                                )
                            })
                        })
                        .collect();
                    (!terms.is_empty()).then_some((*id, terms))
                })
                .collect()
        })
        .collect();
    // Pairs need two distinct nodes of the same tag.
    if per_tag.iter().all(|nodes| nodes.len() < 2) {
        return Ok(SystemOutcome::Linear);
    }

    // HS `inequalities`: the stored `¬(s = t)` formulas, probed in both
    // orientations.
    let inequalities: std::collections::BTreeSet<(
        tamarin_term::lterm::LNTerm,
        tamarin_term::lterm::LNTerm,
    )> = {
        let mut set = std::collections::BTreeSet::new();
        let all_fms = red
            .sys
            .formulas
            .iter()
            .chain(red.sys.solved_formulas.iter());
        for fm in all_fms {
            if let crate::guarded::Guarded::GGuarded {
                qua,
                vars,
                guards,
                body,
            } = fm.as_ref()
            {
                if !matches!(qua, crate::formula::Quantifier::All) {
                    continue;
                }
                if !vars.is_empty() {
                    continue;
                }
                if guards.len() != 1 {
                    continue;
                }
                if **body != crate::guarded::gfalse() {
                    continue;
                }
                if let crate::atom::ProtoAtom::EqE(s_g, t_g) = &guards[0] {
                    set.insert((
                        crate::guarded::bterm_to_lterm(s_g),
                        crate::guarded::bterm_to_lterm(t_g),
                    ));
                }
            }
        }
        set
    };
    // HS `oldFormulas = sFormulas ∪ sSolvedFormulas`, for change detection.
    let formula_set = |red: &Reduction| -> Vec<std::sync::Arc<crate::guarded::Guarded>> {
        let mut v: Vec<std::sync::Arc<crate::guarded::Guarded>> = red
            .sys
            .formulas
            .iter()
            .chain(red.sys.solved_formulas.iter())
            .cloned()
            .collect();
        v.sort();
        v.dedup();
        v
    };
    let old_formulas = formula_set(red);
    // Cases (1), (2) and (4) become formulas, (3) and (5) less atoms.
    let mut new_formulas: Vec<crate::guarded::Guarded> = Vec::new();
    let mut new_lesses: Vec<(
        crate::constraint::constraints::NodeId,
        crate::constraint::constraints::NodeId,
    )> = Vec::new();
    let reducible = red.ctx.algebra.maude_sig().reducible_fun_syms_fast.clone();
    // HS `triviallySmaller` / `triviallyNotSmaller`.
    let valuation =
        crate::tools::subterm_store::StoreValuation::new(&reducible, &red.sys.subterm_store);
    let trivially_smaller = |s: &tamarin_term::lterm::LNTerm, t: &tamarin_term::lterm::LNTerm| {
        valuation.is_true_false(s, t) == Some(true)
    };
    let trivially_not_smaller = |s: &tamarin_term::lterm::LNTerm,
                                 t: &tamarin_term::lterm::LNTerm| {
        valuation.is_true_false(s, t) == Some(false)
    };
    // HS `paired`: premises with the same first term on different nodes,
    // `((b, s), (_, t)) <- zip ss tt`.
    let ab_adj = red.sys.build_always_before_adj();
    let paired = per_tag.iter().flat_map(|nodes| {
        nodes.iter().flat_map(move |(i, l1)| {
            nodes
                .iter()
                .filter(move |(j, _)| j != i)
                .flat_map(move |(j, l2)| {
                    l1.iter().flat_map(move |(first_i, ss)| {
                        l2.iter()
                            .filter(move |(first_j, _)| first_j == first_i)
                            .flat_map(move |(_, tt)| {
                                ss.iter()
                                    .zip(tt)
                                    .map(move |((bh, s), (_, t))| (bh, (i, s), (j, t)))
                            })
                    })
                })
        })
    });
    for (bh, (i, s), (j, t)) in paired {
        // `simpSingle` turns decreasing positions into increasing
        // ones with the node ids swapped.
        let (eff_bh, ii, jj) = match bh {
            MonotonicBehaviour::Decreasing => (MonotonicBehaviour::Increasing, j, i),
            MonotonicBehaviour::StrictlyDecreasing => {
                (MonotonicBehaviour::StrictlyIncreasing, j, i)
            }
            other => (*other, i, j),
        };
        match eff_bh {
            // (1)
            MonotonicBehaviour::Constant if s != t => {
                new_formulas.push(crate::guarded::Guarded::Atom(crate::atom::ProtoAtom::EqE(
                    crate::formula::lift_free(s),
                    crate::formula::lift_free(t),
                )));
            }
            // Each case has its own guard, so several can fire
            // together; e.g. (2) and (5) with a stale `s ≠ t` give
            // the cycle counter.spthy::counters_linear_order needs.
            MonotonicBehaviour::StrictlyIncreasing => {
                let ab_ij = red.sys.always_before_with(&ab_adj, ii, jj);
                let ab_ji = red.sys.always_before_with(&ab_adj, jj, ii);
                // (2)
                if s == t && ii != jj {
                    new_formulas.push(crate::guarded::Guarded::Atom(crate::atom::ProtoAtom::EqE(
                        crate::formula::lift_free(&node_id_to_lnterm(ii)),
                        crate::formula::lift_free(&node_id_to_lnterm(jj)),
                    )));
                }
                // (4)
                let comparable = ab_ij || ab_ji;
                let already_ineq = inequalities.contains(&(s.clone(), t.clone()))
                    || inequalities.contains(&(t.clone(), s.clone()));
                if comparable && !already_ineq {
                    let neg = crate::guarded::gall(
                        Vec::new(),
                        vec![crate::atom::ProtoAtom::EqE(
                            crate::formula::lift_free(s),
                            crate::formula::lift_free(t),
                        )],
                        crate::guarded::gfalse(),
                    );
                    new_formulas.push(neg);
                }
                // (3)
                if trivially_smaller(s, t) && !ab_ij {
                    new_lesses.push((*ii, *jj));
                }
                // (5)
                if trivially_not_smaller(s, t)
                    && !ab_ji
                    && (inequalities.contains(&(s.clone(), t.clone()))
                        || inequalities.contains(&(t.clone(), s.clone())))
                {
                    new_lesses.push((*jj, *ii));
                }
            }
            // Only the less atoms (3) and (5) of the strict case.
            MonotonicBehaviour::Increasing => {
                if trivially_smaller(s, t) && !red.sys.always_before_with(&ab_adj, ii, jj) {
                    new_lesses.push((*ii, *jj));
                }
                if trivially_not_smaller(s, t)
                    && !red.sys.always_before_with(&ab_adj, jj, ii)
                    && (inequalities.contains(&(s.clone(), t.clone()))
                        || inequalities.contains(&(t.clone(), s.clone())))
                {
                    new_lesses.push((*jj, *ii));
                }
            }
            _ => {}
        }
    }
    // `mapM_ insertFormula newFormulas`, then `mapM_ insertLess newLesses`.
    let any_new_lesses = !new_lesses.is_empty();
    let insert_lesses = |red: &mut Reduction| {
        for &(sm, lg) in &new_lesses {
            red.insert_less(crate::constraint::constraints::LessAtom::new(
                sm,
                lg,
                crate::constraint::constraints::Reason::InjectiveFacts,
            ));
        }
    };
    match red.insert_formulas(new_formulas)? {
        SystemOutcome::Linear => insert_lesses(red),
        SystemOutcome::Contradictory => return Ok(SystemOutcome::Contradictory),
        SystemOutcome::Cases(arms) => {
            return red.continue_in_arms(arms, |branch| {
                insert_lesses(branch);
                Ok(SystemOutcome::Linear)
            });
        }
    }
    let updated_formulas = formula_set(red);
    if updated_formulas != old_formulas || any_new_lesses {
        red.changed = ChangeIndicator::Changed;
    }
    Ok(SystemOutcome::Linear)
}

/// HS `reduceFormulas` (Simplify.hs): reinsert every reducible formula, and
/// every disjunction without its split goal, in `Stored.toList` order.
fn reduce_formulas_pass(red: &mut Reduction) -> Result<SystemOutcome, crate::prove::ProveError> {
    use crate::guarded::reducible_formula;
    let to_decompose: Vec<crate::guarded::Guarded> =
        crate::constraint::system::formulas_in_set_order(&red.sys.formulas)
            .into_iter()
            .filter(|f| match f {
                crate::guarded::Guarded::Disj(items) => !red.sys.goals.iter().any(|(goal, _)| {
                    matches!(goal, crate::constraint::constraints::Goal::Disj(disj) if disj.0.as_slice() == items.as_ref())
                }),
                _ => reducible_formula(f),
            })
            .cloned()
            .collect();
    if to_decompose.is_empty() {
        return Ok(SystemOutcome::Linear);
    }
    red.sys.invalidate_max_var_idx_cache();
    red.sys.formulas_mut().retain(|f| !to_decompose.contains(f));
    red.changed = ChangeIndicator::Changed;
    red.insert_formulas(to_decompose)
}

/// HS `simpSubterms` (Simplify.hs) running `simpSubtermStore`
/// (SubtermStore.hs): `simpSplitNegSt` on the negative subterms not in
/// `oldNegSubterms`, `simpSplitPosSt` with the arity-one deduction,
/// `negativeSubtermVars`, `hasSubtermCycle` and `simpNatCycles`, followed by
/// the subterm-goal and formula updates.
fn propagate_subterm_obvious(
    red: &mut Reduction,
) -> Result<SystemOutcome, crate::prove::ProveError> {
    use crate::tools::subterm_store::{split_subterm, subterm_step, SubtermSplit};
    use tamarin_term::lterm::{sort_of_lnterm, LSort};
    // Snapshot only the semantic constraints. Keeping the store's Arc here
    // would force copy-on-write of its bookkeeping on every simplification pass.
    let pairs = |constraints: &[crate::tools::subterm_store::SubtermConstraint]| {
        let mut pairs: Vec<_> = constraints
            .iter()
            .map(|constraint| {
                let (small, big) = constraint.hs_pair();
                (small.clone(), big.clone())
            })
            .collect();
        pairs.sort_unstable();
        pairs.dedup();
        pairs
    };
    let previous_contradictory = red.sys.subterm_store.contradictory;
    let previous_neg = red.sys.subterm_store.neg_subterms.clone();
    let previous_pos = pairs(&red.sys.subterm_store.subterms);
    let previous_solved = pairs(&red.sys.subterm_store.solved_subterms);
    let mut changed_goals = false;
    let reducible = red.ctx.algebra.maude_sig().reducible_fun_syms_fast.clone();

    let mut new_formulas: Vec<crate::guarded::Guarded> = Vec::new();
    // Build an Eq atom from two LNTerms.
    let mk_eq_atom = |s: &tamarin_term::lterm::LNTerm,
                      t: &tamarin_term::lterm::LNTerm|
     -> crate::atom::Atom<crate::formula::BLNTerm> {
        crate::atom::ProtoAtom::EqE(crate::formula::lift_free(s), crate::formula::lift_free(t))
    };
    let emit_neg_eq = |s: tamarin_term::lterm::LNTerm,
                       t: tamarin_term::lterm::LNTerm,
                       new_formulas: &mut Vec<crate::guarded::Guarded>| {
        // ¬(s = t) as `gall [] [s=t] gfalse`.
        let atom = mk_eq_atom(&s, &t);
        let f = crate::guarded::gall(Vec::new(), vec![atom], crate::guarded::gfalse());
        if !new_formulas.contains(&f) {
            new_formulas.push(f);
        }
    };
    // `acFormulas` from simpSplitNegSt (HS SubtermStore.hs):
    //   closeGuarded All [newVar] [EqE smallPlus big] gfalse
    // (∀ newVar. smallPlus = big ⇒ ⊥).
    let emit_ac_neg = |small_plus: &tamarin_term::lterm::LNTerm,
                       big: &tamarin_term::lterm::LNTerm,
                       new_var: &tamarin_term::lterm::LVar,
                       new_formulas: &mut Vec<crate::guarded::Guarded>| {
        let f = crate::guarded::close_guarded(
            crate::formula::Quantifier::All,
            vec![*new_var],
            vec![crate::atom::ProtoAtom::EqE(small_plus.clone(), big.clone())],
            crate::guarded::gfalse(),
        );
        if !new_formulas.contains(&f) {
            new_formulas.push(f);
        }
    };
    // `freshLVar "newVar"` for the `ACNewVarD` splits.
    let mut mk_fresh = {
        let avoid_max = crate::constraint::solver::reduction::bounds_max(&red.sys);
        red.fresh.advance_to(after_index(avoid_max));
        |sort: tamarin_term::lterm::LSort| -> tamarin_term::lterm::LVar {
            tamarin_term::lterm::LVar::new("newVar", sort, red.fresh.fresh_idents(1))
        }
    };
    let mut contradictory = false;
    // Phase 1: `simpSplitNegSt` on `negSubterms \ oldNegSubterms`.
    {
        type Pair = (tamarin_term::lterm::LNTerm, tamarin_term::lterm::LNTerm);
        let original_negs = red.sys.subterm_store.neg_subterms.clone();
        let changed_negs: Vec<Pair> = original_negs
            .iter()
            .filter(|p| {
                red.sys
                    .subterm_store
                    .old_neg_subterms
                    .binary_search(p)
                    .is_err()
            })
            .cloned()
            .collect();
        let mut splits_all: Vec<SubtermSplit> = Vec::new();
        let mut already_false: Vec<Pair> = Vec::new();
        for (s, t) in &changed_negs {
            let splits = split_subterm(&reducible, true, s, t, &mut mk_fresh);
            if splits.is_empty() {
                already_false.push((s.clone(), t.clone()));
            }
            splits_all.extend(splits);
        }
        if splits_all.iter().any(|x| matches!(x, SubtermSplit::TrueD)) {
            contradictory = true;
        }
        // eqFormulas — ¬(x = y) for each EqualD.
        for x in &splits_all {
            if let SubtermSplit::EqualD(l, r) = x {
                emit_neg_eq(l.clone(), r.clone(), &mut new_formulas);
            }
        }
        // acFormulas — `∀ newVar. smallPlus = big ⇒ ⊥` for each
        // ACNewVarD.
        for x in &splits_all {
            if let SubtermSplit::AcNewVarD(small_plus, big, new_var) = x {
                emit_ac_neg(small_plus, big, new_var, &mut new_formulas);
            }
        }
        // Upstream #958: flip a negative natural order only when its
        // smaller operand is already natural, not an unconstrained message.
        for x in &splits_all {
            if let SubtermSplit::NatSubtermD(ns, nt) = x
                && sort_of_lnterm(ns) == LSort::Nat
            {
                use tamarin_term::function_symbols::{nat_one_sym, AcSym};
                use tamarin_term::term::{f_app_ac, f_app_no_eq};
                let one_term: tamarin_term::lterm::LNTerm = f_app_no_eq(nat_one_sym(), vec![]);
                let s_plus_one = f_app_ac(AcSym::NatPlus, vec![ns.clone(), one_term]);
                let exists = red
                    .sys
                    .subterm_store
                    .subterms
                    .iter()
                    .any(|c| c.small == *nt && c.big == s_plus_one)
                    || red
                        .sys
                        .subterm_store
                        .solved_subterms
                        .iter()
                        .any(|c| c.small == *nt && c.big == s_plus_one);
                if !exists {
                    red.sys.invalidate_max_var_idx_cache();
                    red.sys.subterm_store_mut().subterms.push(
                        crate::tools::subterm_store::SubtermConstraint {
                            small: nt.clone(),
                            big: s_plus_one,
                            propagated: false,
                        },
                    );
                }
            }
        }
        // splitSubterms — SubD + NatD leaves union into negSubterms.
        for x in &splits_all {
            if let SubtermSplit::SubtermD(s, t) | SubtermSplit::NatSubtermD(s, t) = x {
                red.sys.invalidate_max_var_idx_cache();
                red.sys.subterm_store_mut().add_neg(s.clone(), t.clone());
            }
        }
        // negSubterms \ alreadyFalse.
        for p in &already_false {
            if let Ok(pos) = red.sys.subterm_store.neg_subterms.binary_search(p) {
                red.sys.invalidate_max_var_idx_cache();
                red.sys.subterm_store_mut().neg_subterms.remove_at(pos);
            }
        }
        // Not a change by itself (`ignoringOldSst1`).
        red.sys.subterm_store_mut().old_neg_subterms = original_negs;
    }

    // Phase 2: `simpSplitPosSt`, one split step per positive subterm:
    // `[TrueD]` drops it, `[]` is a contradiction (it stays, as a goal),
    // no step leaves it without a goal, and a real split makes a goal.
    let mut kept: Vec<crate::tools::subterm_store::SubtermConstraint> = Vec::new();
    let solved: Vec<crate::tools::subterm_store::SubtermConstraint> =
        std::mem::take(&mut red.sys.subterm_store_mut().solved_subterms);
    let mut subs = std::mem::take(&mut red.sys.subterm_store_mut().subterms);
    // sst0: `posSubterms \ solvedSubterms`.
    subs.retain(|c| !solved.iter().any(|x| x.small == c.small && x.big == c.big));
    // `splittableSubterms`.
    let mut subterm_goals: Vec<crate::constraint::constraints::Goal> = Vec::new();
    for c in subs {
        let split = subterm_step(&reducible, &c.small, &c.big, &mut mk_fresh);
        match split {
            Some(ref entries)
                if entries.len() == 1 && matches!(entries[0], SubtermSplit::TrueD) =>
            {
                // `toRemoveAsTrue` removes the pair from the live store.
                // Only `solveSubtermGoal` populates `solved_subterms`.
            }
            Some(ref entries) if entries.is_empty() => {
                contradictory = true;
                subterm_goals.push(crate::constraint::constraints::Goal::Subterm((
                    c.small.clone(),
                    c.big.clone(),
                )));
                kept.push(c);
            }
            None => kept.push(c),
            Some(splits) => {
                subterm_goals.push(crate::constraint::constraints::Goal::Subterm((
                    c.small.clone(),
                    c.big.clone(),
                )));
                // Arity-one deduction: a split `[SubtermD st, EqualD st]`
                // with `st` a negative subterm gives the equality.
                let ss = &splits;
                if let (Some(SubtermSplit::SubtermD(s1, b1)), Some(SubtermSplit::EqualD(s2, b2))) =
                    (ss.first(), ss.get(1))
                    && ss.len() == 2
                    && s1 == s2
                    && b1 == b2
                {
                    // st = (s1, b1)
                    let st_pair = (s1.clone(), b1.clone());
                    if red
                        .sys
                        .subterm_store
                        .neg_subterms
                        .binary_search(&st_pair)
                        .is_ok()
                    {
                        // emit l = r as positive equality
                        let atom = mk_eq_atom(s1, b1);
                        let f = crate::guarded::Guarded::Atom(atom);
                        if !new_formulas.contains(&f) {
                            new_formulas.push(f);
                        }
                    }
                }
                kept.push(c);
            }
        }
    }
    red.sys.invalidate_max_var_idx_cache();
    red.sys.subterm_store_mut().subterms = kept;
    red.sys.invalidate_max_var_idx_cache();
    red.sys.subterm_store_mut().solved_subterms = solved;

    // Phase 3: `negativeSubtermVars` (S_neg): `s ¬⊏ r, t ⊏ r` gives
    // `s ¬⊏ t, s ≠ t`.
    {
        let negs: Vec<(tamarin_term::lterm::LNTerm, tamarin_term::lterm::LNTerm)> =
            red.sys.subterm_store.neg_subterms.to_vec();
        let pos: Vec<(tamarin_term::lterm::LNTerm, tamarin_term::lterm::LNTerm)> = red
            .sys
            .subterm_store
            .subterms
            .iter()
            .chain(red.sys.subterm_store.solved_subterms.iter())
            .map(|c| (c.small.clone(), c.big.clone()))
            .collect();
        for (ns, nr) in &negs {
            for (ps, pr) in &pos {
                if nr == pr {
                    // emit ¬(ns = ps)
                    emit_neg_eq(ns.clone(), ps.clone(), &mut new_formulas);
                    // negSubterms ∪ {(ns, ps)}.
                    red.sys.invalidate_max_var_idx_cache();
                    red.sys.subterm_store_mut().add_neg(ns.clone(), ps.clone());
                }
            }
        }
    }

    // Phase 3b: `hasSubtermCycle` (S_chain) only sets the flag.
    if !contradictory
        && crate::tools::subterm_store::has_subterm_cycle(&reducible, &red.sys.subterm_store)
    {
        contradictory = true;
    }

    // Phase 4: `simpNatCycles`, unconditionally.
    {
        let pos_pairs: Vec<(tamarin_term::lterm::LNTerm, tamarin_term::lterm::LNTerm)> = red
            .sys
            .subterm_store
            .subterms
            .iter()
            .map(|c| (c.small.clone(), c.big.clone()))
            .collect();
        match nat_subterm_equalities(&pos_pairs) {
            None => {
                contradictory = true;
            }
            Some(eqs) => {
                for (l, r) in eqs {
                    let atom = mk_eq_atom(&l, &r);
                    let f = crate::guarded::Guarded::Atom(atom);
                    if !new_formulas.contains(&f) {
                        new_formulas.push(f);
                    }
                }
            }
        }
    }

    // `simpSubterms` goal update, only for a non-empty goal list: remove
    // open subterm goals not in it, add the new ones. Divergence: Haskell
    // walks `posSubterms` in set order, Rust in insertion order, which can
    // number several goals added in one pass differently.
    if !subterm_goals.is_empty() {
        use crate::constraint::constraints::Goal;
        let to_remove: Vec<Goal> = red
            .sys
            .goals
            .iter()
            .filter(|(g, st)| !st.solved && matches!(g, Goal::Subterm(_)))
            .filter(|(g, _)| !subterm_goals.contains(g))
            .map(|(g, _)| g.clone())
            .collect();
        let to_add: Vec<Goal> = subterm_goals
            .iter()
            .filter(|g| !red.sys.goals.iter().any(|(eg, _)| eg == *g))
            .cloned()
            .collect();
        if !to_remove.is_empty() || !to_add.is_empty() {
            changed_goals = true;
        }
        for g in &to_remove {
            red.sys.invalidate_max_var_idx_cache();
            red.sys.goals_mut().retain(|(eg, _)| eg != g);
        }
        for g in to_add {
            red.insert_goal(g);
        }
    }

    if contradictory {
        red.sys.subterm_store_mut().contradictory = true;
    }
    // Match simpSubterms: compare the resulting constraints, ignoring the
    // old-negative bookkeeping and Rust's propagation markers. Intermediate
    // removal/reinsertion of an already-false negative is not a change.
    let store = &red.sys.subterm_store;
    let changed_store = store.contradictory != previous_contradictory
        || store.neg_subterms != previous_neg
        || pairs(&store.subterms) != previous_pos
        || pairs(&store.solved_subterms) != previous_solved;
    let changed_formulas = new_formulas.iter().any(|f| {
        !crate::guarded::stores_contains(&red.sys.formulas, f)
            && !crate::guarded::stores_contains(&red.sys.solved_formulas, f)
    });
    if changed_store || changed_goals || changed_formulas {
        red.changed = ChangeIndicator::Changed;
    }
    // `forM_ formulas insertFormula`, in derivation order.
    red.insert_formulas(new_formulas)
}

#[cfg(test)]
#[path = "simplify_tests.rs"]
mod tests;
