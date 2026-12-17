// Currently GPL 3.0; see README.md for licensing details.

//! Earlier KU witnesses for applications hidden by AC flattening.
//!
//! In TamarinDyLean, `DGraph.NormalCore.kuCtor` applies to **every**
//! decomposition of a constructor-only application modulo AC. For example,
//! `KU(a ++ b ++ c)` requires `KU(a ++ c)` strictly earlier, even when
//! the input grouped `a ++ b`.
//! `NormalForm/Ctor.lean` (`ku_union`) constructs all nonempty submultisets
//! in size order. `DH/Realise.lean` (`ku_of_factors`) uses the same argument
//! for normal products. Equal messages share one witness (`kuUnique`).
//!
//! Here the system stores constraints on such graphs. Insertion covers
//! individual operands. A larger part matters when already present, matched
//! by a KU guard, or ordered after a KD conclusion (`kdBeforeKu`). At the
//! simplification fixpoint each such part must precede every containing
//! application. Adding a witness restarts simplification, so uniqueness,
//! new guard matches and further order constraints apply to it too.
//!
//! Lean's `pairKUStep` requires a normal parent and correspondence between
//! KU actions and conclusions. It introduces a fresh witness. Ordering an
//! existing witness directly uses the same inference followed by KU
//! uniqueness. Lean checks normality of the parent for the step and of
//! the part for the merge (`normalTerm`). AC regrouping alone cannot
//! establish normality under other equations such as DH cancellation.
//! The graph interpretation is `HoldsOnAnnotations` in `NormalForm/Simulation.lean`.
//! Its trace coverage argument requires KU-free restrictions and allows
//! additional internal actions. It does not prove that every simplified
//! Rust system can be completed to a normal graph.

use super::{atom_has_unbound_pattern_var, match_skolemized, LNSubst, Reduction};
use crate::constraint::constraints::{LessAtom, Reason};
use crate::constraint::solver::reduction::ku_decomp_args;
use crate::constraint::system::System;
use crate::prove::ProveError;
use std::collections::{BTreeMap, BTreeSet};
use tamarin_term::function_symbols::{AcSym, FunSym};
use tamarin_term::lterm::{LNTerm, LSort, LVar};
use tamarin_term::term::{f_app_ac, Term};
use tamarin_term::vterm::{var_term, Lit};

#[derive(Clone, Copy)]
struct Parts<'a> {
    op: AcSym,
    args: &'a [LNTerm],
}

impl<'a> Parts<'a> {
    fn of(term: &'a LNTerm) -> Option<Self> {
        let Term::App(FunSym::Ac(op), _) = term else {
            return None;
        };
        Some(Self {
            op: *op,
            args: ku_decomp_args(term)?,
        })
    }

    // PairKU.isCtorKU removes the part and reconstructs the parent modulo AC.
    // With sorted, flattened arguments, consuming distinct occurrences and
    // leaving a nonempty remainder gives exactly that decomposition.
    fn proper_in(self, whole: Self) -> bool {
        let mut remaining = whole.args.iter();
        self.op == whole.op
            && self.args.len() < whole.args.len()
            && self.args.iter().all(|x| remaining.any(|y| y == x))
    }
}

pub(super) fn needed(sys: &System) -> bool {
    sys.ku_actions()
        .any(|(_, _, t)| Parts::of(t).is_some_and(|p| p.args.len() >= 3))
        && !super::super::contradictions::has_false_formula(sys)
}

/// A fresh witness needs an unbound timepoint. Its message can match
/// a message variable or an AC group. Explicit actions such as KU of a
/// pair or hash can narrow the pattern before we enumerate any groups.
pub(super) fn hidden_pattern<'a>(
    time: &LNTerm,
    fact: &'a crate::fact::LNFact,
    vars: &[LVar],
) -> Option<&'a LNTerm> {
    if !fact.is_ku() || !atom_has_unbound_pattern_var(time, vars) {
        return None;
    }
    let m = fact.terms().first()?;
    (Parts::of(m).is_some()
        || matches!(m, Term::Lit(Lit::Var(v)) if v.sort == LSort::Msg && vars.contains(v)))
    .then_some(m)
}

#[derive(Default)]
pub(super) struct Demands {
    // Opened binders are fresh across all guards in this pass.
    patterns: BTreeMap<LNTerm, Vec<LVar>>,
}

impl Demands {
    pub(super) fn observe(&mut self, pattern: &LNTerm, vars: &[LVar]) {
        self.patterns
            .entry(pattern.clone())
            .or_insert_with(|| vars.to_vec());
    }

    pub(super) fn apply(mut self, red: &mut Reduction, fresh: u64) -> Result<(), ProveError> {
        let sys = &red.sys;
        let known: BTreeMap<_, _> = sys
            .ku_actions()
            .filter_map(|(i, _, t)| Some((t, (i, Parts::of(t)?))))
            .collect();
        let adj = sys.build_always_before_adj();
        let mut orders = Vec::new();
        let mut maximal = Vec::new();
        for (&part, &(i, xs)) in &known {
            let mut contained = false;
            for &(j, ys) in known.values() {
                if !xs.proper_in(ys) {
                    continue;
                }
                contained = true;
                // The order is strict. Two actions at the same node require
                // an explicit self-edge so the cycle check rejects them.
                let ordered = if i == j {
                    sys.less_atoms
                        .iter()
                        .any(|l| l.smaller == i && l.larger == j)
                } else {
                    sys.always_before_with(&adj, &i, &j)
                };
                if !ordered {
                    orders.push(LessAtom::new(i, j, Reason::Adversary));
                }
            }
            if !contained && xs.args.len() >= 3 {
                maximal.push((part, i, xs));
            }
        }

        // N6 orders a KD conclusion before KU of the same message.
        for (_, _, t) in sys.all_kd_concs() {
            if Parts::of(t).is_some() {
                self.observe(t, &[]);
            }
        }
        // One witness in a maximal application suffices. The next iteration
        // orders it against every other containing application.
        let mut missing = BTreeMap::new();
        for (pattern, vars) in self.patterns {
            if !atom_has_unbound_pattern_var(&pattern, &vars) {
                if !known.contains_key(&pattern)
                    && let Some(xs) = Parts::of(&pattern)
                    && let Some((_, j, _)) = maximal.iter().find(|(_, _, ys)| xs.proper_in(*ys))
                {
                    missing.insert(pattern, *j);
                }
                continue;
            }
            // Match with one extra operand for a nonempty complement. System
            // variables stay rigid, including those bound by earlier guards.
            let rest = LVar::new("rest", LSort::Msg, fresh);
            let bindable: BTreeSet<_> = vars
                .iter()
                .chain([&rest])
                .map(|v| (v.name, v.idx))
                .collect();
            for &(whole, j, parts) in &maximal {
                if Parts::of(&pattern).is_some_and(|p| p.op != parts.op) {
                    continue;
                }
                let split = f_app_ac(parts.op, vec![pattern.clone(), var_term(rest)]);
                for bindings in
                    match_skolemized(&red.ctx.maude, &bindable, vec![(whole.clone(), split)])?
                {
                    let part = tamarin_term::subst::apply_vterm(
                        &LNSubst::from_list(bindings),
                        pattern.clone(),
                    );
                    if Parts::of(&part).is_some_and(|p| p.proper_in(parts))
                        && !known.contains_key(&part)
                    {
                        missing.entry(part).or_insert(j);
                    }
                }
            }
        }
        for order in orders {
            red.insert_less(order);
        }
        for (part, outer) in missing {
            red.require_ku_before(outer, part, false);
        }
        Ok(())
    }
}
