// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

use super::*;
use tamarin_term::maude_sig::pair_maude_sig;

use tamarin_test_support::require_maude_path;

fn ctx() -> Option<ProofContext> {
    let path = require_maude_path()?;
    // A maude that resolved but will not start is the same misconfiguration
    // as a dangling MAUDE_PATH: swallowing it with `.ok()?` would silently
    // skip every maude-backed test in this file, so fail loudly instead.
    let h = tamarin_term::algebra_session::AlgebraSession::start(&path, pair_maude_sig())
        .unwrap_or_else(|e| {
            panic!(
                "maude at {path} failed to start: {e:?} — every maude-backed \
                 test here would otherwise skip silently"
            )
        });
    Some(ProofContext::new(h, Vec::new()))
}

#[test]
fn solved_atoms_preserve_distinct_free_variable_instances() {
    use crate::atom::ProtoAtom;
    use tamarin_term::lterm::{BVar, LSort, LVar};
    use tamarin_term::vterm::var_term;

    let Some(ctx) = ctx() else { return };
    let atom = |index| {
        let term = var_term(BVar::Free(LVar::new("x", LSort::Fresh, index)));
        Guarded::Atom(ProtoAtom::EqE(term.clone(), term))
    };
    let mut red = Reduction::new(&ctx, System::empty());
    for index in [21, 31] {
        red.changed = ChangeIndicator::Unchanged;
        assert!(matches!(
            red.insert_formula(atom(index)).unwrap(),
            SystemOutcome::Linear
        ));
        assert_eq!(red.changed, ChangeIndicator::Changed);
    }
    assert_eq!(red.sys.solved_formulas.len(), 2);
    for index in [21, 31] {
        assert!(crate::guarded::stores_contains(
            &red.sys.solved_formulas,
            &atom(index)
        ));
        red.changed = ChangeIndicator::Unchanged;
        assert!(matches!(
            red.insert_formula(atom(index)).unwrap(),
            SystemOutcome::Linear
        ));
        assert_eq!(red.changed, ChangeIndicator::Unchanged);
    }
}

/// The index-0 variable leaf of the given name and sort.
fn mkvar_ln(name: &str, sort: tamarin_term::lterm::LSort) -> tamarin_term::lterm::LNTerm {
    tamarin_term::vterm::var_term(tamarin_term::lterm::LVar::new(name, sort, 0))
}

/// `ku_vars` must read the two variables `removePermutations` permutes
/// off the AC constructor rules' own `KU(x)`, `KU(y)` premises — and
/// answer `OtherRule` for every other premise shape, including the
/// `KD`-headed destruction rules generated alongside them.
#[test]
fn ku_vars_reads_the_ac_constructor_premise_variables() {
    use crate::rule::{IntrRuleAC, ProtoRuleACInstInfo, Rule, RuleACInst, RuleInfo};
    use tamarin_term::function_symbols::{AcSym, FunSym};

    let inst = |r: &IntrRuleAC| -> RuleACInst {
        Rule::new(
            RuleInfo::<ProtoRuleACInstInfo, _>::Intr(r.info.clone()),
            r.premises.clone(),
            r.conclusions.clone(),
            r.actions.clone(),
        )
    };
    // c_xor / c_mult (`multisetIntruderRules`' union constructor) are
    // the two builtin AC construction rules solveAction can label an
    // AC-headed `KU` goal with.
    for (rules, sym) in [
        (crate::intruder_rules::xor_intruder_rules(), AcSym::Xor),
        (
            crate::intruder_rules::multiset_intruder_rules(),
            AcSym::Union,
        ),
    ] {
        let constr = rules
            .iter()
            .find(|r| crate::rule::is_ac_constr_rule(&inst(r)) == Some(FunSym::Ac(sym)))
            .expect("generator emits one AC construction rule");
        let ru = inst(constr);
        let IsAcConstructor::AcConstructor(v1, v2) = ku_vars(&ru) else {
            panic!("{sym:?} construction rule must yield two KU premise vars");
        };
        // Exactly the rule's own premise variables, in premise order.
        let prem_var = |i: usize| match ru.premises[i].terms() {
            [tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(v))] => *v,
            other => panic!("premise {i} is not a single-variable fact: {other:?}"),
        };
        assert_eq!(ru.premises[0].tag, crate::fact::FactTag::Ku);
        assert_eq!(ru.premises[1].tag, crate::fact::FactTag::Ku);
        assert_eq!((v1, v2), (prem_var(0), prem_var(1)));
        assert_ne!(v1, v2);

        // The destruction rules from the same generator lead with a
        // `KD` premise, so they carry no permutable variable pair.
        for d in rules
            .iter()
            .filter(|r| matches!(r.info, crate::rule::IntrRuleACInfo::DestrRule { .. }))
        {
            assert_eq!(
                ku_vars(&inst(d)),
                IsAcConstructor::OtherRule,
                "destruction rule must not claim an AC-constructor var pair"
            );
        }
    }
}

#[test]
fn insert_goal_marks_changed() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    // A fresh `Reduction` starts `Unchanged`.  Without that precondition the
    // assertion after the insert below would hold whatever `insert_goal`
    // does. The simplifier fixpoint resets and re-reads this flag on every
    // iteration; without the precondition, it would also run forever on its
    // first step.
    assert_eq!(r.changed, ChangeIndicator::Unchanged);
    let v = tamarin_term::lterm::LVar::new("k", tamarin_term::lterm::LSort::Msg, 0);
    let f = crate::fact::LNFact::new(crate::fact::FactTag::Out, vec![]);
    let g = Goal::Action(v, f);
    r.insert_goal(g.clone());
    assert_eq!(r.changed, ChangeIndicator::Changed);
    assert_eq!(r.sys.goals.len(), 1);
    assert_eq!(r.sys.goals[0].0, g, "the goal is stored verbatim");
    assert!(!r.sys.goals[0].1.solved, "a fresh goal is open");
    // A second insert of the same goal does nothing.  HS `insertGoal` is
    // `M.insertWith combineGoalStatus` keyed by the goal.  The second
    // insert therefore merges into the first slot and raises no change
    // signal.  If the deduplication failed, the insert would append a
    // second copy with `solved=false`. The enclosing fixpoints would then
    // never converge.
    r.changed = ChangeIndicator::Unchanged;
    r.insert_goal(g);
    assert_eq!(r.sys.goals.len(), 1, "duplicate goal must not be re-added");
    assert_eq!(r.changed, ChangeIndicator::Unchanged);
}

/// `solveSplit` (Goals.hs) returns "split" even when the split has a single
/// alternative.
#[test]
fn solve_split_single_alternative_is_named_split() {
    use crate::constraint::constraints::Goal;
    use tamarin_term::builtin::msg_var;
    use tamarin_term::lterm::{LSort, LVar};
    use tamarin_term::subst_vfresh::SubstVFresh;

    let Some(ctx) = ctx() else { return };
    let x = LVar::new("x", LSort::Msg, 0);
    let mut sys = System::empty();
    let split = sys
        .eq_store_mut()
        .add_disj(vec![SubstVFresh::from_list(vec![(x, msg_var("y", 1))])]);
    let mut red = Reduction::new(&ctx, sys);
    red.insert_goal(Goal::Split(split));
    assert!(matches!(
        red.solve_split_goal(split).expect("split solve"),
        GoalCases::LinearNamed(ref name) if name == "split"
    ));
}

#[test]
fn solve_term_eqs_trivial_equation_binds_nothing() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    // x =? x is trivially true.
    let v = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 0);
    use tamarin_term::vterm::Lit;
    let t: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v));
    let r_out = r
        .solve_term_eqs(
            SplitStrategy::SplitNow,
            &[tamarin_term::rewriting::Equal {
                lhs: t.clone(),
                rhs: t,
            }],
        )
        .expect("solve");
    assert!(matches!(r_out, SystemOutcome::Linear));
    assert!(r.sys.eq_store().subst.is_empty());
}

#[test]
fn solve_term_eqs_unifies_two_vars() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    // x =? y produces a single mgu.
    use tamarin_term::vterm::Lit;
    let x = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 0);
    let y = tamarin_term::lterm::LVar::new("y", tamarin_term::lterm::LSort::Msg, 0);
    let tx: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(x));
    let ty: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(y));
    let r_out = r
        .solve_term_eqs(
            SplitStrategy::SplitNow,
            &[tamarin_term::rewriting::Equal { lhs: tx, rhs: ty }],
        )
        .expect("solve");
    assert!(matches!(r_out, SystemOutcome::Linear));
    assert_eq!(r.changed, ChangeIndicator::Changed);
}

// =====================================================================
// subst_system — Haskell-equivalent invariants
// =====================================================================
//
// Haskell's `Theory.Constraint.Solver.Reduction.substSystem`:
//   substSystem = do
//     c1 <- substNodes
//     substEdges
//     substLastAtom
//     substLessAtoms
//     ...
//     c2 <- substGoals
//     return (c1 <> c2)
// pulls the eq-store substitution through every node id, edge,
// less atom, last atom, and goal. The Rust port should preserve
// these invariants on completion.

/// `i_2 =? j_3` binds the variable with the higher index.  The eq-store
/// maps `j ↦ i`.  Every `subst_system` test below must therefore put the
/// node id that it wants rewritten on the `j` side.  A constraint that
/// mentions only `i` sits on the representative.  The pass does nothing to
/// such a constraint, so the pass cannot fail that test.
fn eqstore_binds_j_to_i(
    r: &mut Reduction<'_>,
    i: tamarin_term::lterm::LVar,
    j: tamarin_term::lterm::LVar,
) {
    use tamarin_term::vterm::Lit;
    let _ = r
        .solve_term_eqs(
            SplitStrategy::SplitNow,
            &[tamarin_term::rewriting::Equal {
                lhs: tamarin_term::term::Term::Lit(Lit::Var(i)),
                rhs: tamarin_term::term::Term::Lit(Lit::Var(j)),
            }],
        )
        .expect("solve");
    assert_eq!(
        tamarin_term::subst::apply_vterm(
            &r.sys.eq_store().subst,
            tamarin_term::term::Term::Lit(Lit::Var(j)),
        ),
        tamarin_term::term::Term::Lit(Lit::Var(i)),
        "precondition: the unifier keeps the lower-idx id, so j ↦ i"
    );
}

#[test]
fn subst_system_rewrites_edge_node_ids_through_eqstore() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    use tamarin_term::lterm::{LSort, LVar};
    let i = LVar::new("i", LSort::Node, 2);
    let j = LVar::new("j", LSort::Node, 3);
    let t = LVar::new("t", LSort::Node, 99);
    // One edge has `j` as its source and one has `j` as its target.  The
    // test therefore observes both endpoint rewrites.  `t` is outside the
    // domain of the eq-store and must stay unchanged.
    r.sys.invalidate_max_var_idx_cache();
    r.sys
        .content_mut()
        .edges
        .push(crate::constraint::constraints::Edge {
            src: (j, crate::rule::ConcIdx(0)),
            tgt: (t, crate::rule::PremIdx(0)),
        });
    r.sys
        .content_mut()
        .edges
        .push(crate::constraint::constraints::Edge {
            src: (t, crate::rule::ConcIdx(0)),
            tgt: (j, crate::rule::PremIdx(0)),
        });
    eqstore_binds_j_to_i(&mut r, i, j);
    r.subst_system().expect("solver operation");
    // `substEdges` rewrites both endpoints.  The sort after the pass
    // compares the source first, and `Ord LVar` compares the index first.
    // `i.2` therefore comes before `t.99`.
    assert_eq!(
        r.sys.edges,
        vec![
            crate::constraint::constraints::Edge {
                src: (i, crate::rule::ConcIdx(0)),
                tgt: (t, crate::rule::PremIdx(0)),
            },
            crate::constraint::constraints::Edge {
                src: (t, crate::rule::ConcIdx(0)),
                tgt: (i, crate::rule::PremIdx(0)),
            },
        ],
        "substEdges must map both endpoints through the eq-store"
    );
}

#[test]
fn subst_system_rewrites_less_atom_node_ids() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    use tamarin_term::lterm::{LSort, LVar};
    let i = LVar::new("i", LSort::Node, 2);
    let j = LVar::new("j", LSort::Node, 3);
    let t = LVar::new("t", LSort::Node, 9);
    // `j` appears once as the smaller endpoint and once as the larger one.
    // The test therefore observes both `substLessAtoms` rewrites.
    r.sys.invalidate_max_var_idx_cache();
    for la in [
        crate::constraint::constraints::LessAtom::new(
            j,
            t,
            crate::constraint::constraints::Reason::Formula,
        ),
        crate::constraint::constraints::LessAtom::new(
            t,
            j,
            crate::constraint::constraints::Reason::Formula,
        ),
    ] {
        r.sys.content_mut().less_atoms.push(la);
    }
    eqstore_binds_j_to_i(&mut r, i, j);
    r.subst_system().expect("solver operation");
    assert_eq!(
        r.sys
            .less_atoms
            .iter()
            .map(|la| (la.smaller, la.larger))
            .collect::<Vec<_>>(),
        vec![(i, t), (t, i)],
        "substLessAtoms must map both endpoints, keeping insertion order"
    );
    // `LessAtom`'s `Eq` ignores the reason.  The pretty-printer uses the
    // reason to tell the user where the ordering comes from.  The rewrite
    // must therefore keep the reason instead of resetting it.
    assert!(r
        .sys
        .less_atoms
        .iter()
        .all(|la| la.reason == crate::constraint::constraints::Reason::Formula));
}

#[test]
fn subst_system_idempotent_on_empty_substitution() {
    let Some(ctx) = ctx() else { return };
    // This system has content, but its eq-store is empty.  The early return
    // in `subst_system_once` must leave every component byte-for-byte
    // identical.  The pass reorders the nodes (it mirrors `M.toList`), it
    // sorts and deduplicates the edges, and it deduplicates the less-atoms.
    // An early return with the wrong condition therefore shows up here as a
    // reorder, even though no id changes.
    use tamarin_term::lterm::{LSort, LVar};
    let mut sys = System::empty();
    let hi = LVar::new("i", LSort::Node, 7);
    let lo = LVar::new("i", LSort::Node, 1);
    let info = || {
        crate::rule::RuleInfo::Proto(crate::rule::ProtoRuleACInstInfo {
            name: crate::rule::ProtoRuleName::Stand("R"),
            attributes: crate::rule::RuleAttributes::empty(),
            loop_breakers: Vec::new(),
        })
    };
    // The insertion order is descending by id.  Only a pass that really
    // runs sorts these nodes.
    sys.add_node(hi, crate::rule::Rule::new(info(), vec![], vec![], vec![]));
    sys.add_node(lo, crate::rule::Rule::new(info(), vec![], vec![], vec![]));
    sys.add_edge(crate::constraint::constraints::Edge {
        src: (hi, crate::rule::ConcIdx(0)),
        tgt: (lo, crate::rule::PremIdx(0)),
    });
    sys.add_less(crate::constraint::constraints::LessAtom::new(
        lo,
        hi,
        crate::constraint::constraints::Reason::Formula,
    ));
    let mut r = Reduction::new(&ctx, sys);
    let before = r.sys.clone();
    let before_changed = r.changed;
    assert!(
        r.sys.eq_store().subst.is_empty(),
        "precondition: nothing to substitute"
    );
    r.subst_system().expect("solver operation");
    assert_eq!(r.changed, before_changed, "a no-op pass raises no signal");
    assert_eq!(
        r.sys.nodes.iter().map(|(n, _)| *n).collect::<Vec<_>>(),
        vec![hi, lo],
        "node order must survive an empty-substitution pass"
    );
    assert!(r.sys == before, "an empty substitution rewrites nothing");
}

#[test]
fn rule_merges_reject_mismatched_fact_list_lengths() {
    // The same rule info does not imply the same number of facts. Check
    // every component in both orientations, through each rule-merge path.
    let Some(ctx) = ctx() else { return };
    use tamarin_term::lterm::{LSort, LVar};
    use tamarin_term::rewriting::Equal;
    let i = LVar::new("i", LSort::Node, 2);
    let j = LVar::new("j", LSort::Node, 3);
    let empty = crate::rule::Rule::new(
        crate::rule::RuleInfo::Proto(crate::rule::ProtoRuleACInstInfo {
            name: crate::rule::ProtoRuleName::Stand("R"),
            attributes: crate::rule::RuleAttributes::empty(),
            loop_breakers: Vec::new(),
        }),
        vec![],
        vec![],
        vec![],
    );
    for component in 0..3 {
        let mut longer = empty.clone();
        let lists = [
            &mut longer.premises,
            &mut longer.conclusions,
            &mut longer.actions,
        ];
        lists[component].push(crate::fact::out_fact(tamarin_term::lterm::pub_term("a")));
        for (left, right) in [(&empty, &longer), (&longer, &empty)] {
            for strategy in [SplitStrategy::SplitNow, SplitStrategy::SplitLater] {
                let mut direct = Reduction::new(&ctx, System::empty());
                assert!(matches!(
                    direct
                        .solve_rule_eqs(strategy, &[Equal::new(left.clone(), right.clone())])
                        .unwrap(),
                    SystemOutcome::Contradictory
                ));
                assert!(direct.sys.eq_store().is_false());
                assert!(direct.sys.formulas.is_empty());
            }

            let mut set = Reduction::new(&ctx, System::empty());
            assert!(matches!(
                set.set_nodes(vec![(i, left.clone()), (i, right.clone())])
                    .unwrap(),
                SystemOutcome::Contradictory
            ));
            assert!(set.sys.eq_store().is_false());
            assert!(set.sys.formulas.is_empty());
            assert_eq!(set.sys.nodes.as_slice(), &[(i, left.clone())]);

            let mut sys = System::empty();
            // Reverse insertion order: substitution must still keep the
            // lower original node's rule when the IDs become aliases.
            sys.add_node(j, right.clone());
            sys.add_node(i, left.clone());
            let mut substituted = Reduction::new(&ctx, sys);
            let _ = substituted.solve_node_id_eqs(&[Equal::new(i, j)]).unwrap();
            substituted.subst_system().unwrap();
            assert_eq!(substituted.sys.nodes.len(), 1);
            assert_eq!(&substituted.sys.nodes[0].1, left);
            assert!(substituted.sys.eq_store().is_false());
            assert!(crate::guarded::stores_contains(
                &substituted.sys.formulas,
                &crate::guarded::gfalse()
            ));
            assert_eq!(
                bounds_max(&substituted.sys),
                bounds_max_uncached(&substituted.sys)
            );
        }
    }
}

#[test]
fn subst_system_merges_collided_nodes_and_equates_their_rules() {
    // When two nodes collapse to the same canonical id, Haskell's
    // `setNodes` runs `solveRuleEqs` on their facts before substituting
    // the remaining system. Verify
    // that the merge happens and only one node remains under the
    // canonical id.
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    use tamarin_term::lterm::{LSort, LVar};
    use tamarin_term::vterm::Lit;
    let i = LVar::new("i", LSort::Node, 2);
    let j = LVar::new("j", LSort::Node, 3);
    // Two empty rule instances, one keyed by i and one by j.
    let ru = || crate::rule::Rule {
        info: crate::rule::RuleInfo::Proto(crate::rule::ProtoRuleACInstInfo {
            name: crate::rule::ProtoRuleName::Stand("R"),
            attributes: crate::rule::RuleAttributes::empty(),
            loop_breakers: Vec::new(),
        }),
        premises: vec![],
        conclusions: vec![],
        actions: vec![],
        new_vars: vec![],
    };
    r.sys.add_node(i, ru());
    r.sys.add_node(j, ru());
    let ti = tamarin_term::term::Term::Lit(Lit::Var(i));
    let tj = tamarin_term::term::Term::Lit(Lit::Var(j));
    let _ = r
        .solve_term_eqs(
            SplitStrategy::SplitNow,
            &[tamarin_term::rewriting::Equal { lhs: ti, rhs: tj }],
        )
        .expect("solve");
    r.subst_system().expect("solver operation");
    assert_eq!(
        r.sys.nodes.len(),
        1,
        "two nodes with the same canonical id should merge"
    );
}

#[test]
fn solve_fact_eqs_tag_mismatch_is_contradictory() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    let f1 = crate::fact::LNFact::new(crate::fact::FactTag::Out, vec![]);
    let f2 = crate::fact::LNFact::new(crate::fact::FactTag::In, vec![]);
    let r_out = r
        .solve_fact_eqs(
            SplitStrategy::SplitNow,
            &[tamarin_term::rewriting::Equal { lhs: f1, rhs: f2 }],
        )
        .expect("solve");
    assert!(matches!(r_out, SystemOutcome::Contradictory));
}

#[test]
fn solve_disj_goal_empty_is_contradictory() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    let d = Disj(Vec::<Guarded>::new());
    let out = r.solve_disj_goal(&d).expect("solver operation");
    assert!(matches!(out, GoalCases::Contradictory));
}

#[test]
fn goal_cases_preserve_each_branch_counter_and_adopt_the_singleton() {
    let Some(ctx) = ctx() else { return };
    let mut red = Reduction::new(&ctx, System::empty());
    let start = red.fresh.next_index();
    let branches = vec![
        GoalBranch {
            name: "left".into(),
            sys: System::empty(),
            counter: start + 10,
        },
        GoalBranch {
            name: "right".into(),
            sys: System::empty(),
            counter: start + 20,
        },
    ];
    let GoalCases::Cases(branches) = red.finish_goal_cases(branches) else {
        panic!("multiple goal arms must remain separate cases");
    };
    assert_eq!(
        branches
            .iter()
            .map(|branch| branch.counter)
            .collect::<Vec<_>>(),
        [start + 10, start + 20]
    );

    let marker = tamarin_term::lterm::LVar::new("i", tamarin_term::lterm::LSort::Node, 99);
    let mut singleton = System::empty();
    singleton.content_mut().last_atom = Some(marker);
    assert!(matches!(
        red.finish_goal_cases(
            vec![GoalBranch {
                name: "only".into(),
                sys: singleton,
                counter: start + 30,
            }],
        ),
        GoalCases::LinearNamed(name) if name == "only"
    ));
    assert_eq!(red.sys.last_atom, Some(marker));
    assert_eq!(red.fresh.next_index(), start + 30);
}

#[test]
fn solve_disj_goal_singleton_is_linear() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    // Use gtrue() = Conj([]): it gets decomposed into solved_formulas
    // by insert_formula (not raw-pushed to formulas).
    let f = crate::guarded::gtrue();
    let d = Disj(vec![f.clone()]);
    r.insert_goal(Goal::Disj(d.clone()));
    let out = crate::constraint::solver::goals::solve_goal(&mut r, &Goal::Disj(d.clone()))
        .expect("solver operation");
    // Haskell `solveDisjunction` has no singleton special-case: a lone
    // alternative is named `case_1` (and `ppCases` only elides the
    // heading for the empty name), so the Rust continuation is a
    // single named linear case `case_1`, not an unnamed `Linear`.
    assert!(matches!(&out, GoalCases::LinearNamed(n) if n == "case_1"));
    // gtrue (Conj []) decomposes to solved_formulas — see
    // insert_formula_inner for the Conj arm.
    assert!(crate::guarded::stores_contains(&r.sys.solved_formulas, &f));
    assert!(r
        .sys
        .goals
        .iter()
        .any(|(g, s)| matches!(g, Goal::Disj(_)) && s.solved));
}

#[test]
fn solve_disj_goal_two_branches_forks() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    let f1 = crate::guarded::gtrue(); // Conj([]) → solved_formulas
    let f2 = crate::guarded::gfalse(); // Disj([]) → formulas (gfalse sentinel)
    let d = Disj(vec![f1.clone(), f2.clone()]);
    r.insert_goal(Goal::Disj(d.clone()));
    let out = crate::constraint::solver::goals::solve_goal(&mut r, &Goal::Disj(d.clone()))
        .expect("solver operation");
    match out {
        GoalCases::Cases(systems) => {
            assert_eq!(systems.len(), 2);
            assert!(crate::guarded::stores_contains(
                &systems[0].sys.solved_formulas,
                &f1
            ));
            assert!(crate::guarded::stores_contains(
                &systems[1].sys.formulas,
                &f2
            ));
            for branch in &systems {
                let s = &branch.sys;
                assert!(s
                    .goals
                    .iter()
                    .any(|(g, st)| matches!(g, Goal::Disj(_)) && st.solved));
            }
        }
        other => panic!("expected Cases, got {:?}", other),
    }
}

/// `solveDisjunction` (Goals.hs) has no case for a lone survivor: like any
/// single Disj branch it continues in place, under its own case name.
#[test]
fn solve_disj_goal_adopts_lone_survivor() {
    let Some(ctx) = ctx() else { return };
    use crate::atom::ProtoAtom;
    use crate::guarded::Guarded;
    use tamarin_term::lterm::{pub_term, BVar, LVar};
    let pub_name = |n: &str| pub_term::<BVar<LVar>>(n);
    let contradictory = Guarded::Atom(ProtoAtom::EqE(pub_name("a"), pub_name("b")));
    let d = Disj(vec![contradictory, crate::guarded::gtrue()]);
    let mut r = Reduction::new(&ctx, System::empty());
    r.insert_goal(Goal::Disj(d.clone()));
    let out = crate::constraint::solver::goals::solve_goal(&mut r, &Goal::Disj(d))
        .expect("solver operation");
    assert!(
        matches!(&out, GoalCases::LinearNamed(name) if name == "case_2"),
        "expected the lone survivor to be adopted, got {out:?}"
    );
}

#[test]
fn solve_subterm_goal_marks_solved_and_moves() {
    let Some(ctx) = ctx() else { return };
    let mut sys = System::empty();
    let v = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 0);
    let w = tamarin_term::lterm::LVar::new("y", tamarin_term::lterm::LSort::Msg, 0);
    let tx: tamarin_term::lterm::LNTerm =
        tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(v));
    let ty: tamarin_term::lterm::LNTerm =
        tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(w));
    sys.invalidate_max_var_idx_cache();
    sys.subterm_store_mut().add(tx.clone(), ty.clone());
    sys.add_goal(Goal::Subterm((tx.clone(), ty.clone())));
    let mut r = Reduction::new(&ctx, sys);
    let out = crate::constraint::solver::goals::solve_goal(
        &mut r,
        &Goal::Subterm((tx.clone(), ty.clone())),
    )
    .expect("solver operation");
    // `x:msg ⊏ y:msg`: big is a bare variable, so `splitSubterm`
    // (singleStep) cannot decompose ⇒ a single `SubtermD (x,y)` leaf.
    // HS `solveSubterm` therefore emits ONE case `SubtermSplit1`,
    // moves (x,y) into solvedSubterms, and re-adds (x,y) into
    // posSubterms via the SubtermD arm's `addSubterm` (the next
    // simplify drops it again via `posSubterms \ solvedSubterms`).
    assert!(matches!(&out, GoalCases::LinearNamed(n) if n == "SubtermSplit1"));
    assert_eq!(r.sys.subterm_store.subterms.len(), 1);
    assert_eq!(r.sys.subterm_store.solved_subterms.len(), 1);
    assert!(r
        .sys
        .goals
        .iter()
        .any(|(g, s)| matches!(g, Goal::Subterm(_)) && s.solved));
}

#[test]
fn solve_subterm_self_is_contradictory() {
    let Some(ctx) = ctx() else { return };
    let mut sys = System::empty();
    let v = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 0);
    let tx: tamarin_term::lterm::LNTerm =
        tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(v));
    sys.invalidate_max_var_idx_cache();
    sys.subterm_store_mut().add(tx.clone(), tx.clone());
    let mut r = Reduction::new(&ctx, sys);
    let out = r
        .solve_subterm_goal(&(tx.clone(), tx))
        .expect("solver operation");
    assert!(matches!(out, GoalCases::Contradictory));
    assert!(r.sys.subterm_store.contradictory);
}

/// When the goal's existing node already has the matching action,
/// `solve_action_goal` emits `GoalCases::LinearNamed(rule_case_name)`
/// rather than bare `Linear` — mirrors HS `solveAction`'s `Just ru ->
/// ... return ru` arm (Goals.hs) whose surrounding `showRuleCaseName
/// <$>` (Goals.hs) unconditionally emits the rule's case name.
#[test]
fn solve_action_goal_existing_node_with_action_is_linear_named() {
    let Some(ctx) = ctx() else { return };
    // Build a system with a node already labelled by a rule that
    // produces the action `Out(x)`.
    let mut sys = System::empty();
    let i = tamarin_term::lterm::LVar::new("i", tamarin_term::lterm::LSort::Node, 0);
    let v = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 0);
    use tamarin_term::vterm::Lit;
    let tx: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v));
    let fa = crate::fact::out_fact(tx);
    let ru: crate::rule::RuleACInst = crate::rule::Rule::new(
        crate::rule::RuleInfo::Intr(crate::rule::IntrRuleACInfo::ISend),
        vec![],
        vec![],
        vec![fa.clone()],
    );
    sys.add_node(i, ru);
    sys.add_goal(Goal::Action(i, fa.clone()));
    let mut r = Reduction::new(&ctx, sys);
    let out = crate::constraint::solver::goals::solve_goal(&mut r, &Goal::Action(i, fa.clone()))
        .expect("solver operation");
    // The case name is `showRuleCaseName ru`.  For the `ISend` intruder
    // rule that is the rule name in lower case, `isend`.  The proof tree
    // renders this name after `case `.  The test compares the complete
    // string.  A check that the name is not empty would accept any
    // renaming.
    assert!(
        matches!(&out, GoalCases::LinearNamed(n) if n == "isend"),
        "expected LinearNamed(\"isend\"), got {:?}",
        out
    );
    assert!(r
        .sys
        .goals
        .iter()
        .any(|(g, s)| matches!(g, Goal::Action(_, _)) && s.solved));
}

#[test]
fn solve_action_goal_no_node_no_rules_is_contradictory() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    let i = tamarin_term::lterm::LVar::new("i", tamarin_term::lterm::LSort::Node, 0);
    let v = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 0);
    use tamarin_term::vterm::Lit;
    let tx: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v));
    let fa = crate::fact::out_fact(tx);
    let out = r.solve_action_goal(&i, &fa).expect("solver operation");
    // No rules in the context → no candidates.
    assert!(matches!(out, GoalCases::Contradictory));
}

#[test]
fn solve_action_goal_no_node_with_matching_rule_unifies() {
    let Some(ctx_no) = ctx() else { return };
    // Build a context with one rule that has an Out(y) action.
    let v = tamarin_term::lterm::LVar::new("y", tamarin_term::lterm::LSort::Msg, 0);
    use tamarin_term::vterm::Lit;
    let ty: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v));
    let fact_y = crate::fact::out_fact(ty);
    let rule: crate::rule::ProtoRuleE = crate::rule::Rule::new(
        crate::rule::ProtoRuleEInfo::standard("Send"),
        vec![],
        vec![],
        vec![fact_y],
    );
    let open = crate::theory::OpenProtoRule::new(rule);
    let ctx2 = ProofContext::new(ctx_no.algebra.clone(), vec![open]);
    let mut r = Reduction::new(&ctx2, System::empty());
    // Goal: Out(x) at fresh node i.
    let i = tamarin_term::lterm::LVar::new("i", tamarin_term::lterm::LSort::Node, 0);
    let v2 = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 0);
    let tx: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v2));
    let fa = crate::fact::out_fact(tx);
    let out = r.solve_action_goal(&i, &fa).expect("solver operation");
    // One matching rule with one matching action ⇒ LinearNamed
    // (the rule name); node added in-place to r.sys.
    assert!(
        matches!(&out, GoalCases::LinearNamed(n) if n == "Send"),
        "expected LinearNamed(\"Send\"), got {:?}",
        out
    );
    assert_eq!(r.sys.nodes.len(), 1);
    assert_eq!(r.sys.nodes[0].0, i);
}

#[test]
fn solve_premise_goal_no_user_rules_uses_intruder() {
    // With the intruder rules wired into ProofContext, an `In(x)`
    // premise can be discharged via `ISend` even when no user
    // rules exist. Tests that the intruder-rule fallback works.
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    let i = tamarin_term::lterm::LVar::new("i", tamarin_term::lterm::LSort::Node, 0);
    let v = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 0);
    use tamarin_term::vterm::Lit;
    let tx: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v));
    let fa = crate::fact::in_fact(tx);
    let p = (i, crate::rule::PremIdx(0));
    let out = r.solve_premise_goal(&p, &fa).expect("solver operation");
    // In an empty context only the `ISend` intruder rule supplies `In(x)`.
    // Its `showRuleCaseName` is `isend`.  The solver applies the node and
    // the edge into the premise in place.
    assert!(
        matches!(&out, GoalCases::LinearNamed(n) if n == "isend"),
        "expected LinearNamed(\"isend\"), got {:?}",
        out
    );
    assert!(r.sys.nodes.iter().any(|(_, ru)| matches!(
        ru.info,
        crate::rule::RuleInfo::Intr(crate::rule::IntrRuleACInfo::ISend)
    )));
    assert_eq!(r.sys.edges.len(), 1);
    assert_eq!(r.sys.edges[0].tgt, p);
}

#[test]
fn solve_premise_goal_no_user_rules_unmatchable_fact_is_contradictory() {
    // Use a fact tag that no intruder rule produces (e.g. a
    // user-defined linear `Foo(x)` fact in an empty context).
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    let i = tamarin_term::lterm::LVar::new("i", tamarin_term::lterm::LSort::Node, 0);
    let v = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 0);
    use tamarin_term::vterm::Lit;
    let tx: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v));
    let fa = crate::fact::Fact::new(
        crate::fact::FactTag::Proto(crate::fact::Multiplicity::Linear, "Foo", 1),
        vec![tx],
    );
    let p = (i, crate::rule::PremIdx(0));
    let out = r.solve_premise_goal(&p, &fa).expect("solver operation");
    assert!(matches!(out, GoalCases::Contradictory));
}

#[test]
fn solve_premise_goal_with_matching_rule_inserts_edge() {
    let Some(base) = ctx() else { return };
    // Rule that produces an Out(y) conclusion.
    let v = tamarin_term::lterm::LVar::new("y", tamarin_term::lterm::LSort::Msg, 0);
    use tamarin_term::vterm::Lit;
    let ty: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v));
    let conc_y = crate::fact::out_fact(ty);
    let rule: crate::rule::ProtoRuleE = crate::rule::Rule::new(
        crate::rule::ProtoRuleEInfo::standard("Producer"),
        vec![],
        vec![conc_y],
        vec![],
    );
    let open = crate::theory::OpenProtoRule::new(rule);
    let ctx2 = ProofContext::new(base.algebra.clone(), vec![open]);
    let mut r = Reduction::new(&ctx2, System::empty());
    // Premise: Out(x) at node i, premise idx 0.
    let i = tamarin_term::lterm::LVar::new("i", tamarin_term::lterm::LSort::Node, 5);
    let v2 = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 0);
    let tx: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v2));
    let fa = crate::fact::out_fact(tx);
    let p = (i, crate::rule::PremIdx(0));
    let out = r.solve_premise_goal(&p, &fa).expect("solver operation");
    // Single matching rule → LinearNamed("Producer"); node + edge
    // applied in-place to r.sys.
    assert!(
        matches!(&out, GoalCases::LinearNamed(n) if n == "Producer"),
        "expected LinearNamed(\"Producer\"), got {:?}",
        out
    );
    assert_eq!(r.sys.nodes.len(), 1);
    assert_eq!(r.sys.edges.len(), 1);
    assert_eq!(r.sys.edges[0].tgt, p);
}

#[test]
fn solve_premise_goal_kd_fact_inserts_irecv_chain() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    let i = tamarin_term::lterm::LVar::new("i", tamarin_term::lterm::LSort::Node, 0);
    let v = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 0);
    use tamarin_term::vterm::Lit;
    let tx: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v));
    let fa = crate::fact::kd_fact(tx);
    let p = (i, crate::rule::PremIdx(0));
    let _out = r.solve_premise_goal(&p, &fa).expect("solver operation");
    // KD branch inserts IRecv + Chain goal; the Out(mLearn) premise
    // is recursively solved inline (Haskell's solvePremise behaviour)
    // so it does NOT remain as a queued Premise goal.  The recursive
    // solve picks some producer (or Contradictory if there's none in
    // an empty test ctx); the structural invariants we check here are
    // just the IRecv node and chain goal.
    assert!(r.sys.nodes.iter().any(|(_, ru)| matches!(
        ru.info,
        crate::rule::RuleInfo::Intr(crate::rule::IntrRuleACInfo::IRecv)
    )));
    assert!(r
        .sys
        .goals
        .iter()
        .any(|(g, _)| matches!(g, Goal::Chain(_, _))));
}

#[test]
fn solve_chain_goal_missing_node_is_contradictory() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    let i = tamarin_term::lterm::LVar::new("i", tamarin_term::lterm::LSort::Node, 0);
    let j = tamarin_term::lterm::LVar::new("j", tamarin_term::lterm::LSort::Node, 0);
    let c = (i, crate::rule::ConcIdx(0));
    let p = (j, crate::rule::PremIdx(0));
    let out = r.solve_chain_goal(&c, &p).expect("solver operation");
    assert!(matches!(out, GoalCases::Contradictory));
}

#[test]
fn solve_chain_goal_compatible_facts_inserts_edge() {
    let Some(ctx) = ctx() else { return };
    // Build two nodes whose conc/prem facts are compatible.
    let mut sys = System::empty();
    let i = tamarin_term::lterm::LVar::new("i", tamarin_term::lterm::LSort::Node, 0);
    let j = tamarin_term::lterm::LVar::new("j", tamarin_term::lterm::LSort::Node, 0);
    let v = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 0);
    use tamarin_term::vterm::Lit;
    let tx: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v));
    // Node i conclusion: KD(x).
    let conc_kd = crate::fact::kd_fact(tx.clone());
    let ru_i: crate::rule::RuleACInst = crate::rule::Rule::new(
        crate::rule::RuleInfo::Intr(crate::rule::IntrRuleACInfo::IRecv),
        vec![],
        vec![conc_kd],
        vec![],
    );
    sys.add_node(i, ru_i);
    // Node j premise: KD(x).
    let prem_kd = crate::fact::kd_fact(tx);
    let ru_j: crate::rule::RuleACInst = crate::rule::Rule::new(
        crate::rule::RuleInfo::Intr(crate::rule::IntrRuleACInfo::ISend),
        vec![prem_kd],
        vec![],
        vec![],
    );
    sys.add_node(j, ru_j);
    let c = (i, crate::rule::ConcIdx(0));
    let p = (j, crate::rule::PremIdx(0));
    sys.add_goal(Goal::Chain(c, p));
    let mut r = Reduction::new(&ctx, sys);
    let out = crate::constraint::solver::goals::solve_goal(&mut r, &Goal::Chain(c, p))
        .expect("solver operation");
    // The facts are compatible, so there is one case.
    // `chain_direct_case_name` names that case from the message of the KD
    // conclusion.  HS `showLitName` spells the name `Var_<sort>_<name>` for
    // a variable with index 0.  The solver adds the edge, and marking the
    // chain goal solved deletes it (HS `markGoalAsSolved`).
    assert!(
        matches!(&out, GoalCases::LinearNamed(n) if n == "Var_msg_x"),
        "expected LinearNamed(\"Var_msg_x\"), got {:?}",
        out
    );
    assert_eq!(r.sys.edges.len(), 1);
    assert_eq!(r.sys.edges[0].src, c);
    assert_eq!(r.sys.edges[0].tgt, p);
    assert!(!r
        .sys
        .goals
        .iter()
        .any(|(g, _)| matches!(g, Goal::Chain(_, _))));
}

#[test]
fn insert_atom_action_creates_action_goal() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    use crate::atom::ProtoAtom;
    use tamarin_term::lterm::LSort;
    let action = ProtoAtom::Action(
        mkvar_ln("i", LSort::Node),
        crate::fact::proto_fact(
            crate::fact::Multiplicity::Linear,
            "Setup",
            vec![mkvar_ln("k", LSort::Msg)],
        ),
    );
    assert!(matches!(
        r.insert_atom(&action).expect("atom insertion"),
        SystemOutcome::Linear
    ));
    assert_eq!(r.sys.goals.len(), 1);
    assert!(matches!(&r.sys.goals[0].0, Goal::Action(_, fact)
            if fact.tag == crate::fact::FactTag::Proto(
                crate::fact::Multiplicity::Linear, "Setup", 1)));
}

/// HS `insertAtom` answers `Syntactic _ -> return ()` (Reduction.hs):
/// the sugar carries no constraint, so nothing about the system moves.
#[test]
fn insert_atom_ignores_a_syntactic_atom() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    let a = crate::atom::ProtoAtom::Syntactic(crate::atom::Unit2);
    assert!(matches!(
        r.insert_atom(&a).expect("atom insertion"),
        SystemOutcome::Linear
    ));
    assert!(r.sys.goals.is_empty());
    assert!(r.sys.less_atoms.is_empty());
    assert_eq!(r.sys.last_atom, None);
    assert!(r.sys.eq_store().subst.is_empty());
}

/// A `NameTag::Node` constant reaches the eq-store as itself.  It is the tag
/// Maude mints for a skolemised timepoint (algebra_session.rs).
#[test]
fn insert_atom_eq_keeps_the_node_name_tag() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    use tamarin_term::lterm::{LSort, Name, NameTag};
    let node_name: tamarin_term::lterm::LNTerm =
        tamarin_term::vterm::const_term(Name::new(NameTag::Node, "n1"));
    let a = crate::atom::ProtoAtom::EqE(mkvar_ln("i", LSort::Node), node_name.clone());
    assert!(matches!(
        r.insert_atom(&a).expect("atom insertion"),
        SystemOutcome::Linear
    ));
    let i = tamarin_term::lterm::LVar::new("i", LSort::Node, 0);
    assert_eq!(
        r.sys.eq_store().subst.image_of(&i),
        Some(&node_name),
        "the eq-store binds the timepoint to the Node-tagged name itself"
    );
}

#[test]
fn insert_atom_less_creates_less_atom() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    use crate::atom::ProtoAtom;
    use tamarin_term::lterm::LSort;
    let less = ProtoAtom::Less(mkvar_ln("i", LSort::Node), mkvar_ln("j", LSort::Node));
    assert!(matches!(
        r.insert_atom(&less).expect("atom insertion"),
        SystemOutcome::Linear
    ));
    assert_eq!(r.sys.less_atoms.len(), 1);
    // The order of the endpoints is the complete content of a `Less` atom.
    // The pretty-printer uses the reason tag to tell the user where the
    // ordering comes from.  Without these two assertions, a swapped pair or
    // a default reason also passes.
    let la = &r.sys.less_atoms[0];
    let node = |n: &str| tamarin_term::lterm::LVar::new(n, tamarin_term::lterm::LSort::Node, 0);
    assert_eq!((la.smaller, la.larger), (node("i"), node("j")));
    assert_eq!(la.reason, crate::constraint::constraints::Reason::Formula);
}

#[test]
fn insert_atom_last_sets_last_atom() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    use crate::atom::ProtoAtom;
    use tamarin_term::lterm::LSort;
    let last = ProtoAtom::Last(mkvar_ln("i", LSort::Node));
    assert!(matches!(
        r.insert_atom(&last).expect("atom insertion"),
        SystemOutcome::Linear
    ));
    assert_eq!(
        r.sys.last_atom,
        Some(tamarin_term::lterm::LVar::new(
            "i",
            tamarin_term::lterm::LSort::Node,
            0
        )),
        "`insertLast` stores the atom's own node id, not just some id"
    );
}

#[test]
fn solve_action_with_fresh_premise_adds_fresh_supplier() {
    let Some(base) = ctx() else { return };
    // Setup-like rule: [ Fr(~k) ] --[ Setup(~k) ]-> [ Out(~k) ]
    let v = tamarin_term::lterm::LVar::new("k", tamarin_term::lterm::LSort::Fresh, 0);
    use tamarin_term::vterm::Lit;
    let tk: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v));
    let prem = crate::fact::fresh_fact(tk.clone());
    let act = crate::fact::Fact::new(
        crate::fact::FactTag::Proto(crate::fact::Multiplicity::Linear, "Setup", 1),
        vec![tk.clone()],
    );
    let conc = crate::fact::out_fact(tk);
    let rule: crate::rule::ProtoRuleE = crate::rule::Rule::new(
        crate::rule::ProtoRuleEInfo::standard("Setup"),
        vec![prem],
        vec![conc],
        vec![act],
    );
    let open = crate::theory::OpenProtoRule::new(rule);
    let ctx2 = ProofContext::new(base.algebra.clone(), vec![open]);
    let mut r = Reduction::new(&ctx2, System::empty());

    // Goal: Setup(x) at fresh node i.
    let i = tamarin_term::lterm::LVar::new("i", tamarin_term::lterm::LSort::Node, 0);
    let v2 = tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, 1);
    let tx: tamarin_term::lterm::LNTerm = tamarin_term::term::Term::Lit(Lit::Var(v2));
    let fa = crate::fact::Fact::new(
        crate::fact::FactTag::Proto(crate::fact::Multiplicity::Linear, "Setup", 1),
        vec![tx],
    );
    let out = r.solve_action_goal(&i, &fa).expect("solver operation");
    // LinearNamed("Setup") with in-place mutation: 2 nodes (Setup
    // instance + Fresh supplier) and 1 edge in r.sys.
    assert!(
        matches!(&out, GoalCases::LinearNamed(n) if n == "Setup"),
        "expected LinearNamed(\"Setup\"), got {:?}",
        out
    );
    assert_eq!(
        r.sys.nodes.len(),
        2,
        "expected 2 nodes (Setup + Fresh supplier), got {}",
        r.sys.nodes.len()
    );
    assert_eq!(r.sys.edges.len(), 1, "expected 1 edge");
}

// =========================================================================
// Haskell-faithfulness invariants for case-naming.
//
// Mirrors Haskell's `casName` (Reduction.hs) which uses 1-INDEXED
// `case_<n>` for generic case labels.  Off-by-one here makes
// `distinguish` (ProofMethod.hs) disambiguate against the
// wrong sibling suffix and the proof skeleton drifts.
// =========================================================================

/// `default_case_name(i)` produces `case_<i+1>` — 1-INDEXED.
///
/// Mirrors Haskell's `casName` convention; an off-by-one here regresses
/// the `case split` cluster.  Disjunction-driven case
/// labels (`case_1`, `case_2`, ...) must match the Haskell printer
/// exactly or proof-skeleton diffs report spurious mismatches.
#[test]
fn default_case_name_is_one_indexed() {
    assert_eq!(default_case_name(0), "case_1");
    assert_eq!(default_case_name(1), "case_2");
    assert_eq!(default_case_name(9), "case_10");
    assert_eq!(
        default_case_name(99),
        "case_100",
        "three-digit suffix renders without padding"
    );
}

/// Build a `∀[].[Less #i #j].⊥` GGuarded value — the negated-
/// `Less`-of-node-ids idiom HS calls `markAsSolved`+decompose on
/// (Reduction.hs).
fn neg_less_node_universal(i_name: &str, j_name: &str) -> Guarded {
    use crate::atom::ProtoAtom;
    use crate::formula::{BLNTerm, Quantifier};
    use tamarin_term::lterm::{BVar, LSort, LVar};
    use tamarin_term::vterm::var_term;
    let mkvar = |n: &str| -> BLNTerm { var_term(BVar::Free(LVar::new(n, LSort::Node, 0))) };
    let guard = ProtoAtom::Less(mkvar(i_name), mkvar(j_name));
    Guarded::GGuarded {
        qua: Quantifier::All,
        vars: Vec::new().into(),
        guards: vec![guard].into(),
        body: std::sync::Arc::new(crate::guarded::gfalse()),
    }
}

/// HS-faithful `markAsSolved = when mark $ modM sSolvedFormulas
/// $ S.insert fm` (Reduction.hs).  Children of a Conj/Ex body
/// recurse via `insert' False`, so a negated-atom universal that
/// arrives transitively MUST NOT push into `solved_formulas`.
///
/// The four `solved_formulas.push` sites (Less-node-id, Eq-node-id,
/// Last, Subterm CR-rules) are gated on `mark`.
/// This test exercises the Less-node-id arm:
///   - `insert_formula_inner(_, mark=false)` must leave
///     `solved_formulas` untouched.
///   - `insert_formula_inner(_, mark=true)` (the top-level
///     `insert_formula` entrypoint) must push the formula.
///     Both calls produce the same decomposition (`#i = #j ∨ #j < #i`).
#[test]
fn insert_formula_negated_less_mark_false_does_not_push_solved() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    let g = neg_less_node_universal("i", "j");
    assert!(
        r.sys.solved_formulas.is_empty(),
        "precondition: solved_formulas starts empty"
    );
    // mark=false (the Conj/Ex-body-recursion case).
    assert!(matches!(
        r.insert_formula_inner(g.clone(), false)
            .expect("formula insertion"),
        SystemOutcome::Linear
    ));
    assert!(
        !crate::guarded::stores_contains(&r.sys.solved_formulas, &g),
        "mark=false MUST NOT push the negated-Less universal into \
             solved_formulas — HS `markAsSolved` is `when mark $ ...` \
             (Reduction.hs).  Pushing unconditionally inflates \
             sSolvedFormulas (Yubikey slightly_weaker_invariant: 3 vs 4)."
    );
    // The arm also really runs.  It decomposes the formula into
    // `#i = #j ∨ #j < #i`, which becomes a `Goal::Disj` with two
    // alternatives.  Without this check the negative assertion above also
    // passes when the CR-rule never runs.
    assert_disj_decomposition(&r);
}

/// The shared post-condition of the `∀[].[Less #i #j].⊥` CR-rule.  The rule
/// produces a `Goal::Disj` with two alternatives (`#i = #j ∨ #j < #i`).  It
/// also raises the change signal.  Neither result depends on the `mark`
/// flag.
fn assert_disj_decomposition(r: &Reduction<'_>) {
    assert_eq!(r.changed, ChangeIndicator::Changed);
    let disjs: Vec<usize> = r
        .sys
        .goals
        .iter()
        .filter_map(|(g, _)| match g {
            Goal::Disj(d) => Some(d.0.len()),
            _ => None,
        })
        .collect();
    assert_eq!(
        disjs,
        vec![2],
        "the negated-Less universal decomposes into exactly one \
         two-alternative disjunction goal (`#i = #j ∨ #j < #i`)"
    );
}

#[test]
fn insert_formula_negated_less_mark_true_pushes_solved() {
    let Some(ctx) = ctx() else { return };
    let mut r = Reduction::new(&ctx, System::empty());
    let g = neg_less_node_universal("i", "j");
    // mark=true (the top-level entrypoint).
    assert!(matches!(
        r.insert_formula_inner(g.clone(), true)
            .expect("formula insertion"),
        SystemOutcome::Linear
    ));
    assert!(
        crate::guarded::stores_contains(&r.sys.solved_formulas, &g),
        "mark=true (top-level `insert_formula`) MUST push the \
             negated-Less universal into solved_formulas — \
             HS `markAsSolved` fires (Reduction.hs)."
    );
    // `mark` controls only the push into solved_formulas.  The
    // decomposition is the same on both paths.
    assert_disj_decomposition(&r);
}

/// `first_occurrences` marks the first of each group of equal items, in
/// order, exactly like comparing each item with every earlier one, for
/// short lists (compared directly) and long ones (grouped by hash).
/// `SameHash` gives every item the same hash, so `==` alone decides: a
/// hash collision never merges different items.
#[test]
fn first_occurrences_keeps_the_first_of_each_equal_group() {
    #[derive(PartialEq)]
    struct SameHash(u32);
    impl std::hash::Hash for SameHash {
        fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
    }
    fn every_earlier<T: PartialEq>(items: &[T]) -> Vec<bool> {
        (0..items.len())
            .map(|i| !(0..i).any(|k| items[k] == items[i]))
            .collect()
    }
    for len in 0..100u32 {
        let values: Vec<u32> = (0..len).map(|i| (i * 7 + i / 3) % 23).collect();
        assert_eq!(
            first_occurrences(&values),
            every_earlier(&values),
            "len {len}"
        );
        let same: Vec<SameHash> = values.iter().map(|&v| SameHash(v)).collect();
        assert_eq!(first_occurrences(&same), every_earlier(&same), "len {len}");
    }
    assert_eq!(
        first_occurrences(&[3, 1, 3, 2, 1, 3]),
        [true, true, false, true, false, false]
    );

    let mut v: Vec<u32> = (0..60).map(|i| i % 25).collect();
    dedup_preserve_order(&mut v);
    assert_eq!(v, (0..25).collect::<Vec<_>>());
}

#[test]
fn node_collision_groups_follow_final_ids_and_keep_first_instances() {
    use crate::rule::{ProtoRuleACInstInfo, ProtoRuleName, Rule, RuleAttributes, RuleInfo};
    use tamarin_term::lterm::{LSort, LVar};
    let low = LVar::new("i", LSort::Node, 1);
    let high = LVar::new("i", LSort::Node, 2);
    let rule = |name| {
        Rule::new(
            RuleInfo::Proto(ProtoRuleACInstInfo {
                name: ProtoRuleName::Stand(name),
                attributes: RuleAttributes::empty(),
                loop_breakers: vec![],
            }),
            vec![],
            vec![],
            vec![],
        )
    };
    let grouped = group_node_rules(vec![
        (high, rule("high-first")),
        (low, rule("low-first")),
        (high, rule("high-second")),
        (low, rule("low-second")),
    ]);
    assert_eq!(
        grouped.nodes,
        [(low, rule("low-first")), (high, rule("high-first"))]
    );
    assert_eq!(
        grouped.equalities,
        [
            tamarin_term::rewriting::Equal {
                lhs: rule("low-first"),
                rhs: rule("low-second")
            },
            tamarin_term::rewriting::Equal {
                lhs: rule("high-first"),
                rhs: rule("high-second")
            },
        ]
    );
}

/// Tiny deterministic PRNG for the delta-substitution property tests.
struct DeltaLcg(u64);
impl DeltaLcg {
    fn range(&mut self, n: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
    fn var(&mut self) -> tamarin_term::lterm::LVar {
        tamarin_term::lterm::LVar::new("x", tamarin_term::lterm::LSort::Msg, self.range(8))
    }
    fn term(&mut self, depth: u32) -> tamarin_term::lterm::LNTerm {
        use tamarin_term::vterm::Lit;
        if depth == 0 || self.range(3) == 0 {
            tamarin_term::term::Term::Lit(Lit::Var(self.var()))
        } else {
            tamarin_term::builtin::pair(self.term(depth - 1), self.term(depth - 1))
        }
    }
    fn subst(&mut self) -> crate::tools::equation_store::LNSubst {
        let n = self.range(6);
        let pairs: Vec<_> = (0..n).map(|_| (self.var(), self.term(2))).collect();
        tamarin_term::subst::Subst::from_list(pairs)
    }
}

/// `subst_delta` keeps exactly the bindings of the new substitution that the
/// applied one lacks or binds differently, refuses when the applied one binds
/// a variable the new one does not, and on every term holding no variable
/// both bind to the same image rewrites exactly as the new substitution.
#[test]
fn subst_delta_rewrites_unshared_terms_as_the_whole_substitution() {
    use tamarin_term::apply::Apply;
    use tamarin_term::lterm::HasFrees;
    let mut r = DeltaLcg(0xD17A_0001);
    let (mut some, mut none, mut terms) = (0u64, 0u64, 0u64);
    for _ in 0..5000 {
        let applied = r.subst();
        let new = if r.range(2) == 0 {
            r.subst()
        } else {
            // Mostly an extension of `applied`, as between two passes.
            let mut pairs = applied.to_list();
            for _ in 0..r.range(3) {
                let v = r.var();
                if applied.image_of(&v).is_none() {
                    pairs.push((v, r.term(2)));
                }
            }
            tamarin_term::subst::Subst::from_list(pairs)
        };
        let Some(delta) = subst_delta(&applied, &new) else {
            none += 1;
            assert!(
                applied.dom().any(|v| new.image_of(v).is_none()),
                "refused although `new` binds every variable of `applied`"
            );
            continue;
        };
        some += 1;
        assert!(applied.dom().all(|v| new.image_of(v).is_some()));
        for (v, t) in new.iter() {
            let kept = applied.image_of(v) == Some(t);
            assert_eq!(delta.image_of(v), (!kept).then_some(t));
        }
        assert!(delta.dom().all(|v| new.image_of(v).is_some()));
        for _ in 0..8 {
            let t = r.term(3);
            let mut shared = false;
            t.for_each_free(&mut |v| {
                shared |= applied.image_of(v).is_some() && applied.image_of(v) == new.image_of(v)
            });
            if shared {
                continue;
            }
            terms += 1;
            assert_eq!(
                t.apply_changed(&delta),
                t.apply_changed(&new),
                "term {t:?}: applied {applied:?}, new {new:?}, delta {delta:?}"
            );
        }
    }
    assert!(some > 0 && none > 0 && terms > 0, "{some} {none} {terms}");
}

/// A pass that applies only the delta from the previous pass leaves exactly
/// the state the full pass leaves, across goal, node, edge, less-atom and
/// formula rewrites, `KU` re-insertions, and writes made between the passes.
#[test]
fn subst_system_delta_pass_equals_full_pass() {
    use crate::constraint::constraints::{Edge, Goal, LessAtom, Reason};
    use tamarin_term::lterm::{LSort, LVar};
    use tamarin_term::vterm::Lit;
    let Some(ctx) = ctx() else { return };
    let mut r = DeltaLcg(0xD17A_0002);
    let node = |k: u64| LVar::new("n", LSort::Node, 100 + k);
    let fact = |r: &mut DeltaLcg| {
        crate::fact::LNFact::new(
            crate::fact::FactTag::Proto(crate::fact::Multiplicity::Linear, "P", 2),
            vec![r.term(2), r.term(2)],
        )
    };
    let rule = |r: &mut DeltaLcg| crate::rule::Rule {
        info: crate::rule::RuleInfo::Proto(crate::rule::ProtoRuleACInstInfo {
            name: crate::rule::ProtoRuleName::Stand("R"),
            attributes: crate::rule::RuleAttributes::empty(),
            loop_breakers: Vec::new(),
        }),
        premises: vec![fact(r)],
        conclusions: vec![fact(r)],
        actions: vec![fact(r)],
        new_vars: vec![],
    };
    let eq = |r: &mut DeltaLcg| {
        let v = r.var();
        let mut t = r.term(2);
        // No occurs-check failure: the image avoids its variable.
        t = tamarin_term::subst::apply_vterm(
            &tamarin_term::subst::Subst::from_list([(v, r.term(0))]),
            t,
        );
        tamarin_term::rewriting::Equal {
            lhs: tamarin_term::term::Term::Lit(Lit::Var(v)),
            rhs: t,
        }
    };
    let mut deltas = 0;
    for _ in 0..60 {
        let mut red = Reduction::new(&ctx, System::empty());
        for k in 0..3 {
            red.sys.add_node(node(k), rule(&mut r));
            red.insert_goal(Goal::Action(node(k), crate::fact::ku_fact(r.term(2))));
            red.insert_goal(Goal::Action(node(k), fact(&mut r)));
            red.insert_less(LessAtom::new(node(k), node(k + 1), Reason::Formula));
            red.sys.add_edge(Edge {
                src: (node(k), crate::rule::ConcIdx(0)),
                tgt: (node(k + 1), crate::rule::PremIdx(0)),
            });
        }
        for _round in 0..3 {
            let e = eq(&mut r);
            if !matches!(
                red.solve_term_eqs(SplitStrategy::SplitNow, &[e])
                    .expect("solve"),
                SystemOutcome::Linear
            ) {
                break;
            }
            // Writes between passes: a goal over the system's own
            // (substituted) terms and one over a fresh variable.
            if let Some((Goal::Action(i, fa), _)) = red.sys.goals.first().cloned() {
                red.insert_goal(Goal::Action(i, crate::fact::ku_fact(fa.terms()[0].clone())));
            }
            let y = red.fresh_lvar("y", LSort::Msg);
            red.insert_goal(Goal::Action(
                node(0),
                crate::fact::ku_fact(tamarin_term::term::Term::Lit(Lit::Var(y))),
            ));
            let mut full = Reduction {
                ctx: red.ctx,
                sys: red.sys.clone(),
                fresh: red.fresh.clone(),
                changed: red.changed,
            };
            full.sys.subst_applied = None;
            deltas += usize::from(red.sys.subst_applied.is_some());
            red.subst_system().expect("delta pass");
            full.subst_system().expect("full pass");
            assert!(
                red.sys == full.sys,
                "delta {:?}\nfull {:?}",
                red.sys,
                full.sys
            );
            assert_eq!(red.fresh, full.fresh);
            assert_eq!(red.changed, full.changed);
            assert_eq!(
                red.sys.max_var_idx_cache.get(),
                full.sys.max_var_idx_cache.get()
            );
            assert_eq!(red.sys.node_max_cache.get(), full.sys.node_max_cache.get());
            assert_eq!(
                red.sys.subst_applied.is_some(),
                full.sys.subst_applied.is_some()
            );
        }
    }
    assert!(deltas > 0, "no pass took the delta path");
}

/// `node_ids_settled` holds only where a node-id round of `subst_system`
/// (rename every id, then group by id) gives back the nodes as they are, with
/// no collision: pseudo-random node lists (any order, repeated ids) under
/// substitutions binding node and message variables.
#[test]
fn node_ids_settled_only_where_the_round_changes_nothing() {
    use crate::rule::{ProtoRuleACInstInfo, ProtoRuleName, Rule, RuleAttributes, RuleInfo};
    use tamarin_term::lterm::{LSort, LVar};
    use tamarin_term::vterm::Lit;
    let names = ["r0", "r1", "r2", "r3", "r4", "r5"];
    let rule = |k: usize| {
        Rule::new(
            RuleInfo::Proto(ProtoRuleACInstInfo {
                name: ProtoRuleName::Stand(names[k]),
                attributes: RuleAttributes::empty(),
                loop_breakers: vec![],
            }),
            vec![],
            vec![],
            vec![],
        )
    };
    let node = |k: u64| LVar::new("i", LSort::Node, k);
    let mut r = DeltaLcg(0xD17A_0003);
    let (mut settled, mut unsettled) = (0, 0);
    for _ in 0..4000 {
        let mut nodes: Vec<(NodeId, RuleACInst)> = (0..r.range(6) as usize)
            .map(|k| (node(r.range(6)), rule(k)))
            .collect();
        if r.range(2) == 0 {
            nodes.sort_by_key(|(id, _)| *id);
        }
        let mut pairs = Vec::new();
        for _ in 0..r.range(3) {
            let v = node(r.range(8));
            let w = node(r.range(8));
            if v != w {
                pairs.push((v, tamarin_term::term::Term::Lit(Lit::Var(w))));
            }
        }
        for _ in 0..r.range(3) {
            pairs.push((r.var(), r.term(1)));
        }
        let subst = tamarin_term::subst::Subst::from_list(pairs);
        let no_disj = |_: &[Guarded]| None;
        let pass = crate::apply::SystemSubst::new(&subst, false, &no_disj);
        let renamed: Vec<_> = nodes
            .iter()
            .map(|(id, ru)| (id.apply(&pass), ru.clone()))
            .collect();
        let grouped = group_node_rules(renamed);
        let unchanged = grouped.nodes == nodes && grouped.equalities.is_empty();
        if node_ids_settled(&nodes, &subst) {
            settled += 1;
            assert!(unchanged, "settled but changed: {nodes:?} under {subst:?}");
        } else {
            unsettled += 1;
        }
    }
    assert!(settled > 0 && unsettled > 0, "{settled} {unsettled}");
}

/// `goal_rewrites` is the rewrite of every goal in stored order when one
/// goal changes, and `None` exactly when none does.
#[test]
fn goal_rewrites_is_each_goals_rewrite() {
    use crate::constraint::constraints::Goal;
    use tamarin_term::lterm::{LSort, LVar};
    let mut r = DeltaLcg(0xD17A_0004);
    let (mut some, mut none) = (0, 0);
    for _ in 0..3000 {
        let goals: Vec<(Goal, crate::constraint::system::GoalStatus)> = (0..r.range(6))
            .map(|_| {
                let node = LVar::new("i", LSort::Node, r.range(3));
                let goal = if r.range(2) == 0 {
                    Goal::Action(node, crate::fact::ku_fact(r.term(2)))
                } else {
                    Goal::Premise(
                        (node, crate::rule::PremIdx(0)),
                        crate::fact::ku_fact(r.term(1)),
                    )
                };
                (goal, Default::default())
            })
            .collect();
        let subst = r.subst();
        let no_disj = |_: &[Guarded]| None;
        let pass = crate::apply::SystemSubst::new(&subst, true, &no_disj);
        let each: Vec<Option<Goal>> = goals.iter().map(|(g, _)| g.apply_changed(&pass)).collect();
        match goal_rewrites(&goals, &pass) {
            Some(rewrites) => {
                some += 1;
                assert_eq!(rewrites, each);
                assert!(each.iter().any(Option::is_some));
            }
            None => {
                none += 1;
                assert!(each.iter().all(Option::is_none));
            }
        }
    }
    assert!(some > 0 && none > 0, "{some} {none}");
}

/// `rewrite_distinct_less_atoms` leaves the atoms (order and reasons) the
/// full rewrite-then-keep-first pass leaves, and reports a rewrite exactly
/// when that pass rewrites an atom: pseudo-random lists of atoms with
/// distinct pairs over six nodes, under substitutions binding node variables
/// to node variables (collapsing pairs onto each other and onto untouched
/// atoms) and message variables to terms.
#[test]
fn rewrite_distinct_less_atoms_is_the_full_less_pass() {
    use crate::constraint::constraints::{LessAtom, Reason};
    use tamarin_term::lterm::{LSort, LVar};
    use tamarin_term::vterm::Lit;
    let node = |k: u64| LVar::new("n", LSort::Node, k);
    let reasons = [Reason::Formula, Reason::Fresh, Reason::Adversary];
    let mut r = DeltaLcg(0xD17A_0005);
    let (mut rewritten, mut dropped, mut untouched) = (0, 0, 0);
    for _ in 0..4000 {
        let mut atoms: Vec<LessAtom> = Vec::new();
        for _ in 0..r.range(12) {
            let la = LessAtom::new(
                node(r.range(6)),
                node(r.range(6)),
                reasons[r.range(3) as usize],
            );
            if !atoms.contains(&la) {
                atoms.push(la);
            }
        }
        let mut pairs = Vec::new();
        for _ in 0..r.range(3) {
            let (v, w) = (node(r.range(7)), node(r.range(7)));
            if v != w && !pairs.iter().any(|(x, _)| *x == v) {
                pairs.push((v, tamarin_term::term::Term::Lit(Lit::Var(w))));
            }
        }
        for _ in 0..r.range(2) {
            pairs.push((r.var(), r.term(1)));
        }
        let subst = tamarin_term::subst::Subst::from_list(pairs);
        let no_disj = |_: &[Guarded]| None;
        let pass = crate::apply::SystemSubst::new(&subst, true, &no_disj);
        // The full pass.
        let mut full: Vec<LessAtom> = Vec::new();
        let mut full_changed = false;
        for la in &atoms {
            let la = match la.apply_changed(&pass) {
                Some(n) => {
                    full_changed = true;
                    n
                }
                None => la.clone(),
            };
            if !full.contains(&la) {
                full.push(la);
            }
        }
        let mut fast = atoms.clone();
        let changed = rewrite_distinct_less_atoms(&mut fast, &pass, &subst);
        assert_eq!(changed, full_changed);
        let triples = |v: &[LessAtom]| -> Vec<_> {
            v.iter()
                .map(|la| (la.smaller, la.larger, la.reason))
                .collect()
        };
        assert_eq!(triples(&fast), triples(&full), "{atoms:?} under {subst:?}");
        if !changed {
            untouched += 1;
        } else if full.len() < atoms.len() {
            dropped += 1;
        } else {
            rewritten += 1;
        }
    }
    assert!(
        rewritten > 0 && dropped > 0 && untouched > 0,
        "{rewritten} {dropped} {untouched}"
    );
}
