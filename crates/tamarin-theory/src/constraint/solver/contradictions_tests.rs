// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

use super::*;
use crate::constraint::constraints::{LessAtom, Reason};
use tamarin_term::lterm::{LSort, LVar};

fn n(name: &str) -> NodeId {
    LVar::new(name, LSort::Node, 0)
}

/// `cyclic` is the `Cyclic` contradiction check over the raw less-relation.
/// It reports a cycle only when the ordering edges close one.  The reflexive
/// case matters here.  `exploitUniqueMsgOrder` inserts `i < i` for a node that
/// both concludes `KD(m)` and carries `KU(m)`.  That self-edge is the only
/// thing that rules out such a case (see
/// `simplify_tests::exploit_unique_msg_order_inserts_the_reflexive_self_edge`).
#[test]
fn cyclic_sees_closed_orderings_only() {
    let ab = LessAtom::new(n("a"), n("b"), Reason::Fresh);
    let bc = LessAtom::new(n("b"), n("c"), Reason::Fresh);
    let ca = LessAtom::new(n("c"), n("a"), Reason::Fresh);
    let aa = LessAtom::new(n("a"), n("a"), Reason::NormalForm);
    for (label, atoms, want) in [
        ("no atoms", vec![], false),
        ("chain a<b<c", vec![ab.clone(), bc.clone()], false),
        ("closed a<b<c<a", vec![ab.clone(), bc, ca], true),
        ("reflexive a<a", vec![aa], true),
        ("single edge", vec![ab], false),
    ] {
        let relation = atoms
            .iter()
            .map(|atom| (atom.smaller, atom.larger))
            .collect();
        assert_eq!(tamarin_utils::dag::cyclic(&relation), want, "{label}");
    }
}

/// `nonInjectiveFactInstances` direct port: feed in a system with
/// an Init→Stop edge for an injective fact `Inj` and a Copy node
/// reachable from Init that also produces/consumes Inj with the
/// same first arg, then check we see exactly one
/// `NonInjectiveFactInstance(i, j, k)` triple.
#[test]
fn non_injective_fact_witness_emitted() {
    use crate::constraint::constraints::{Edge, LessAtom, Reason};
    use crate::constraint::system::System;
    use crate::fact::{Fact, FactTag, Multiplicity};
    use crate::rule::{
        ConcIdx, IntrRuleACInfo, PremIdx, ProtoRuleACInstInfo, ProtoRuleName, Rule, RuleACInst,
        RuleAttributes, RuleInfo,
    };
    use tamarin_term::algebra_session::AlgebraSession;
    use tamarin_term::builtin::msg_var;

    // Build the rule instances.
    let inj_tag = FactTag::Proto(Multiplicity::Linear, "Inj", 1);
    let inj_fact = Fact::new(inj_tag, vec![msg_var("x", 0)]);

    let init: RuleACInst = Rule::new(
        RuleInfo::<ProtoRuleACInstInfo, IntrRuleACInfo>::Proto(ProtoRuleACInstInfo {
            name: ProtoRuleName::Stand("Init"),
            attributes: RuleAttributes::empty(),
            loop_breakers: Vec::new(),
        }),
        vec![],
        vec![inj_fact.clone()],
        vec![],
    );
    let copy: RuleACInst = Rule::new(
        RuleInfo::<ProtoRuleACInstInfo, IntrRuleACInfo>::Proto(ProtoRuleACInstInfo {
            name: ProtoRuleName::Stand("Copy"),
            attributes: RuleAttributes::empty(),
            loop_breakers: Vec::new(),
        }),
        vec![inj_fact.clone()],
        vec![inj_fact.clone()],
        vec![],
    );
    let stop: RuleACInst = Rule::new(
        RuleInfo::<ProtoRuleACInstInfo, IntrRuleACInfo>::Proto(ProtoRuleACInstInfo {
            name: ProtoRuleName::Stand("Stop"),
            attributes: RuleAttributes::empty(),
            loop_breakers: Vec::new(),
        }),
        vec![inj_fact.clone()],
        vec![],
        vec![],
    );

    // Construct a system: i = #1 (Init) → k = #2 (Stop) directly,
    // with j = #3 (Copy) reachable from i and k from j.
    let i = n("1");
    let j = n("3");
    let k = n("2");
    let mut sys = System::empty();
    sys.add_node(i, init);
    sys.add_node(j, copy);
    sys.add_node(k, stop);
    // i → k edge (Inj fact).
    sys.add_edge(Edge {
        src: (i, ConcIdx(0)),
        tgt: (k, PremIdx(0)),
    });
    // i < j, j < k via less atoms.
    sys.add_less(LessAtom::new(i, j, Reason::Adversary));
    sys.add_less(LessAtom::new(j, k, Reason::Adversary));

    // Build the proof context that knows `Inj` is injective.
    let Some(mp) = tamarin_test_support::require_maude_path() else {
        return;
    };
    let h = AlgebraSession::start(&mp, tamarin_term::maude_sig::pair_maude_sig()).unwrap();
    let mut ctx = ProofContext::new(h, Vec::new());
    std::sync::Arc::get_mut(&mut ctx.shared)
        .expect("a fresh context uniquely owns its shared data")
        .injective_fact_insts = [(inj_tag, Vec::new())].into_iter().collect();

    let cs = contradictions(&ctx, &sys).unwrap();
    let injs: Vec<_> = cs
        .iter()
        .filter(|c| matches!(c, Contradiction::NonInjectiveFactInstance(_, _, _)))
        .collect();
    // The result is exactly the (i, j, k) witness triple, in HS's argument
    // order.  The renderer prints these three ids.  A witness in a different
    // order, or a duplicated witness, therefore changes the printed bytes.  A
    // check for "at least one" witness would let that through.
    assert_eq!(
        injs,
        vec![&Contradiction::NonInjectiveFactInstance(i, j, k)],
        "expected exactly the (Init, Copy, Stop) witness; got {:?}",
        cs
    );
}

/// The [`NfMemo`] must never change a verdict: every candidate answered
/// from the memo agrees with a fresh `nf_via_session`
/// call, including for builtin-AC-headed and user-`[AC]`-headed terms
/// (whose st-rule LHSes are matched over Maude).  The second pass
/// rebuilds every term from scratch, so the hits go through `Term`'s
/// content-based `Hash`/`Eq` rather than `Arc` identity.
#[test]
fn nf_memo_agrees_with_unmemoized_verdicts() {
    use tamarin_term::algebra_session::AlgebraSession;
    use tamarin_term::builtin::{fresh_var, hash, msg_var, mult, pair, xor};
    use tamarin_term::function_symbols::{AcFctSym, Constructability, NdcState, NoEqSym, Privacy};
    use tamarin_term::lterm::LNTerm;
    use tamarin_term::rewriting::RRule;
    use tamarin_term::term::f_app_acfct;

    let Some(mp) = tamarin_test_support::require_maude_path() else {
        return;
    };

    // csf26-ac CRxor's shape: `xorr/2 [AC]` with the two cancellation
    // equations, plus the builtin xor / multiset operators so
    // builtin-AC-headed subjects are legal in the emitted MSG module.
    let xorr = AcFctSym::new(
        b"xorr".to_vec(),
        Privacy::Public,
        Constructability::Constructor,
        NdcState::IsNdc,
    );
    let zeroo = NoEqSym::new(
        b"zeroo".to_vec(),
        0,
        Privacy::Public,
        Constructability::Constructor,
    );
    let mut sig = tamarin_term::maude_sig::pair_maude_sig();
    sig.enable_xor = true;
    sig.enable_mset = true;
    sig.st_ac_fun_syms.insert(xorr);
    sig.st_fun_syms.insert(zeroo);
    let (x, y) = (msg_var("x", 0), msg_var("y", 0));
    sig.st_rules.insert(
        tamarin_term::subterm_rule::rrule_to_ctxt_st_rule(&RRule::new(
            f_app_acfct(xorr, vec![x.clone(), x.clone()]),
            tamarin_term::term::f_app_no_eq(zeroo, vec![]),
        ))
        .expect("ground-RHS st rule"),
    );
    sig.st_rules.insert(
        tamarin_term::subterm_rule::rrule_to_ctxt_st_rule(&RRule::new(
            f_app_acfct(
                xorr,
                vec![f_app_acfct(xorr, vec![x.clone(), y.clone()]), x.clone()],
            ),
            y.clone(),
        ))
        .expect("subterm-RHS st rule"),
    );
    let sig = sig.refresh();
    let maude = AlgebraSession::start(&mp, sig.clone()).unwrap();

    // Rebuilt from scratch on each call: pass 2 gets fresh allocations.
    let candidates = || -> Vec<LNTerm> {
        let (k, na) = (fresh_var("k", 0), fresh_var("na", 0));
        let (x, y) = (msg_var("x", 0), msg_var("y", 0));
        vec![
            // user-AC-headed, reducible by `xorr(x, x) = zeroo`
            f_app_acfct(xorr, vec![k.clone(), k.clone()]),
            // user-AC-headed, reducible by the flattened second rule
            f_app_acfct(xorr, vec![k.clone(), k.clone(), y.clone()]),
            // user-AC-headed, irreducible
            f_app_acfct(xorr, vec![k.clone(), na.clone()]),
            // builtin-AC-headed
            xor(k.clone(), na.clone()),
            xor(x.clone(), x.clone()),
            mult(x.clone(), y.clone()),
            // NoEq-headed and bare literals
            pair(hash(x.clone()), na.clone()),
            hash(f_app_acfct(xorr, vec![k.clone(), k.clone()])),
            k,
            x,
        ]
    };

    let mut memo = NfMemo::default();
    let mut verdicts = Vec::new();
    for pass in 0..2 {
        for t in candidates() {
            let expected = tamarin_term::norm::nf_via_session(&sig, &maude, &t).unwrap();
            assert_eq!(
                nf_memoized(&sig, &maude, &mut memo, &t).unwrap(),
                expected,
                "pass {pass}: memoized verdict disagrees for {t:?}"
            );
            verdicts.push(expected);
        }
    }
    assert!(
        verdicts.contains(&true) && verdicts.contains(&false),
        "the candidate set must cover both NF and non-NF terms"
    );
    let distinct: BTreeSet<LNTerm> = candidates().into_iter().collect();
    assert_eq!(
        memo.len(),
        distinct.len(),
        "pass 2 must hit existing entries, not add new ones"
    );

    // The walk built on top of the memo agrees with a walk whose memo
    // is empty at every top-level term.
    let irreducible = &sig.irreducible_fun_syms_fast;
    let mut shared = NfMemo::default();
    for t in candidates() {
        let fresh = any_non_nf(&maude, &sig, irreducible, &mut NfMemo::default(), &t).unwrap();
        assert_eq!(
            any_non_nf(&maude, &sig, irreducible, &mut shared, &t).unwrap(),
            fresh,
            "shared-memo walk disagrees for {t:?}"
        );
    }
}

/// The point of `hasForbiddenConstrChain`: two `c_xor` instances linked
/// by an `Adversary` less-atom, the first's conclusion feeding the
/// second's premises, and BOTH carrying a (nearly-)trivial KU premise —
/// so the component accumulates two trivial instances and the check
/// fires.  Dropping either instance's triviality drops the verdict.
#[test]
fn forbidden_constr_chain_fires_on_two_trivial_xor_instances() {
    use crate::constraint::constraints::{LessAtom, Reason};
    use crate::constraint::system::System;
    use crate::fact::ku_fact;
    use crate::rule::{IntrRuleACInfo, ProtoRuleACInstInfo, Rule, RuleACInst, RuleInfo};
    use tamarin_term::builtin::{hash, msg_var, xor};
    use tamarin_term::function_symbols::{AcSym, FunSym};

    // `c_xor`-shaped construction rule: [KU(a), KU(b)] -> [KU(a⊕b)].
    let c_xor = |prems: Vec<crate::fact::LNFact>, conc: crate::fact::LNFact| -> RuleACInst {
        Rule::new(
            RuleInfo::<ProtoRuleACInstInfo, IntrRuleACInfo>::Intr(IntrRuleACInfo::ConstrRule {
                name: b"_xor".to_vec(),
                fun: FunSym::Ac(AcSym::Xor),
            }),
            prems,
            vec![conc],
            vec![],
        )
    };
    let (i, j) = (n("i"), n("j"));
    let build = |r1: RuleACInst, r2: RuleACInst| -> System {
        let mut sys = System::empty();
        sys.add_node(i, r1);
        sys.add_node(j, r2);
        sys.add_less(LessAtom::new(i, j, Reason::Adversary));
        sys
    };

    // Node i: KU(x), KU(y) -> KU(x⊕y).  `KU(x)` is trivial (msg var).
    // Node j: KU(x⊕y), KU(z) -> KU((x⊕y)⊕z).  `KU(x⊕y)` is nearly
    // trivial for Xor (the symbol applied to msg vars only).
    let (x, y, z) = (msg_var("x", 0), msg_var("y", 0), msg_var("z", 0));
    let xy = xor(x.clone(), y.clone());
    let both_trivial = build(
        c_xor(
            vec![ku_fact(x.clone()), ku_fact(y.clone())],
            ku_fact(xy.clone()),
        ),
        c_xor(
            vec![ku_fact(xy.clone()), ku_fact(z.clone())],
            ku_fact(xor(xy.clone(), z.clone())),
        ),
    );
    assert!(has_forbidden_constr_chain(
        &both_trivial,
        &std::cell::OnceCell::new()
    ));

    // Same linkage, but node i's premises are hashes rather than plain
    // msg vars, so only node j contributes a trivial instance: one is
    // not two, and the check stays silent.
    let (hx, hy) = (hash(x.clone()), hash(y.clone()));
    let hxhy = xor(hx.clone(), hy.clone());
    let one_trivial = build(
        c_xor(vec![ku_fact(hx), ku_fact(hy)], ku_fact(hxhy.clone())),
        c_xor(
            vec![ku_fact(hxhy.clone()), ku_fact(z.clone())],
            ku_fact(xor(hxhy, z)),
        ),
    );
    assert!(!has_forbidden_constr_chain(
        &one_trivial,
        &std::cell::OnceCell::new()
    ));
}

/// HS `substCreatesNonNormalTerms hnd sys fsubst subst`, computed afresh:
/// every term of `maybeNonNormalTerms` under `fsubst`, restricted, freshened
/// and asked about, with nothing shared between calls.
fn subst_creates_non_normal_terms_unshared(
    maude: &tamarin_term::algebra_session::AlgebraSession,
    sys: &System,
    fsubst: &crate::tools::equation_store::LNSubst,
    subst: &crate::tools::equation_store::LNSubstVFresh,
) -> bool {
    use tamarin_term::subst::apply_vterm;
    let sig = maude.maude_sig();
    maybe_non_normal_terms_nodes(&sys.nodes, &sig.irreducible_fun_syms_fast)
        .into_iter()
        .map(|t| apply_vterm(fsubst, t))
        .any(|t| {
            let tvars = tamarin_term::vterm::vars_vterm(&t);
            let free = subst.restrict(&tvars).fresh_to_free_avoiding_vars(&tvars);
            let t_prime = apply_vterm(&free, t.clone());
            t_prime != t
                && !tamarin_term::norm::is_normal_on_backend(&sig, maude, &t_prime).unwrap()
        })
}

/// A system whose node facts hold `fst(x)`, `<y, snd(z)>` and `h(<x, w>)`
/// under the pair signature, where `fst(<_, _>)` and `snd(<_, _>)` reduce.
fn pair_destructor_system() -> System {
    use crate::fact::{Fact, FactTag, Multiplicity};
    use crate::rule::{
        IntrRuleACInfo, ProtoRuleACInstInfo, ProtoRuleName, Rule, RuleAttributes, RuleInfo,
    };
    use tamarin_term::builtin::{fst, msg_var, pair, snd};
    let fact = |t| Fact::new(FactTag::Proto(Multiplicity::Linear, "F", 1), vec![t]);
    let info = RuleInfo::<ProtoRuleACInstInfo, IntrRuleACInfo>::Proto(ProtoRuleACInstInfo {
        name: ProtoRuleName::Stand("R"),
        attributes: RuleAttributes::empty(),
        loop_breakers: vec![],
    });
    let mut sys = System::empty();
    sys.add_node(
        n("1"),
        Rule::new(
            info,
            vec![fact(fst(msg_var("x", 0)))],
            vec![
                fact(pair(msg_var("y", 0), snd(msg_var("z", 0)))),
                fact(pair(msg_var("x", 0), msg_var("w", 0))),
            ],
            vec![],
        ),
    );
    sys
}

/// The shared checker — the walk shared between checkers, the per-snapshot
/// index, and the verdicts kept per term and restriction up to an
/// order-preserving renaming of its fresh indices — answers every probe as
/// the unshared definition does,
/// whatever the order of the probes and the free substitutions they come
/// with.
#[test]
fn subst_nf_checker_agrees_with_the_unshared_definition() {
    use crate::tools::equation_store::{LNSubst, LNSubstVFresh};
    use tamarin_term::algebra_session::AlgebraSession;
    use tamarin_term::builtin::{fresh_var, msg_var, pair};
    let Some(mp) = tamarin_test_support::require_maude_path() else {
        return;
    };
    let maude = AlgebraSession::start(&mp, tamarin_term::maude_sig::pair_maude_sig()).unwrap();
    let sys = pair_destructor_system();
    let v = |name: &str| LVar::new(name, LSort::Msg, 0);
    // Witness pairs at indices 5/6, the same shifted to 15/16, and a pair of
    // one variable (which a shift cannot equate with two).
    let pair_at = |i: u64, j: u64| pair(msg_var("a", i), msg_var("b", j));
    let probes: Vec<LNSubstVFresh> = vec![
        LNSubstVFresh::from_list([(v("x"), pair_at(5, 6))]),
        LNSubstVFresh::from_list([(v("x"), pair_at(15, 16))]),
        LNSubstVFresh::from_list([(v("x"), pair_at(5, 5))]),
        LNSubstVFresh::from_list([(v("x"), fresh_var("k", 3))]),
        LNSubstVFresh::from_list([(v("x"), fresh_var("k", 9))]),
        LNSubstVFresh::from_list([(v("z"), pair_at(2, 3))]),
        LNSubstVFresh::from_list([(v("z"), msg_var("c", 7)), (v("w"), pair_at(1, 2))]),
        LNSubstVFresh::from_list([(v("y"), pair_at(5, 6)), (v("w"), msg_var("c", 1))]),
        LNSubstVFresh::from_list([(v("u"), pair_at(5, 6))]),
        // The same up to an order-preserving renaming of the witnesses, and
        // with their order reversed.
        LNSubstVFresh::from_list([(v("x"), pair_at(5, 9))]),
        LNSubstVFresh::from_list([(v("x"), pair_at(9, 5))]),
        LNSubstVFresh::from_list([(v("z"), msg_var("c", 30)), (v("w"), pair_at(1, 20))]),
        LNSubstVFresh::from_list([(v("z"), msg_var("c", 1)), (v("w"), pair_at(2, 20))]),
    ];
    let fsubsts = [
        LNSubst::empty(),
        LNSubst::from_list([(v("z"), msg_var("u", 0))]),
        LNSubst::from_list([(v("y"), pair(msg_var("u", 0), msg_var("x", 0)))]),
    ];
    let first = SubstNfChecker::new(&maude, &sys);
    let second = SubstNfChecker::new(&maude, &sys);
    let mut verdicts = std::collections::BTreeSet::new();
    for round in 0..2 {
        for fsubst in fsubsts.iter().chain(fsubsts.iter().rev()) {
            for probe in probes.iter().chain(probes.iter().rev()) {
                let expected = subst_creates_non_normal_terms_unshared(&maude, &sys, fsubst, probe);
                for checker in [&first, &second] {
                    assert_eq!(
                        checker.check(fsubst, probe).unwrap(),
                        expected,
                        "round {round}: {fsubst:?} then {probe:?}"
                    );
                }
                verdicts.insert(expected);
            }
        }
    }
    assert_eq!(verdicts.len(), 2, "the probes must cover both verdicts");
    // Both checkers pinned the same snapshot and share its walk.
    assert!(std::sync::Arc::ptr_eq(
        first.base.get().unwrap(),
        second.base.get().unwrap()
    ));
}

/// A checker pinned to a changed node snapshot walks it again rather than
/// take the walk of the snapshot it replaced.
#[test]
fn subst_nf_checker_walks_a_changed_snapshot_again() {
    use crate::tools::equation_store::{LNSubst, LNSubstVFresh};
    use tamarin_term::algebra_session::AlgebraSession;
    use tamarin_term::builtin::{msg_var, pair};
    let Some(mp) = tamarin_test_support::require_maude_path() else {
        return;
    };
    let maude = AlgebraSession::start(&mp, tamarin_term::maude_sig::pair_maude_sig()).unwrap();
    let mut sys = pair_destructor_system();
    let probe = LNSubstVFresh::from_list([(
        LVar::new("x", LSort::Msg, 0),
        pair(msg_var("a", 5), msg_var("b", 6)),
    )]);
    let before = SubstNfChecker::new(&maude, &sys);
    assert!(before.check(&LNSubst::empty(), &probe).unwrap());
    drop(before);
    // Drop the node with `fst(x)`, keeping the allocation's sole owner.
    sys.nodes_mut().clear();
    let after = SubstNfChecker::new(&maude, &sys);
    assert!(!after.check(&LNSubst::empty(), &probe).unwrap());
    assert!(after.base.get().unwrap().is_empty());
}

/// Answers are kept by their inputs, not by the node snapshot: a checker on
/// another snapshot whose probes read the same terms takes them from the
/// memo, and every answer, kept or computed, is the unshared definition's.
#[test]
fn subst_nf_checker_memo_answers_across_snapshots() {
    use crate::fact::{Fact, FactTag, Multiplicity};
    use crate::rule::{
        IntrRuleACInfo, ProtoRuleACInstInfo, ProtoRuleName, Rule, RuleAttributes, RuleInfo,
    };
    use crate::tools::equation_store::{LNSubst, LNSubstVFresh};
    use tamarin_term::algebra_session::AlgebraSession;
    use tamarin_term::builtin::{fresh_var, fst, msg_var, pair};
    let Some(mp) = tamarin_test_support::require_maude_path() else {
        return;
    };
    let maude = AlgebraSession::start(&mp, tamarin_term::maude_sig::pair_maude_sig()).unwrap();
    let x = LVar::new("x", LSort::Msg, 0);
    let probes = [
        LNSubstVFresh::from_list([(x, pair(msg_var("a", 5), msg_var("b", 6)))]),
        LNSubstVFresh::from_list([(x, fresh_var("k", 3))]),
        LNSubstVFresh::from_list([(x, msg_var("c", 4))]),
    ];
    let fsubst = LNSubst::empty();
    let memo_len = || {
        CHECK_MEMO.with(|memo| {
            memo.borrow()
                .as_ref()
                .map_or(0, |m| m.current.len() + m.previous.len())
        })
    };
    let mut sys = pair_destructor_system();
    let first = SubstNfChecker::new(&maude, &sys);
    let mut verdicts = std::collections::BTreeSet::new();
    for probe in &probes {
        let expected = subst_creates_non_normal_terms_unshared(&maude, &sys, &fsubst, probe);
        assert_eq!(first.check(&fsubst, probe).unwrap(), expected, "{probe:?}");
        verdicts.insert(expected);
    }
    assert_eq!(verdicts.len(), 2, "the probes must cover both verdicts");
    drop(first);
    let kept = memo_len();
    assert!(kept >= probes.len());
    // A new snapshot: one more node, whose terms hold `fst(u)` but not `x`.
    let info = RuleInfo::<ProtoRuleACInstInfo, IntrRuleACInfo>::Proto(ProtoRuleACInstInfo {
        name: ProtoRuleName::Stand("S"),
        attributes: RuleAttributes::empty(),
        loop_breakers: vec![],
    });
    let fact = |t| Fact::new(FactTag::Proto(Multiplicity::Linear, "G", 1), vec![t]);
    sys.add_node(
        n("2"),
        Rule::new(info, vec![fact(fst(msg_var("u", 0)))], vec![], vec![]),
    );
    let second = SubstNfChecker::new(&maude, &sys);
    for probe in &probes {
        let expected = subst_creates_non_normal_terms_unshared(&maude, &sys, &fsubst, probe);
        assert_eq!(second.check(&fsubst, probe).unwrap(), expected, "{probe:?}");
    }
    assert_eq!(
        memo_len(),
        kept,
        "the probes of `x` are answered by the memo"
    );
    // A probe of `u` reads the new term and is computed.
    let probe = LNSubstVFresh::from_list([(
        LVar::new("u", LSort::Msg, 0),
        pair(msg_var("a", 5), msg_var("b", 6)),
    )]);
    assert!(second.check(&fsubst, &probe).unwrap());
    assert_eq!(memo_len(), kept + 1);
}

/// Restrictions whose images differ by an order-preserving renaming of their
/// variable indices are one key; a uniform shift builds the very same `t'`.
/// Any other difference keeps them apart.
#[test]
fn restriction_keys_equate_order_isomorphic_images() {
    use crate::tools::equation_store::LNSubstVFresh;
    use std::hash::BuildHasher;
    use tamarin_term::builtin::{fresh_var, hash, msg_var, pair};
    let x = LVar::new("x", LSort::Msg, 0);
    let y = LVar::new("y", LSort::Msg, 4);
    let t = pair(msg_var("x", 0), hash(msg_var("y", 4)));
    let tvars = tamarin_term::vterm::vars_vterm(&t);
    let key = |pairs: Vec<(LVar, tamarin_term::lterm::LNTerm)>| {
        Restriction::new(&LNSubstVFresh::from_list(pairs), &tvars)
    };
    let images = |i: u64, j: u64| {
        key(vec![
            (x, pair(msg_var("a", i), fresh_var("k", j))),
            (y, msg_var("a", j)),
        ])
    };
    let base = images(5, 7);
    let hasher = *tamarin_utils::FastMap::<(), ()>::default().hasher();
    // (label, key, same key, same `t'`)
    for (label, other, same, same_t_prime) in [
        ("shifted by 10", images(15, 17), true, true),
        ("shifted to 0", images(0, 2), true, true),
        ("different gap", images(5, 8), true, false),
        ("far apart", images(1, 1000), true, false),
        ("order reversed", images(7, 5), false, false),
        ("indices merged", images(5, 5), false, false),
        (
            "one image dropped",
            key(vec![(x, pair(msg_var("a", 5), fresh_var("k", 7)))]),
            false,
            false,
        ),
        (
            "different sort",
            key(vec![
                (x, pair(msg_var("a", 5), msg_var("k", 7))),
                (y, msg_var("a", 7)),
            ]),
            false,
            false,
        ),
        (
            "different name",
            key(vec![
                (x, pair(msg_var("b", 5), fresh_var("k", 7))),
                (y, msg_var("a", 7)),
            ]),
            false,
            false,
        ),
    ] {
        assert_eq!(base == other, same, "{label}");
        if same {
            assert_eq!(hasher.hash_one(&base), hasher.hash_one(&other), "{label}");
        }
        assert_eq!(
            base.t_prime(&t, &tvars) == other.t_prime(&t, &tvars),
            same_t_prime,
            "{label}"
        );
    }
}

/// A key equates restrictions whose `t'` are the same up to a renaming that
/// keeps every variable's name and sort and the order of all their indices,
/// so that every AC argument list keeps its order: random images over an AC
/// symbol, ranked alike, give `t'` of the same shape.
#[test]
fn equal_restriction_keys_build_order_isomorphic_t_primes() {
    use crate::tools::equation_store::LNSubstVFresh;
    use tamarin_term::builtin::{msg_var, pair};
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;
    let x = LVar::new("x", LSort::Msg, 0);
    let y = LVar::new("y", LSort::Msg, 3);
    let t = pair(msg_var("x", 0), msg_var("y", 3));
    let tvars = tamarin_term::vterm::vars_vterm(&t);
    let mul = |args: Vec<tamarin_term::lterm::LNTerm>| {
        tamarin_term::term::f_app_ac(tamarin_term::function_symbols::AcSym::Mult, args)
    };
    // The same shape with every variable index forgotten.
    fn shape(t: &tamarin_term::lterm::LNTerm, out: &mut Vec<String>) {
        match t {
            Term::Lit(Lit::Var(v)) => out.push(format!("{}:{:?}", v.name, v.sort)),
            Term::Lit(Lit::Con(c)) => out.push(format!("{c:?}")),
            Term::App(f, args) => {
                out.push(format!("{f:?}/{}", args.len()));
                for a in args.iter() {
                    shape(a, out);
                }
            }
        }
    }
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |n: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % n
    };
    for round in 0..300 {
        // Three witnesses at increasing random indices, twice.
        let draw = |next: &mut dyn FnMut(u64) -> u64| {
            let a = 10 + next(5);
            let b = a + 1 + next(50);
            let c = b + 1 + next(50);
            [a, b, c]
        };
        let (first, second) = (draw(&mut next), draw(&mut next));
        let names = ["p", "q", "p"];
        let picks: Vec<usize> = (0..4).map(|_| next(3) as usize).collect();
        let build = |idx: [u64; 3]| {
            let w = |k: usize| msg_var(names[k], idx[k]);
            vec![
                (x, mul(vec![w(picks[0]), w(picks[1])])),
                (y, pair(w(picks[2]), mul(vec![w(picks[3]), w(0)]))),
            ]
        };
        let (r1, r2) = (
            Restriction::new(&LNSubstVFresh::from_list(build(first)), &tvars),
            Restriction::new(&LNSubstVFresh::from_list(build(second)), &tvars),
        );
        assert!(r1 == r2, "round {round}");
        let (mut s1, mut s2) = (Vec::new(), Vec::new());
        shape(&r1.t_prime(&t, &tvars), &mut s1);
        shape(&r2.t_prime(&t, &tvars), &mut s2);
        assert_eq!(s1, s2, "round {round}");
    }
}

/// The walk by fact gives the full walk of every snapshot of a random run of
/// edits that add, drop, duplicate and rebuild nodes, sharing fact term
/// lists between snapshots and nodes, with and without `new_vars`.
#[test]
fn walk_by_fact_equals_the_full_walk() {
    use crate::fact::{Fact, FactTag, Multiplicity};
    use crate::rule::{
        IntrRuleACInfo, ProtoRuleACInstInfo, ProtoRuleName, Rule, RuleAttributes, RuleInfo,
    };
    use tamarin_term::builtin::{fst, msg_var, pair, snd};
    let sig = std::sync::Arc::new(tamarin_term::maude_sig::pair_maude_sig());
    let mut state = 0x2545_f491_4f6c_dd1du64;
    let mut next = move |n: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % n
    };
    fn term(next: &mut dyn FnMut(u64) -> u64, depth: u32) -> tamarin_term::lterm::LNTerm {
        let leaf =
            |next: &mut dyn FnMut(u64) -> u64| msg_var(["x", "y"][next(2) as usize], next(3));
        if depth == 0 {
            return leaf(next);
        }
        match next(4) {
            0 => leaf(next),
            1 => fst(term(next, depth - 1)),
            2 => snd(term(next, depth - 1)),
            _ => pair(term(next, depth - 1), term(next, depth - 1)),
        }
    }
    let fact = |next: &mut dyn FnMut(u64) -> u64| {
        let terms = (0..1 + next(2)).map(|_| term(next, 3)).collect();
        Fact::new(FactTag::Proto(Multiplicity::Linear, "F", 1), terms)
    };
    // Facts are drawn from a pool, so that lists are shared.
    let mut pool: Vec<Fact<tamarin_term::lterm::LNTerm>> =
        (0..12).map(|_| fact(&mut next)).collect();
    let rule = |next: &mut dyn FnMut(u64) -> u64, pool: &[Fact<tamarin_term::lterm::LNTerm>]| {
        let info = RuleInfo::<ProtoRuleACInstInfo, IntrRuleACInfo>::Proto(ProtoRuleACInstInfo {
            name: ProtoRuleName::Stand("R"),
            attributes: RuleAttributes::empty(),
            loop_breakers: vec![],
        });
        let mut draw = |n: u64| -> Vec<_> {
            (0..next(n))
                .map(|_| pool[next(pool.len() as u64) as usize].clone())
                .collect()
        };
        let (prems, concs, acts) = (draw(3), draw(3), draw(2));
        let mut rule = Rule::new(info, prems, concs, acts);
        if next(4) == 0 {
            rule.new_vars = vec![term(next, 2)];
        }
        rule
    };
    let mut nodes: Vec<(NodeId, crate::rule::RuleACInst)> = Vec::new();
    let mut ids = 0;
    for step in 0..400 {
        match next(6) {
            0 | 1 => {
                ids += 1;
                nodes.push((n(&format!("n{ids}")), rule(&mut next, &pool)));
            }
            2 if !nodes.is_empty() => {
                nodes.remove(next(nodes.len() as u64) as usize);
            }
            3 if !nodes.is_empty() => {
                let copy = nodes[next(nodes.len() as u64) as usize].1.clone();
                ids += 1;
                nodes.push((n(&format!("n{ids}")), copy));
            }
            4 => {
                // A new list in the pool, as substitution makes one.
                let i = next(pool.len() as u64) as usize;
                pool[i] = fact(&mut next);
            }
            _ => {}
        }
        assert_eq!(
            maybe_non_normal_terms_by_fact(&nodes, &sig),
            maybe_non_normal_terms_nodes(&nodes, &sig.irreducible_fun_syms_fast),
            "step {step}"
        );
    }
}

/// `NfFacts` remembers a term list by identity only: the list it was given
/// is known, an equal list built separately is not, and a change of
/// signature or backend forgets every list.  It holds what it remembers, so
/// a remembered address cannot come back as another list.
#[test]
fn nf_facts_know_only_the_lists_they_hold() {
    use std::sync::Arc;
    use tamarin_term::algebra_backend::AlgebraBackend;
    use tamarin_term::lterm::LNTerm;
    use tamarin_term::vterm::var_term;

    let terms = || -> Arc<[LNTerm]> { vec![var_term(LVar::new("x", LSort::Msg, 1))].into() };
    let sig = Arc::new(tamarin_term::maude_sig::pair_maude_sig());
    let other_sig = Arc::new(tamarin_term::maude_sig::pair_maude_sig());
    let mut cache = NfFacts::default();
    let a = terms();
    let b = terms();
    let c = cache.for_session(&sig, AlgebraBackend::Native);
    assert!(!c.knows(&a));
    c.remember(&a);
    assert!(c.knows(&a));
    assert!(c.knows(&a.clone()));
    assert!(!c.knows(&b), "an equal list built apart is checked again");
    assert_eq!(Arc::strong_count(&a), 2, "the cache holds the list");
    assert!(cache.for_session(&sig, AlgebraBackend::Native).knows(&a));
    assert!(!cache
        .for_session(&sig, AlgebraBackend::ProvedOnly)
        .knows(&a));
    let c = cache.for_session(&other_sig, AlgebraBackend::ProvedOnly);
    c.remember(&a);
    assert!(!cache
        .for_session(&sig, AlgebraBackend::ProvedOnly)
        .knows(&a));
    assert_eq!(Arc::strong_count(&a), 1, "a forgotten list is released");

    // Two generations: a full young generation becomes the old one, and the
    // previous old one is dropped.
    let lists: Vec<Arc<[LNTerm]>> = (0..2 * NfFacts::LIMIT + 1).map(|_| terms()).collect();
    let c = cache.for_session(&sig, AlgebraBackend::Native);
    for list in &lists {
        c.remember(list);
    }
    assert!(!c.knows(&lists[0]));
    assert_eq!(Arc::strong_count(&lists[0]), 1);
    assert!(c.knows(&lists[NfFacts::LIMIT]));
    assert!(c.knows(&lists[2 * NfFacts::LIMIT]));
}
