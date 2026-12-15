// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

use super::*;
use tamarin_term::lterm::LSort;
use tamarin_term::subst_vfresh::SubstVFresh;
use tamarin_test_support::require_maude_path;

fn fresh_subst() -> LNSubstVFresh {
    let v = LVar::new("x", LSort::Msg, 0);
    let t =
        tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(LVar::new("y", LSort::Msg, 0)));
    SubstVFresh::from_list(vec![(v, t)])
}

// A distinct subst per `idx`.  `add_disj`/`add_rule_variants` dedup
// identical substs (HS-faithful `S.fromList`, EquationStore.hs),
// so building a multi-element disjunction from repeated `fresh_subst()`
// collapses to a single element.  Tests that need a genuine N-element
// disjunction use distinct substs via this helper.
fn fresh_subst_n(idx: u64) -> LNSubstVFresh {
    let v = LVar::new("x", LSort::Msg, idx);
    let t = tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(LVar::new(
        "y",
        LSort::Msg,
        idx,
    )));
    SubstVFresh::from_list(vec![(v, t)])
}

#[test]
fn empty_store_is_consistent() {
    let s = EquationStore::empty();
    assert!(!s.is_false());
    assert!(s.splits().is_empty());
}

#[test]
fn singleton_and_factor_simplification_propagate_transport_failure() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let maude = tamarin_term::maude_proc::MaudeHandle::start(
        &path,
        tamarin_term::maude_sig::mset_maude_sig(),
    )
    .unwrap();
    let mut store = EquationStore::empty();
    store.add_disj(vec![LNSubstVFresh::empty()]);
    let union = |a, b| {
        tamarin_term::term::Term::App(
            tamarin_term::function_symbols::FunSym::Ac(
                tamarin_term::function_symbols::AcSym::Union,
            ),
            vec![
                tamarin_term::vterm::var_term(LVar::new(a, LSort::Msg, 0)),
                tamarin_term::vterm::var_term(LVar::new(b, LSort::Msg, 0)),
            ]
            .into(),
        )
    };
    let x = LVar::new("x", LSort::Msg, 0);
    store.subst = LNSubst::from_list(vec![(x, union("a", "b"))]);
    store.add_disj(vec![
        LNSubstVFresh::from_list(vec![(x, union("c", "d"))]),
        LNSubstVFresh::from_list(vec![(x, union("e", "f"))]),
    ]);
    let mut healthy = store.clone();
    assert!(healthy
        .foreach_disj(
            &maude,
            &mut Default::default(),
            "singleton",
            simp_singleton,
            None
        )
        .unwrap());
    let maude = tamarin_term::maude_proc::MaudeHandle::start(
        &path,
        tamarin_term::maude_sig::mset_maude_sig(),
    )
    .unwrap();
    maude.kill_subprocess();
    assert!(matches!(
        store.clone().foreach_disj(
            &maude,
            &mut Default::default(),
            "singleton",
            simp_singleton,
            None
        ),
        Err(AddEqsError::Maude(_))
    ));
}

#[test]
fn empty_disj_makes_store_false() {
    let mut s = EquationStore::empty();
    let id = s.add_disj(vec![]);
    assert_eq!(id, SplitId(0));
    assert!(s.is_false());
}

#[test]
fn add_disj_assigns_fresh_ids() {
    let mut s = EquationStore::empty();
    let id1 = s.add_disj(vec![fresh_subst()]);
    let id2 = s.add_disj(vec![fresh_subst_n(0), fresh_subst_n(1)]);
    assert_eq!(id1, SplitId(0));
    assert_eq!(id2, SplitId(1));
    assert!(!s.is_false());
    assert_eq!(s.split_size(id1), Some(1));
    assert_eq!(s.split_size(id2), Some(2));
    assert!(s.split_exists(id2));
}

#[test]
fn splits_sorted_by_size() {
    let mut s = EquationStore::empty();
    // Distinct substs, or `add_disj`'s dedup would collapse `big` to one
    // case and both disjunctions would tie on size.  `big` is added LAST,
    // so it heads `conj`: the assertions below fail unless `splits` really
    // reorders by size.
    let small = s.add_disj(vec![fresh_subst_n(0)]);
    let big = s.add_disj(vec![fresh_subst_n(1), fresh_subst_n(2), fresh_subst_n(3)]);
    assert_eq!(
        s.conj[0].split_id, big,
        "conj is insertion-ordered, big first"
    );
    let sorted = s.splits();
    assert_eq!(sorted[0], small);
    assert_eq!(sorted[1], big);
}

#[test]
fn perform_split_branches() {
    let mut s = EquationStore::empty();
    let id = s.add_disj(vec![fresh_subst_n(0), fresh_subst_n(1)]);
    let branches = s.perform_split(id).unwrap();
    assert_eq!(branches.len(), 2);
    // Each branch contains a single-case disjunction.
    for b in &branches {
        assert_eq!(b.conj.len(), 1);
        assert_eq!(b.conj[0].substs.len(), 1);
    }
}

#[test]
fn perform_split_unknown_id() {
    let s = EquationStore::empty();
    assert!(s.perform_split(SplitId(42)).is_none());
}

/// A subst mapping `x.k ↦ y.v` for each `(k, v)` pair.
fn subst_xy(pairs: &[(u64, u64)]) -> LNSubstVFresh {
    SubstVFresh::from_list(pairs.iter().map(|(k, v)| {
        (
            LVar::new("x", LSort::Msg, *k),
            tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(LVar::new(
                "y",
                LSort::Msg,
                *v,
            ))),
        )
    }))
}

// `ordered_substs` needs BOTH stages, applied in that order: the
// α-canonical `drop_name_hints` key decides whenever two keys differ,
// and the raw `Ord` (`S.toList`) order underneath breaks the ties the
// key leaves, because the key sort is stable.
#[test]
fn ordered_substs_applies_both_sort_stages() {
    // Canonical keys DIFFER here and disagree with raw `Ord`: raw
    // compares the `x` images first (y.2 < y.5), while the canonical key
    // ties on `x` (both renumber to _0) and compares the `x.1` images
    // (_0 < _1).
    let repeated = subst_xy(&[(0, 5), (1, 5)]); // canonical {x ↦ _0, x.1 ↦ _0}
    let distinct = subst_xy(&[(0, 2), (1, 7)]); // canonical {x ↦ _0, x.1 ↦ _1}
    assert!(distinct < repeated, "raw Ord puts `distinct` first");
    assert!(
        repeated.drop_name_hints() < distinct.drop_name_hints(),
        "canonical key puts `repeated` first"
    );
    for input in [
        vec![repeated.clone(), distinct.clone()],
        vec![distinct.clone(), repeated.clone()],
    ] {
        assert_eq!(
            ordered_substs(&input),
            vec![&repeated, &distinct],
            "canonical key must decide when the keys differ"
        );
    }

    // Canonical keys TIE (both {x ↦ _0}), so the raw order underneath is
    // what survives — and it is not the stored order.
    let hi = subst_xy(&[(0, 5)]);
    let lo = subst_xy(&[(0, 3)]);
    assert_eq!(hi.drop_name_hints(), lo.drop_name_hints());
    assert_eq!(ordered_substs(&[hi.clone(), lo.clone()]), vec![&lo, &hi]);
}

// The cases `perform_split` emits carry positional `split_case_i` labels,
// so their order is `ordered_substs`' order — the same helper
// `pretty_system::pp_disj` numbers a displayed disjunction with.
#[test]
fn perform_split_cases_follow_ordered_substs() {
    let substs = vec![subst_xy(&[(0, 5)]), subst_xy(&[(0, 3)])];
    let mut store = EquationStore::empty();
    // Pushed verbatim: `add_disj` would apply the raw `Ord` sort itself.
    store.conj.push(EqDisj {
        split_id: SplitId(0),
        substs: substs.clone(),
    });
    store.next_split = SplitId(1);
    let cases: Vec<LNSubstVFresh> = store
        .perform_split(SplitId(0))
        .expect("split exists")
        .into_iter()
        .map(|b| b.conj[0].substs[0].clone())
        .collect();
    let expected: Vec<LNSubstVFresh> = ordered_substs(&substs).into_iter().cloned().collect();
    assert_eq!(cases, expected);
    assert_ne!(cases, substs, "the stored order is not the case order");
}

#[test]
fn set_false_marks_store_false() {
    let s = EquationStore::empty().set_false();
    assert!(s.is_false());
}

#[test]
fn rule_variants_added_as_disjunction() {
    let mut store = EquationStore::empty();
    let id = store.add_rule_variants(vec![fresh_subst_n(0), fresh_subst_n(1)]);
    assert_eq!(id, SplitId(0));
    assert_eq!(store.split_size(id), Some(2));
}

#[test]
#[should_panic(expected = "addRuleVariants")]
fn rule_variants_rejects_overlapping_domain() {
    let mut store = EquationStore::empty();
    // Pre-populate the free subst with `x`.
    let v = LVar::new("x", LSort::Msg, 0);
    let t =
        tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(LVar::new("z", LSort::Msg, 0)));
    store.subst = LNSubst::from_list(vec![(v, t)]);
    // Variant subst also touches `x`.
    store.add_rule_variants(vec![fresh_subst()]);
}

#[test]
fn simp_empty_disj_makes_store_false() {
    let mut store = EquationStore::empty();
    // Add an empty disjunction.
    let _ = store.add_disj(vec![]);
    let changed = store.simp_empty_disj();
    assert!(changed);
    assert!(store.is_false());
}

/// `simp` runs its passes to a fixpoint. HS does the same with the `changed`
/// loop in `simp1`. A second run must therefore change nothing on a store that
/// the first run already settled. The settled store must also still hold the
/// disjunction. No pass may empty the store or make it false. A pass must not
/// treat a satisfiable singleton as a contradiction.
#[test]
fn simp_is_idempotent_on_a_consistent_store() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let maude = tamarin_term::maude_proc::MaudeHandle::start(
        &path,
        tamarin_term::maude_sig::pair_maude_sig(),
    )
    .unwrap();
    use tamarin_term::lterm::{Name, NameTag};
    let con = |n: &str| -> LNTerm {
        tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Con(Name::new(
            NameTag::Pub,
            n.to_string(),
        )))
    };
    let x = LVar::new("x", LSort::Msg, 0);
    let mut store = EquationStore::empty();
    let id = store.add_disj(vec![
        LNSubstVFresh::from_list(vec![(x, con("a"))]),
        LNSubstVFresh::from_list(vec![(x, con("b"))]),
    ]);
    let once = store
        .simp(&maude, &mut Default::default(), |_, _| Ok(false))
        .unwrap();
    assert!(!once.is_false());
    assert_eq!(once.split_size(id), Some(2), "the disjunction survives");
    let twice = once
        .clone()
        .simp(&maude, &mut Default::default(), |_, _| Ok(false))
        .unwrap();
    assert_eq!(twice, once, "simp must already be at its fixpoint");
}

#[test]
fn simp_abstract_name_factors_common_constant() {
    // Build a two-case disjunction where every subst maps `x → 'foo'` (pub
    // constant) while disagreeing on `y`. simp_abstract_name should hoist
    // the common `x` mapping into the free substitution and leave `y` alone.
    // The cases must differ, or `add_disj`'s dedup would collapse them to
    // one and the "common to every subst" condition would be vacuous.
    let Some(path) = require_maude_path() else {
        return;
    };
    let maude = tamarin_term::maude_proc::MaudeHandle::start(
        &path,
        tamarin_term::maude_sig::pair_maude_sig(),
    )
    .unwrap();
    use tamarin_term::lterm::{Name, NameTag};
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;
    let con = |n: &str| -> LNTerm { Term::Lit(Lit::Con(Name::new(NameTag::Pub, n.to_string()))) };
    let v = LVar::new("x", LSort::Msg, 0);
    let y = LVar::new("y", LSort::Msg, 0);
    let foo = con("foo");
    let s1 = LNSubstVFresh::from_list(vec![(v, foo.clone()), (y, con("a"))]);
    let s2 = LNSubstVFresh::from_list(vec![(v, foo.clone()), (y, con("b"))]);
    let mut store = EquationStore::empty();
    let id = store.add_disj(vec![s1, s2]);
    assert_eq!(store.split_size(id), Some(2), "both cases must survive");
    assert!(store
        .foreach_disj(
            &maude,
            &mut Default::default(),
            "abstractName",
            simp_abstract_name,
            None
        )
        .unwrap());
    // Free subst should now contain x → foo.
    let dom: Vec<&LVar> = store.subst.dom().collect();
    assert_eq!(dom, vec![&v]);
}

#[test]
fn add_eqs_xor_produces_disjunction() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let sig = tamarin_term::maude_sig::xor_maude_sig();
    let h = tamarin_term::maude_proc::MaudeHandle::start(&path, sig).expect("start");
    // x XOR a =? b XOR y has multiple AC unifiers.
    use tamarin_term::function_symbols::AcSym;
    use tamarin_term::term::{f_app_ac, Term};
    use tamarin_term::vterm::Lit;
    let v = |n: &str| LVar::new(n, LSort::Msg, 0);
    let lhs: LNTerm = f_app_ac(
        AcSym::Xor,
        vec![Term::Lit(Lit::Var(v("x"))), Term::Lit(Lit::Var(v("a")))],
    );
    let rhs: LNTerm = f_app_ac(
        AcSym::Xor,
        vec![Term::Lit(Lit::Var(v("b"))), Term::Lit(Lit::Var(v("y")))],
    );
    let mut store = EquationStore::empty();
    let split = store
        .add_eqs(&h, &[tamarin_term::rewriting::Equal { lhs, rhs }])
        .expect("add_eqs xor");
    // AC unification has many unifiers, so we should get a fresh disjunction.
    assert!(split.is_some(), "expected disjunction split");
    assert!(!store.is_false());
    assert!(!store.conj.is_empty());
}

/// `removePermutations` drops the substitutions of a disjunction that
/// only permute the images of the two given variables — here through the
/// `equalUpToRenaming` branch, whose swapped call fails on the pair-vs-var
/// shape and whose unswapped call matches.  Substitutions of a different
/// domain size are never permutations of each other and survive.
#[test]
fn remove_permutations_drops_renamed_variants() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let sig = tamarin_term::maude_sig::pair_maude_sig();
    let h = tamarin_term::maude_proc::MaudeHandle::start(&path, sig).expect("start");
    use tamarin_term::function_symbols::{pair_sym, FunSym};
    use tamarin_term::term::{f_app, Term};
    use tamarin_term::vterm::Lit;
    let msg = |n: &'static str, i: u64| LVar::new(n, LSort::Msg, i);
    let var = |n: &'static str, i: u64| -> LNTerm { Term::Lit(Lit::Var(msg(n, i))) };
    let pair = |t: LNTerm| f_app(FunSym::NoEq(pair_sym()), vec![t.clone(), t]);
    let v1 = msg("x", 1);
    let v2 = msg("x", 2);
    // `keep` and `renamed` are equal up to a renaming of their msg-var
    // images; `wider` binds a third variable.
    let keep = SubstVFresh::from_list(vec![(v1, pair(var("y", 1))), (v2, var("y", 2))]);
    let renamed = SubstVFresh::from_list(vec![(v1, pair(var("z", 3))), (v2, var("z", 4))]);
    let wider = SubstVFresh::from_list(vec![
        (v1, pair(var("y", 1))),
        (v2, var("y", 2)),
        (msg("w", 5), var("y", 6)),
    ]);
    let mut store = EquationStore::empty();
    let id = store.add_disj(vec![keep.clone(), renamed, wider.clone()]);
    let store = store
        .remove_permutations(&h, id, &v1, &v2)
        .expect("remove_permutations");
    let kept = &store
        .conj
        .iter()
        .find(|d| d.split_id == id)
        .expect("split survives")
        .substs;
    assert_eq!(kept, &vec![keep, wider]);
}

// =========================================================================
// Haskell-faithfulness invariants for `add_eqs`: the eq-store's
// orientation choices.
// =========================================================================

/// `add_eqs` for AC-free, same-sort var-var input orients the resulting
/// subst with the LARGER index as the key (HS `unifyRaw`, Unification.hs),
/// and binds it straight to the other variable: no Maude witness `~mw`
/// appears on either side.
///
/// Downstream `restrict stableVars` relies on this: stable pattern vars
/// (small idx) stay on the value side, so they are filtered out (they are
/// never keys in HS's subst), and fresh-node uniqueness never buckets
/// nodes by a shared witness.
#[test]
fn add_eqs_ac_free_var_var_uses_haskell_orientation() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let sig = tamarin_term::maude_sig::pair_maude_sig();
    let h = tamarin_term::maude_proc::MaudeHandle::start(&path, sig).expect("start");

    let t1 = LVar::new("t", LSort::Msg, 1);
    let e10 = LVar::new("e", LSort::Msg, 10);
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;
    let lt1: LNTerm = Term::Lit(Lit::Var(t1));
    let le10: LNTerm = Term::Lit(Lit::Var(e10));

    let mut store = EquationStore::empty();
    let split = store
        .add_eqs(
            &h,
            &[tamarin_term::rewriting::Equal {
                lhs: lt1.clone(),
                rhs: le10,
            }],
        )
        .expect("add_eqs");
    assert!(split.is_none(), "var-var unification produces a single mgu");
    assert!(!store.is_false());
    assert_eq!(store.subst.to_list(), vec![(e10, lt1)]);
}

/// `add_eqs` is idempotent for an already-implied equation.
///
/// If the eq-store already has `x → 1`, calling `add_eqs([x = 1])`
/// must NOT introduce new bindings or witnesses or contradictions:
/// `add_eqs_inner` applies `self.subst` to its inputs first.
#[test]
fn add_eqs_idempotent_for_already_implied_eq() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let sig = tamarin_term::maude_sig::pair_maude_sig();
    let h = tamarin_term::maude_proc::MaudeHandle::start(&path, sig).expect("start");
    let x = LVar::new("x", LSort::Msg, 0);
    let y = LVar::new("y", LSort::Msg, 5);
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;
    let tx: LNTerm = Term::Lit(Lit::Var(x));
    let ty: LNTerm = Term::Lit(Lit::Var(y));
    let mut store = EquationStore::empty();
    let _ = store
        .add_eqs(
            &h,
            &[tamarin_term::rewriting::Equal {
                lhs: tx.clone(),
                rhs: ty.clone(),
            }],
        )
        .expect("first add_eqs");
    let dom_before: Vec<LVar> = store.subst.dom().copied().collect();

    // Repeat — should be a no-op.
    let _ = store
        .add_eqs(&h, &[tamarin_term::rewriting::Equal { lhs: tx, rhs: ty }])
        .expect("second add_eqs");
    let dom_after: Vec<LVar> = store.subst.dom().copied().collect();
    assert_eq!(
        dom_before, dom_after,
        "Repeated add_eqs of an already-implied equation must \
                    not change the subst domain."
    );
    assert!(
        !store.is_false(),
        "Repeating an equation must not produce a contradiction."
    );
}

/// `add_eqs` with an unsatisfiable input marks the store false.
///
/// Constructor mismatch (pair vs pk) is unsatisfiable in non-AC.
/// Our `add_eqs_inner` should set the store to false, not panic or
/// silently succeed.
#[test]
fn add_eqs_unsatisfiable_sets_store_false() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let sig = tamarin_term::maude_sig::pair_maude_sig();
    let h = tamarin_term::maude_proc::MaudeHandle::start(&path, sig).expect("start");
    use tamarin_term::builtin::{msg_var, pair, pk};
    let lhs: LNTerm = pair(msg_var("a", 1), msg_var("b", 2));
    let rhs: LNTerm = pk(msg_var("c", 3));
    let mut store = EquationStore::empty();
    let _ = store.add_eqs(&h, &[tamarin_term::rewriting::Equal { lhs, rhs }]);
    assert!(
        store.is_false(),
        "constructor mismatch must set store to false"
    );
}

// =============================================================================
// HasFrees instances
// =============================================================================

use tamarin_term::lterm::{frees_list, HasFrees};

/// A variable named `n` distinguished by its index, so `Ord` follows the index
/// (LTerm.hs) and a walk order is readable off the indices alone.
fn hf_var(n: &str, idx: u64) -> LVar {
    LVar::new(n, LSort::Msg, idx)
}

fn hf_term(n: &str, idx: u64) -> LNTerm {
    tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(hf_var(n, idx)))
}

/// A one-entry fresh-range substitution `x.dom ~> y.range`.
fn hf_subst(dom: u64, range: u64) -> LNSubstVFresh {
    SubstVFresh::from_list(vec![(hf_var("x", dom), hf_term("y", range))])
}

/// Add 100 to the index of every variable the map reaches.  The rename is
/// injective, so a field the map leaves alone keeps its own indices.
fn hf_shifted<T: HasFrees>(t: T) -> T {
    t.map_free(&mut |v: LVar| LVar::new(v.name, v.sort, v.idx + 100))
}

/// A disjunction whose substitutions are stored in the reverse of their `Ord`
/// order, so the walk order tells the two apart.
fn hf_disj() -> EqDisj {
    EqDisj {
        split_id: SplitId(5),
        substs: vec![hf_subst(2, 8), hf_subst(1, 7)],
    }
}

/// The disjunction walks its substitutions in ascending `Ord` order, the
/// `S.toList` of HS's `S.Set LNSubstVFresh` (LTerm.hs), and each of
/// them exposes its domain keys alone (SubstVFresh.hs).
#[test]
fn eq_disj_walks_its_substitution_domains_in_ord_order() {
    assert_eq!(
        frees_list(&hf_disj()),
        vec![hf_var("x", 1), hf_var("x", 2)],
        "sorted, and no range variable"
    );
}

/// An arbitrary map rebuilds the substitution set in ascending order, while
/// preserving ranges and the split id.
#[test]
fn eq_disj_map_rebuilds_set_order_and_keeps_ranges_and_split_id() {
    let mapped = hf_shifted(hf_disj());
    assert_eq!(mapped.split_id, SplitId(5));
    assert_eq!(
        mapped
            .substs
            .iter()
            .map(|s| s.to_list())
            .collect::<Vec<_>>(),
        vec![
            vec![(hf_var("x", 101), hf_term("y", 7))],
            vec![(hf_var("x", 102), hf_term("y", 8))],
        ]
    );
}

#[test]
fn eq_disj_arbitrary_map_deduplicates_collapsed_substitutions() {
    let mapped = EqDisj {
        split_id: SplitId(5),
        substs: vec![hf_subst(1, 7), hf_subst(2, 7)],
    }
    .map_free(&mut |_| hf_var("x", 0));
    assert_eq!(mapped.substs, vec![hf_subst(0, 7)]);
}

/// `instance HasFrees EqStore` (EquationStore.hs): the free
/// substitution — each entry's key before its value — then the conjunction in
/// list order.  `next_split` holds no variable.
#[test]
fn eq_store_walks_the_substitution_then_the_conjunction() {
    let store = EquationStore {
        subst: LNSubst::from_list(vec![(hf_var("a", 1), hf_term("b", 2))]),
        conj: vec![EqDisj {
            split_id: SplitId(9),
            substs: vec![hf_subst(3, 4)],
        }],
        next_split: SplitId(11),
    };
    assert_eq!(
        frees_list(&store),
        vec![hf_var("a", 1), hf_var("b", 2), hf_var("x", 3)]
    );

    let mapped = hf_shifted(store);
    assert_eq!(
        mapped.subst.to_list(),
        vec![(hf_var("a", 101), hf_term("b", 102))]
    );
    assert_eq!(mapped.conj[0].split_id, SplitId(9));
    assert_eq!(
        mapped.conj[0].substs[0].to_list(),
        vec![(hf_var("x", 103), hf_term("y", 4))]
    );
    assert_eq!(mapped.next_split, SplitId(11));
}

/// The pairwise-scan `simp_minimize` that the `BTreeSet` dedup replaced,
/// kept verbatim as the reference the current implementation must match.
fn simp_minimize_pairwise<F: Fn(&LNSubstVFresh) -> bool>(
    store: &mut EquationStore,
    is_contr: F,
) -> bool {
    let mut changed = false;
    let empty = LNSubstVFresh::empty();
    for d in store.conj.iter_mut() {
        let mut has_dup = false;
        for (i, s) in d.substs.iter().enumerate() {
            if d.substs[..i].iter().any(|x| x == s) {
                has_dup = true;
                break;
            }
        }
        let needs_work = has_dup || d.substs.iter().any(|s| s == &empty || is_contr(s));
        if !needs_work {
            continue;
        }
        let mut seen: Vec<LNSubstVFresh> = Vec::new();
        for s in &d.substs {
            if !seen.iter().any(|x| x == s) {
                seen.push(s.clone());
            }
        }
        let original_len = d.substs.len();
        let reduce_to_empty = seen.iter().any(|s| s == &empty || is_contr(s));
        if reduce_to_empty {
            if seen.iter().any(|s| s == &empty) {
                seen = vec![empty.clone()];
            } else {
                seen.retain(|s| !is_contr(s));
            }
        }
        if seen.len() != original_len || seen != d.substs {
            d.substs = seen;
            changed = true;
        }
    }
    changed
}

fn assert_simp_minimize_matches_pairwise(substs_per_disj: Vec<Vec<LNSubstVFresh>>) {
    // Substs 2 and 5 of the `fresh_subst_n` pool are the contradictory ones.
    let is_contr = |s: &LNSubstVFresh| *s == fresh_subst_n(2) || *s == fresh_subst_n(5);
    let mut store = EquationStore::empty();
    // Push the disjs directly: `add_disj` would sort and dedup them.
    for (i, substs) in substs_per_disj.into_iter().enumerate() {
        store.conj.push(EqDisj {
            split_id: SplitId(i as i64),
            substs,
        });
    }
    let mut expected = store.clone();
    let expected_changed = simp_minimize_pairwise(&mut expected, is_contr);
    let changed = store.simp_minimize(|s| Ok::<_, ()>(is_contr(s))).unwrap();
    assert_eq!(changed, expected_changed);
    assert_eq!(store.conj.len(), expected.conj.len());
    for (d, e) in store.conj.iter().zip(&expected.conj) {
        assert_eq!(d.split_id, e.split_id);
        assert_eq!(d.substs, e.substs);
    }
}

#[test]
fn simp_minimize_matches_pairwise_dedup() {
    let s = fresh_subst_n;
    let empty = LNSubstVFresh::empty;
    // No duplicate, empty or contradictory subst: untouched, unsorted order kept.
    assert_simp_minimize_matches_pairwise(vec![vec![s(4), s(1), s(3)]]);
    // Sorted, as `simp_with_fresh_avoiding` passes it: untouched, or only
    // the contradictory subst dropped.
    assert_simp_minimize_matches_pairwise(vec![vec![s(0), s(1), s(3)]]);
    assert_simp_minimize_matches_pairwise(vec![vec![s(0), s(2), s(3)]]);
    // Duplicates: first occurrences kept, in input order.
    assert_simp_minimize_matches_pairwise(vec![vec![s(4), s(1), s(4), s(3), s(1), s(1)]]);
    // Empty subst present: the disj collapses to it.
    assert_simp_minimize_matches_pairwise(vec![vec![s(3), empty(), s(3), empty()]]);
    // Contradictory substs are dropped, with and without duplicates.
    assert_simp_minimize_matches_pairwise(vec![vec![s(2), s(1), s(5), s(0)]]);
    assert_simp_minimize_matches_pairwise(vec![vec![s(5), s(1), s(5), s(1), s(2)]]);
    // All contradictory: the disj becomes empty.
    assert_simp_minimize_matches_pairwise(vec![vec![s(2), s(5), s(2)]]);
    // Empty and contradictory together.
    assert_simp_minimize_matches_pairwise(vec![vec![s(2), empty(), s(0)]]);
    // Several disjs, only some of which change; and an empty disj.
    assert_simp_minimize_matches_pairwise(vec![
        vec![s(0), s(1)],
        vec![s(3), s(3)],
        vec![],
        vec![s(1), s(0)],
    ]);

    // Pseudo-random stores over a small pool, so duplicates, empties and
    // contradictory substs occur in every combination.
    let pool: Vec<LNSubstVFresh> = (0..7).map(s).chain([empty()]).collect();
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = |bound: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % bound
    };
    for _ in 0..500 {
        let disjs = (0..1 + next(3))
            .map(|_| {
                (0..next(9))
                    .map(|_| pool[next(pool.len() as u64) as usize].clone())
                    .collect()
            })
            .collect();
        assert_simp_minimize_matches_pairwise(disjs);
    }
}

/// `simpAbstractFun` (EquationStore.hs) errors when `List`, the only
/// non-AC operator whose arity can vary, appears at different arities; it
/// never truncates.
#[test]
#[should_panic(expected = "simpAbstract: impossible")]
fn abstract_fun_rejects_a_list_arity_mismatch() {
    let x = LVar::new("x", LSort::Msg, 0);
    let a = || tamarin_term::vterm::var_term(LVar::new("a", LSort::Msg, 1));
    let list = |n: usize| {
        tamarin_term::term::Term::App(
            tamarin_term::function_symbols::FunSym::List,
            (0..n).map(|_| a()).collect::<Vec<_>>().into(),
        )
    };
    let substs = [
        LNSubstVFresh::from_list(vec![(x, list(2))]),
        LNSubstVFresh::from_list(vec![(x, list(3))]),
    ];
    let _ = simp_abstract_fun(
        &mut Default::default(),
        &LNSubst::empty(),
        &substs,
        &mut BTreeMap::new(),
    );
}

/// With a trace, `removePermutations` records for a drop up to renaming
/// the matcher its test found, in the dropped substitution's own names
/// (certificate export): here `z.3 -> y.1`, `z.4 -> y.2`.
#[test]
fn remove_permutations_traces_the_renaming() {
    // `require_maude_path` fails the test when no maude is found, unless
    // TAM_ALLOW_NO_MAUDE=1 accepts the skip; say so then.
    let Some(path) = require_maude_path() else {
        eprintln!("SKIPPED: no maude found (TAM_ALLOW_NO_MAUDE=1)");
        return;
    };
    let sig = tamarin_term::maude_sig::pair_maude_sig();
    let h = tamarin_term::maude_proc::MaudeHandle::start(&path, sig).expect("start");
    use tamarin_term::function_symbols::{pair_sym, FunSym};
    use tamarin_term::term::{f_app, Term};
    use tamarin_term::vterm::Lit;
    let msg = |n: &'static str, i: u64| LVar::new(n, LSort::Msg, i);
    let var = |n: &'static str, i: u64| -> LNTerm { Term::Lit(Lit::Var(msg(n, i))) };
    let pair = |t: LNTerm| f_app(FunSym::NoEq(pair_sym()), vec![t.clone(), t]);
    let v1 = msg("x", 1);
    let v2 = msg("x", 2);
    let keep = SubstVFresh::from_list(vec![(v1, pair(var("y", 1))), (v2, var("y", 2))]);
    let renamed = SubstVFresh::from_list(vec![(v1, pair(var("z", 3))), (v2, var("z", 4))]);
    let mut store = EquationStore::empty();
    let id = store.add_disj(vec![keep.clone(), renamed.clone()]);
    let mut trace = Vec::new();
    store
        .remove_permutations_traced(&h, id, &v1, &v2, Some(&mut trace))
        .expect("remove_permutations");
    assert_eq!(trace.len(), 1);
    let drop = &trace[0];
    assert_eq!(
        (&drop.dropped, &drop.of, drop.by),
        (&renamed, &keep, "upToRenaming")
    );
    let mut got = drop.renaming.clone().expect("a matcher");
    got.sort();
    assert_eq!(
        got,
        vec![(msg("z", 3), var("y", 1)), (msg("z", 4), var("y", 2))]
    );
}

/// Certificate export: the singleton pass lists the variables it draws for
/// the fresh variables of the substitution it folds (`freshToFree`), and a
/// pass that draws nothing lists none.
#[test]
fn simp_trace_lists_the_variables_a_pass_draws() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let maude = tamarin_term::maude_proc::MaudeHandle::start(
        &path,
        tamarin_term::maude_sig::pair_maude_sig(),
    )
    .expect("start");
    let mut store = EquationStore::empty();
    // `y.7` in two bindings, so that `removeRenamings` leaves them
    store.add_disj(vec![subst_xy(&[(0, 7), (1, 7)])]);
    let mut fresh = FastFreshState::seeded(20);
    let mut trace = Vec::new();
    let store = store
        .simp_traced(&maude, &mut fresh, |_, _| Ok(false), Some(&mut trace))
        .expect("simp");
    let step = trace
        .iter()
        .find(|s| s.rule == "singleton")
        .expect("the singleton is folded");
    let image = store
        .subst
        .image_of(&LVar::new("x", LSort::Msg, 0))
        .expect("x is bound");
    let mut drawn = Vec::new();
    image.for_each_free(&mut |v: &LVar| drawn.push(*v));
    assert_eq!(step.new, drawn, "the variable of the fold is new");
    // the local variable of the alternative and the new variable it became
    assert_eq!(step.locals, vec![(LVar::new("y", LSort::Msg, 7), drawn[0])]);
    assert!(drawn.iter().all(|v| v.idx >= 20), "drawn from the counter");
    assert!(trace
        .iter()
        .filter(|s| s.rule != "singleton")
        .all(|s| s.new.is_empty()));
}

/// `locals` of a singleton fold whose renaming re-sorts the arguments of an
/// AC symbol: the renaming is the one `freshToFree` applied, so renaming the
/// alternative with it gives the factor.
#[test]
fn singleton_locals_are_the_renaming_of_the_fold_under_ac() {
    use tamarin_term::function_symbols::AcSym;
    use tamarin_term::subst::apply_vterm;
    use tamarin_term::term::{f_app_ac, Term};
    use tamarin_term::vterm::Lit;
    let v = |n: &'static str, i: u64| Term::Lit(Lit::Var(LVar::new(n, LSort::Msg, i)));
    // `b.1 < a.2` in the term order, and the renamed `a`, `b` the other way
    let alt = LNSubstVFresh::from_list(vec![(
        LVar::new("x", LSort::Msg, 0),
        f_app_ac(AcSym::Union, vec![v("a", 2), v("b", 1), v("c", 3)]),
    )]);
    let mut fresh = FastFreshState::seeded(20);
    let mut locals = BTreeMap::new();
    let (factor, _) = simp_singleton(
        &mut fresh,
        &LNSubst::empty(),
        std::slice::from_ref(&alt),
        &mut locals,
    )
    .unwrap();
    assert_eq!(locals.len(), 3);
    let renaming = LNSubst::from_list(
        locals
            .iter()
            .map(|(l, n)| (*l, Term::Lit(Lit::Var(*n))))
            .collect::<Vec<_>>(),
    );
    for (dom, t) in alt.iter() {
        assert_eq!(
            apply_vterm(&renaming, t.clone()),
            *factor.image_of(dom).unwrap()
        );
    }
    assert!(locals.iter().all(|(_, n)| n.idx >= 20));
}

#[test]
fn minimizing_records_the_first_contradiction_without_rechecking() {
    use std::cell::Cell;
    let mut d = [EqDisj {
        split_id: SplitId(0),
        substs: (0..4).map(fresh_subst_n).collect(),
    }];
    let calls = Cell::new(0);
    let mut log = Vec::new();
    let bad = d[0].substs[1].clone();
    assert!(minimize_disjs(
        &mut d,
        |s| {
            calls.set(calls.get() + 1);
            Ok::<_, ()>(s == &bad)
        },
        Some(&mut log)
    )
    .unwrap());
    assert_eq!(calls.get(), 4);
    assert_eq!(log[0].from, [0, 2, 3]);
    assert_eq!(log[0].dropped[0].subst.as_ref(), Some(&bad));
}

// =========================================================================
// Recording for the certificate changes nothing: the operations give the
// same store (and fresh counter) with and without a trace.
// =========================================================================

fn pub_con(n: &str) -> LNTerm {
    use tamarin_term::lterm::{Name, NameTag};
    tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Con(Name::new(
        NameTag::Pub,
        n.to_string(),
    )))
}

fn var_of(v: LVar) -> LNTerm {
    tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(v))
}

/// A store on which every pass of `simp` fires: a singleton, a common
/// constant, a common application, a renaming, a contradictory
/// substitution (to `c`) and a duplicate by renaming of witnesses.
fn store_for_every_pass() -> EquationStore {
    use tamarin_term::builtin::pair;
    let msg = |n: &str, i: u64| LVar::new(n, LSort::Msg, i);
    let (x, y, z, u, w) = (
        msg("x", 0),
        msg("y", 0),
        msg("z", 0),
        msg("u", 0),
        msg("w", 0),
    );
    let s = |m: Vec<(LVar, LNTerm)>| LNSubstVFresh::from_list(m);
    let mut store = EquationStore::empty();
    store.add_disj(vec![s(vec![(x, pub_con("a"))])]);
    store.add_disj(vec![
        s(vec![(y, pub_con("foo")), (z, pub_con("a"))]),
        s(vec![(y, pub_con("foo")), (z, pub_con("b"))]),
    ]);
    store.add_disj(vec![
        s(vec![(u, pair(var_of(msg("p", 7)), pub_con("a")))]),
        s(vec![(u, pair(var_of(msg("q", 8)), pub_con("b")))]),
    ]);
    store.add_disj(vec![
        s(vec![(w, var_of(msg("r", 9))), (msg("v", 0), pub_con("a"))]),
        s(vec![(w, pub_con("c")), (msg("v", 0), pub_con("b"))]),
        s(vec![(w, pub_con("d"))]),
    ]);
    store
}

#[test]
fn simp_gives_the_same_store_with_and_without_a_trace() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let maude = tamarin_term::maude_proc::MaudeHandle::start(
        &path,
        tamarin_term::maude_sig::pair_maude_sig(),
    )
    .unwrap();
    let c = pub_con("c");
    // a substitution that binds a variable to `c` contradicts
    let is_contr = |_: &LNSubst, s: &LNSubstVFresh| Ok(s.range().any(|t| *t == c));
    let store = store_for_every_pass();
    let mut fresh = FastFreshState::default();
    let plain = store.clone().simp(&maude, &mut fresh, is_contr).unwrap();
    let mut traced_fresh = FastFreshState::default();
    let mut trace = Vec::new();
    let traced = store
        .clone()
        .simp_traced(&maude, &mut traced_fresh, is_contr, Some(&mut trace))
        .unwrap();
    assert_ne!(plain, store, "the passes change the store");
    let fired: BTreeSet<&str> = trace.iter().map(|t| t.rule).collect();
    assert!(fired.len() > 2, "several passes fire: {fired:?}");
    assert_eq!(traced, plain);
    assert_eq!(traced_fresh, fresh);
}

#[test]
fn add_eqs_gives_the_same_store_with_and_without_a_record() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let h = tamarin_term::maude_proc::MaudeHandle::start(
        &path,
        tamarin_term::maude_sig::xor_maude_sig(),
    )
    .unwrap();
    use tamarin_term::function_symbols::AcSym;
    use tamarin_term::term::f_app_ac;
    let v = |n: &str| var_of(LVar::new(n, LSort::Msg, 0));
    let mut base = store_for_every_pass();
    base.subst = LNSubst::from_list([(LVar::new("b", LSort::Msg, 0), pub_con("k"))]);
    let eqs = [tamarin_term::rewriting::Equal {
        lhs: f_app_ac(AcSym::Xor, vec![v("x"), v("a")]),
        rhs: f_app_ac(AcSym::Xor, vec![v("b"), v("y")]),
    }];
    let mut plain = base.clone();
    let plain_split = plain.add_eqs(&h, &eqs).unwrap();
    let mut traced = base.clone();
    let (mut trace, mut record) = (Vec::new(), EquationTrace::default());
    let traced_split = traced
        .add_eqs_recording(&h, &eqs, Some(&mut trace), Some(&mut record))
        .unwrap();
    assert!(plain_split.is_some(), "a disjunction of unifiers");
    assert!(!record.posed.is_empty());
    assert_eq!(traced_split, plain_split);
    assert_eq!(traced, plain);
}

#[test]
fn remove_permutations_gives_the_same_store_with_and_without_a_trace() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let h = tamarin_term::maude_proc::MaudeHandle::start(
        &path,
        tamarin_term::maude_sig::pair_maude_sig(),
    )
    .unwrap();
    use tamarin_term::builtin::pair;
    let msg = |n: &'static str, i: u64| LVar::new(n, LSort::Msg, i);
    let (v1, v2) = (msg("x", 1), msg("x", 2));
    let twice = |t: LNTerm| pair(t.clone(), t);
    let keep = LNSubstVFresh::from_list(vec![
        (v1, twice(var_of(msg("y", 1)))),
        (v2, var_of(msg("y", 2))),
    ]);
    let renamed = LNSubstVFresh::from_list(vec![
        (v1, twice(var_of(msg("z", 3)))),
        (v2, var_of(msg("z", 4))),
    ]);
    let swapped = LNSubstVFresh::from_list(vec![
        (v1, var_of(msg("y", 2))),
        (v2, twice(var_of(msg("y", 1)))),
    ]);
    let mut store = EquationStore::empty();
    let id = store.add_disj(vec![keep, renamed, swapped]);
    let plain = store.clone().remove_permutations(&h, id, &v1, &v2).unwrap();
    let mut trace = Vec::new();
    let traced = store
        .clone()
        .remove_permutations_traced(&h, id, &v1, &v2, Some(&mut trace))
        .unwrap();
    assert!(!trace.is_empty(), "a permutation is dropped");
    assert_eq!(traced, plain);
}

/// The `unreachable!` of `sort_disj_substs_traced`: every operation of the
/// store leaves its disjunctions sorted, or records the firing that left
/// one out of order; a store built against that invariant reaches it.
#[test]
#[should_panic(expected = "is out of order with no step of its own")]
fn a_disjunction_out_of_order_without_a_step_is_an_error_when_tracing() {
    let x = LVar::new("x", LSort::Msg, 0);
    let mut store = EquationStore::empty();
    store.add_disj(vec![
        LNSubstVFresh::from_list(vec![(x, pub_con("a"))]),
        LNSubstVFresh::from_list(vec![(x, pub_con("b"))]),
    ]);
    store.conj[0].substs.reverse();
    let mut plain = store.clone();
    plain.sort_disj_substs();
    assert!(
        plain.conj[0].substs.is_sorted(),
        "without a trace it is sorted"
    );
    store.sort_disj_substs_traced(Some(&mut Vec::new()), 0);
}
