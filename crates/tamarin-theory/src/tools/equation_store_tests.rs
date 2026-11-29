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
        .simp_singleton_avoiding(&mut |n| maude.reserve_idxs(n), Some(&maude))
        .unwrap());
    let maude = tamarin_term::maude_proc::MaudeHandle::start(
        &path,
        tamarin_term::maude_sig::mset_maude_sig(),
    )
    .unwrap();
    maude.kill_subprocess();
    assert!(matches!(
        store
            .clone()
            .simp_singleton_avoiding(&mut |n| maude.reserve_idxs(n), Some(&maude)),
        Err(AddEqsError::Maude(_))
    ));
    assert!(matches!(
        store.apply_factor_or_compose(&LNSubst::empty(), Some(&maude)),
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
    let id = store
        .add_rule_variants(vec![fresh_subst_n(0), fresh_subst_n(1)])
        .expect("add_rule_variants");
    assert_eq!(id, SplitId(0));
    assert_eq!(store.split_size(id), Some(2));
}

#[test]
fn rule_variants_rejects_overlapping_domain() {
    let mut store = EquationStore::empty();
    // Pre-populate the free subst with `x`.
    let v = LVar::new("x", LSort::Msg, 0);
    let t =
        tamarin_term::term::Term::Lit(tamarin_term::vterm::Lit::Var(LVar::new("z", LSort::Msg, 0)));
    store.subst = LNSubst::from_list(vec![(v, t)]);
    // Variant subst also touches `x`.
    let res = store.add_rule_variants(vec![fresh_subst()]);
    assert!(res.is_err());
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
    let mut store = EquationStore::empty();
    let id = store.add_disj(vec![fresh_subst()]);
    let once = store.simp(|_, _| false);
    assert!(!once.is_false());
    assert_eq!(once.split_size(id), Some(1), "the disjunction survives");
    let twice = once.clone().simp(|_, _| false);
    assert_eq!(twice, once, "simp must already be at its fixpoint");
}

#[test]
fn simp_abstract_name_factors_common_constant() {
    // Build a two-case disjunction where every subst maps `x → 'foo'` (pub
    // constant) while disagreeing on `y`. simp_abstract_name should hoist
    // the common `x` mapping into the free substitution and leave `y` alone.
    // The cases must differ, or `add_disj`'s dedup would collapse them to
    // one and the "common to every subst" condition would be vacuous.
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
    assert!(store.simp_abstract_name());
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

// -------------------------------------------------------------------------
// `remove_permutations` against the pairwise procedure it replaced.
// -------------------------------------------------------------------------

/// A small deterministic generator (xorshift64) for the comparisons below.
struct PermRng(u64);

impl PermRng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

/// The signature of the comparisons: xor (AC), `em` (C), `pmult` and
/// `pair` (free), and the zero-arity `one`.
fn perm_test_sig() -> tamarin_term::maude_sig::MaudeSig {
    use tamarin_term::maude_sig::{bp_maude_sig, pair_maude_sig, xor_maude_sig};
    xor_maude_sig()
        .merge(bp_maude_sig())
        .merge(pair_maude_sig())
}

/// The backends this build can start, each in a session of its own.
fn perm_test_handles(path: &str) -> Vec<tamarin_term::maude_proc::MaudeHandle> {
    use tamarin_term::algebra_backend::AlgebraBackend;
    [
        AlgebraBackend::Maude,
        AlgebraBackend::Native,
        AlgebraBackend::ProvedOnly,
    ]
    .into_iter()
    .filter(|backend| backend.validate().is_ok())
    .map(|backend| {
        tamarin_term::maude_proc::MaudeHandle::start_with_backend(path, perm_test_sig(), backend)
            .expect("start")
    })
    .collect()
}

/// A random term over the test signature whose variables are `vars` and
/// whose names are a few public and fresh constants. The arguments of an
/// xor are distinct and none is an xor.
fn perm_test_term(rng: &mut PermRng, vars: &[LVar], depth: usize) -> LNTerm {
    use tamarin_term::function_symbols::{one_sym, pair_sym, pmult_sym, AcSym, CSym, FunSym};
    use tamarin_term::lterm::{fresh_term, pub_term};
    use tamarin_term::term::{f_app, f_app_ac, f_app_c};
    use tamarin_term::vterm::var_term;
    let leaf = |rng: &mut PermRng| -> LNTerm {
        match rng.below(8) {
            0 => pub_term("a"),
            1 => pub_term("b"),
            2 => fresh_term("n"),
            3 => f_app(FunSym::NoEq(one_sym()), vec![]),
            _ => var_term(vars[rng.below(vars.len())]),
        }
    };
    if depth == 0 || rng.below(3) == 0 {
        return leaf(rng);
    }
    match rng.below(6) {
        0 => f_app(
            FunSym::NoEq(pair_sym()),
            vec![
                perm_test_term(rng, vars, depth - 1),
                perm_test_term(rng, vars, depth - 1),
            ],
        ),
        1 => f_app(
            FunSym::NoEq(pmult_sym()),
            vec![
                perm_test_term(rng, vars, depth - 1),
                perm_test_term(rng, vars, depth - 1),
            ],
        ),
        2 => f_app_c(
            CSym::EMap,
            vec![
                perm_test_term(rng, vars, depth - 1),
                perm_test_term(rng, vars, depth - 1),
            ],
        ),
        _ => {
            let mut args: Vec<LNTerm> = Vec::new();
            for _ in 0..2 + rng.below(3) {
                let arg = perm_test_term(rng, vars, depth - 1);
                let nested = matches!(&arg, tamarin_term::term::Term::App(FunSym::Ac(_), _));
                if !nested && !args.contains(&arg) {
                    args.push(arg);
                }
            }
            match args.len() {
                0 => return leaf(rng),
                1 => return args.pop().expect("one argument"),
                _ => {}
            }
            f_app_ac(AcSym::Xor, args)
        }
    }
}

/// `t` with some of its subterms replaced by pattern variables, so that the
/// result matches `t`, and the same variable sometimes used twice, so that
/// it may not.
fn perm_test_generalise(rng: &mut PermRng, t: &LNTerm, next: &mut u64) -> LNTerm {
    use tamarin_term::term::{f_app, Term};
    use tamarin_term::vterm::var_term;
    if rng.below(4) == 0 {
        let idx = if rng.below(5) == 0 && *next > 100 {
            *next - 1
        } else {
            *next += 1;
            *next
        };
        return var_term(LVar::new("p", LSort::Msg, idx));
    }
    match t {
        Term::Lit(_) => t.clone(),
        Term::App(f, args) => f_app(
            *f,
            args.iter()
                .map(|a| perm_test_generalise(rng, a, next))
                .collect(),
        ),
    }
}

/// The verdict of `may_match` never contradicts the matcher: when it says
/// no matcher exists, the backend finds none. Patterns come both from
/// generalising the subject (mostly matching) and from fresh draws (mostly
/// not), and the test counts that both verdicts occur.
#[test]
fn may_match_rejects_only_pairs_the_matcher_rejects() {
    let Some(path) = require_maude_path() else {
        return;
    };
    use tamarin_term::rewriting::Equal;
    let subject_vars: Vec<LVar> = (0..3).map(|i| LVar::new("s", LSort::Msg, i)).collect();
    let pattern_vars: Vec<LVar> = (100..104).map(|i| LVar::new("p", LSort::Msg, i)).collect();
    for h in perm_test_handles(&path) {
        let mut rng = PermRng(0x9e37_79b9_7f4a_7c15);
        let (mut rejected, mut matched) = (0, 0);
        for round in 0..2000 {
            let subject = perm_test_term(&mut rng, &subject_vars, 3);
            let pattern = if round % 2 == 0 {
                let mut next = 100;
                perm_test_generalise(&mut rng, &subject, &mut next)
            } else {
                perm_test_term(&mut rng, &pattern_vars, 3)
            };
            let exists = h
                .has_match_eqs(&[Equal {
                    lhs: subject.clone(),
                    rhs: pattern.clone(),
                }])
                .expect("match");
            if !may_match(&pattern, &subject) {
                rejected += 1;
                assert!(
                    !exists,
                    "may_match rejected a pattern that matches: {pattern:?} <=? {subject:?}"
                );
            }
            matched += usize::from(exists);
        }
        assert!(rejected > 250 && matched > 250, "{rejected} {matched}");
    }
}

/// `removePermutations` as it was before the per-substitution precomputing,
/// the `may_match` filter and the session memo: every pair goes through
/// both `equalUpToRenaming` calls.
fn reference_remove_permutations(
    maude: &tamarin_term::maude_proc::MaudeHandle,
    substs: &[LNSubstVFresh],
    v1: &LVar,
    v2: &LVar,
) -> Vec<LNSubstVFresh> {
    use tamarin_term::lterm::rename_avoiding_ignoring;
    use tamarin_term::subst::apply_vterm;
    use tamarin_term::term::{f_app_list, Term};
    use tamarin_term::vterm::var_term;

    let is_perm = |s1: &LNSubstVFresh, s2: &LNSubstVFresh| -> bool {
        if s1.len() != s2.len() {
            return false;
        }
        let others_shared = s1
            .iter()
            .all(|(x, t)| x == v1 || x == v2 || s2.image_of(x).is_some_and(|u| u == t));
        if others_shared && s1.image_of(v1) == s2.image_of(v2) && s1.image_of(v2) == s2.image_of(v1)
        {
            return true;
        }
        let fixing1 = subst_fixing(s1.range());
        let subst1_fixed: Vec<(LVar, LNTerm)> = s1
            .to_list()
            .into_iter()
            .map(|(v, t)| (v, apply_vterm(&fixing1, t)))
            .collect();
        let subst1_permuted: Vec<(LVar, LNTerm)> =
            LNSubstVFresh::from_list(subst1_fixed.iter().map(|(v, t)| {
                let key = if v == v1 {
                    *v2
                } else if v == v2 {
                    *v1
                } else {
                    *v
                };
                (key, t.clone())
            }))
            .to_list();
        let avoid_ctx: LNTerm = f_app_list(
            [var_term(*v1), var_term(*v2)]
                .into_iter()
                .chain(subst1_fixed.iter().map(|(v, _)| var_term(*v)))
                .chain(subst1_fixed.iter().map(|(_, t)| t.clone()))
                .collect(),
        );
        let fixing2 = subst_fixing(s2.range());
        let keys2: Vec<LVar> = s2.dom().copied().collect();
        let packed2: LNTerm = f_app_list(
            s2.range()
                .map(|t| apply_vterm(&fixing2, t.clone()))
                .collect(),
        );
        let renamed2 = match rename_avoiding_ignoring(packed2, &avoid_ctx, &keys2) {
            Term::App(tamarin_term::function_symbols::FunSym::List, args) => args.to_vec(),
            other => vec![other],
        };
        equal_subst_up_to_renaming(maude, &subst1_permuted, &renamed2).expect("match")
            || equal_subst_up_to_renaming(maude, &subst1_fixed, &renamed2).expect("match")
    };

    let mut rest: Vec<LNSubstVFresh> = substs.to_vec();
    rest.sort();
    rest.dedup();
    let mut kept: Vec<LNSubstVFresh> = Vec::new();
    while !rest.is_empty() {
        let s = rest.remove(0);
        kept.retain(|x| !is_perm(&s, x));
        rest.retain(|x| !is_perm(&s, x));
        kept.push(s);
    }
    kept.sort();
    kept.dedup();
    kept
}

/// A random disjunction over the domain `{v1, v2, k, m}` (`k` fresh, the
/// rest msg), seeded with literal swaps, renamings and swapped renamings of
/// its members so that every branch of `isPerm` is taken.
fn perm_test_disjunction(rng: &mut PermRng, v1: LVar, v2: LVar) -> Vec<LNSubstVFresh> {
    use tamarin_term::vterm::var_term;
    let k = LVar::new("k", LSort::Fresh, 0);
    let m = LVar::new("m", LSort::Msg, 0);
    let range_vars: Vec<LVar> = (10..13)
        .map(|i| LVar::new("x", LSort::Msg, i))
        .chain((13..15).map(|i| LVar::new("f", LSort::Fresh, i)))
        .collect();
    let mut out: Vec<LNSubstVFresh> = Vec::new();
    for _ in 0..3 + rng.below(4) {
        let mut binds = vec![
            (v1, perm_test_term(rng, &range_vars, 2)),
            (v2, perm_test_term(rng, &range_vars, 2)),
            (k, var_term(range_vars[3 + rng.below(2)])),
        ];
        if rng.below(4) != 0 {
            binds.push((m, perm_test_term(rng, &range_vars, 1)));
        }
        let base = LNSubstVFresh::from_list(binds.clone());
        out.push(base.clone());
        // The images of `v1` and `v2` exchanged.
        if rng.below(2) == 0 {
            let swapped = binds
                .iter()
                .map(|(v, t)| {
                    let key = if *v == v1 {
                        v2
                    } else if *v == v2 {
                        v1
                    } else {
                        *v
                    };
                    (key, t.clone())
                })
                .collect::<Vec<_>>();
            out.push(LNSubstVFresh::from_list(swapped));
        }
        // The msg range variables renamed, optionally with the swap.
        if rng.below(2) == 0 {
            let shift = 20 + rng.below(3) as u64;
            let renamed = binds
                .iter()
                .map(|(v, t)| {
                    let t = tamarin_term::term::map_lits(t, &mut |lit| match lit {
                        tamarin_term::vterm::Lit::Var(x) if x.sort == LSort::Msg => {
                            tamarin_term::vterm::Lit::Var(LVar::new(x.name, x.sort, x.idx + shift))
                        }
                        other => *other,
                    });
                    let key = if rng.below(2) == 0 && *v == v1 {
                        v2
                    } else if *v == v2 && rng.below(2) == 0 {
                        v1
                    } else {
                        *v
                    };
                    (key, t)
                })
                .collect::<Vec<_>>();
            if renamed
                .iter()
                .map(|(v, _)| *v)
                .collect::<BTreeSet<_>>()
                .len()
                == renamed.len()
            {
                out.push(LNSubstVFresh::from_list(renamed));
            }
        }
        // A generalisation or an instance of a member.
        if rng.below(3) == 0 {
            let image = perm_test_term(rng, &range_vars, 1);
            let narrowed = binds
                .iter()
                .map(|(v, t)| (*v, if *v == m { image.clone() } else { t.clone() }))
                .collect::<Vec<_>>();
            out.push(LNSubstVFresh::from_list(narrowed));
        }
    }
    out
}

/// `remove_permutations` keeps exactly what the pairwise procedure keeps,
/// on the first call and on a repeat that the session memo answers, on
/// every backend the build can start. A first call asks the matcher once
/// for every query the pairwise procedure asks on proved-only, where no
/// Rust shortcut may settle a match, and for fewer of them elsewhere.
#[test]
fn remove_permutations_matches_the_pairwise_reference() {
    let Some(path) = require_maude_path() else {
        return;
    };
    use tamarin_term::algebra_provenance::Command;
    let v1 = LVar::new("x", LSort::Msg, 1);
    let v2 = LVar::new("x", LSort::Msg, 2);
    for h in perm_test_handles(&path) {
        let asked = || h.provenance().total(Command::Match);
        let proved_only = h.backend() == tamarin_term::algebra_backend::AlgebraBackend::ProvedOnly;
        let mut rng = PermRng(0x2545_f491_4f6c_dd1d);
        let mut seen: BTreeSet<Vec<LNSubstVFresh>> = BTreeSet::new();
        let (mut dropped, mut reference_queries, mut first_queries) = (0, 0, 0);
        for _ in 0..200 {
            let substs = perm_test_disjunction(&mut rng, v1, v2);
            let mut distinct = substs.clone();
            distinct.sort();
            distinct.dedup();
            // A disjunction drawn before is a repeat for the memo.
            let fresh_key = seen.insert(distinct.clone());
            let before = asked();
            let want = reference_remove_permutations(&h, &substs, &v1, &v2);
            let by_reference = asked() - before;
            for repeat in 0..2 {
                let before = asked();
                let mut store = EquationStore::empty();
                let id = store.add_disj(substs.clone());
                let store = store
                    .remove_permutations(&h, id, &v1, &v2)
                    .expect("remove_permutations");
                let got = &store
                    .conj
                    .iter()
                    .find(|d| d.split_id == id)
                    .expect("split survives")
                    .substs;
                assert_eq!(got, &want, "{substs:?}");
                let by_call = asked() - before;
                if repeat == 1 || !fresh_key {
                    assert_eq!(by_call, 0, "the memo answers the repeat");
                } else if proved_only {
                    assert_eq!(by_call, by_reference, "a pair settled without the matcher");
                } else {
                    assert!(by_call <= by_reference, "{by_call} > {by_reference}");
                }
                if repeat == 0 && fresh_key {
                    reference_queries += by_reference;
                    first_queries += by_call;
                }
            }
            dropped += distinct.len() - want.len();
        }
        assert!(dropped > 100, "only {dropped} substitutions dropped");
        if !proved_only {
            assert!(
                first_queries < reference_queries,
                "the shortcut settled nothing: {first_queries} of {reference_queries}"
            );
        }
    }
}

// =========================================================================
// Haskell-faithfulness invariants for `add_eqs`.
//
// These tests pin the eq-store's orientation choices.  See
// `tamarin_term::unification::haskell_invariants_tests` for the rationale.
// =========================================================================

/// `add_eqs` for AC-free, same-sort var-var input must orient the
/// resulting subst with LARGER-idx as KEY (Haskell `unifyRaw`
/// convention, Unification.hs).
///
/// This is the most important orientation invariant for downstream
/// `restrict stableVars`: stable pattern vars (small idx) must stay
/// on the VALUE side so they get filtered out (they're never keys
/// in Haskell's subst).
///
/// **If this test fails, foo_eligibility-class divergences will
/// silently appear in the corpus.**
#[test]
fn add_eqs_ac_free_var_var_uses_haskell_orientation() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let sig = tamarin_term::maude_sig::pair_maude_sig();
    let h = tamarin_term::maude_proc::MaudeHandle::start(&path, sig).expect("start");

    // Mimic the foo_eligibility shape: stable pattern var t.1 unified
    // with rule-internal var e.10.  Both Msg, same sort.  Haskell
    // convention: e.10 (larger idx) is the key.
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
                lhs: lt1,
                rhs: le10,
            }],
        )
        .expect("add_eqs");
    assert!(split.is_none(), "var-var unification produces a single mgu");
    assert!(!store.is_false());

    // Haskell-faithful: e.10 (larger idx) is the KEY.
    assert!(
        store.subst.image_of(&e10).is_some(),
        "add_eqs MUST orient same-sort var-var with larger-idx (e.10) \
                 as KEY.  If this fails, foo_eligibility::eligibility and \
                 friends will silently diverge from Haskell."
    );
    assert!(
        store.subst.image_of(&t1).is_none(),
        "smaller-idx (t.1, the stable pattern var) must NOT be a key"
    );
}

/// `add_eqs` for an unbinding (`x = y` where neither is in the
/// existing subst) must NOT introduce a Maude witness ~mw.
///
/// We use the local non-AC fast path for AC-free signatures, which
/// just orients the bind directly.  If we accidentally regress to
/// the witness-heavy Maude shape (`{x → ~mw, y → ~mw}`), the
/// downstream `enforce_fresh_node_uniqueness_pass` will bucket
/// nodes by witness and merge Fresh nodes that should stay
/// distinct (the TLS_Handshake prem_idx_clash class).
#[test]
fn add_eqs_ac_free_var_var_does_not_introduce_witness() {
    let Some(path) = require_maude_path() else {
        return;
    };
    let sig = tamarin_term::maude_sig::pair_maude_sig();
    let h = tamarin_term::maude_proc::MaudeHandle::start(&path, sig).expect("start");
    let x = LVar::new("x", LSort::Msg, 0);
    let y = LVar::new("y", LSort::Msg, 0);
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;
    let tx: LNTerm = Term::Lit(Lit::Var(x));
    let ty: LNTerm = Term::Lit(Lit::Var(y));
    let mut store = EquationStore::empty();
    let _ = store
        .add_eqs(&h, &[tamarin_term::rewriting::Equal { lhs: tx, rhs: ty }])
        .expect("add_eqs");
    assert!(
        !store.subst.is_empty(),
        "same-sort var-var unification must bind one of the two vars — \
         an empty subst makes the witness scan below vacuous"
    );

    // Unifying two free Msg vars must yield a simple orientation
    // between x and y (HS-faithful var-var orient gives `{y → x}`),
    // NOT a fresh `~mw`-style witness.  So flag any subst var that is
    // neither x nor y — that would be a freshly-introduced witness.
    // (Witness introduction here regressed TLS_Handshake::prem_idx_clash.)
    // x legitimately appears in the range of `{y → x}`, so the check
    // below flags any subst var other than x or y, not just non-`x`
    // values.
    use tamarin_term::lterm::HasFrees;
    let mut witness_found = false;
    for (key, term) in store.subst.to_list() {
        if key.name != "x" && key.name != "y" {
            witness_found = true;
        }
        term.for_each_free(&mut |v| {
            if v.name != "x" && v.name != "y" {
                witness_found = true;
            }
        });
    }
    assert!(
        !witness_found,
        "AC-free var-var unification must NOT introduce ~mw \
                 witnesses.  Witness introduction here regressed \
                 TLS_Handshake::prem_idx_clash historically."
    );
}

/// `add_eqs` is idempotent for an already-implied equation.
///
/// If the eq-store already has `x → 1`, calling `add_eqs([x = 1])`
/// must NOT introduce new bindings or witnesses or contradictions.
/// This is a regression guard for the eq-store's snapshot/apply
/// chain in `add_eqs_inner` (we apply `self.subst` to inputs first).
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

/// The free unifier sorts an application by its result sort alone, so it
/// binds `n:Nat` to the open sum `m:Msg %+ %1`, whose operand is not a
/// natural number. Such a request goes to the backend whole, as the
/// backend's own factoring sends it, and the free unifier's binding is not
/// the answer. A theory that passes the "Nat Sorts" wellformedness check
/// never has such a sum.
#[test]
fn add_eqs_sends_an_open_natural_sum_to_the_backend() {
    let Some(path) = require_maude_path() else {
        return;
    };
    use tamarin_term::function_symbols::{nat_one_sym, AcSym, FunSym};
    use tamarin_term::term::{f_app_ac, Term};
    use tamarin_term::vterm::Lit;
    let n = LVar::new("n", LSort::Nat, 1);
    let m = LVar::new("m", LSort::Msg, 2);
    let one: LNTerm = Term::App(FunSym::NoEq(nat_one_sym()), Vec::new().into());
    let sum = f_app_ac(AcSym::NatPlus, vec![Term::Lit(Lit::Var(m)), one]);
    let eq = tamarin_term::rewriting::Equal {
        lhs: Term::Lit(Lit::Var(n)),
        rhs: sum.clone(),
    };
    let (free, residual) =
        tamarin_term::unification::unify_lnterm_factored(vec![eq.clone()]).unwrap();
    assert!(residual.is_empty());
    assert_eq!(free.image_of(&n), Some(&sum));
    let sig = tamarin_term::maude_sig::nat_maude_sig();
    let h = tamarin_term::maude_proc::MaudeHandle::start(&path, sig).expect("start");
    let mut store = EquationStore::empty();
    store.add_eqs(&h, &[eq]).expect("add_eqs");
    assert_ne!(store.subst.image_of(&n), Some(&sum), "{store:?}");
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
    let changed = store.simp_minimize(is_contr);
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

/// `applyBound`'s lift of system variables is an error on proved-only, whose
/// sound families never leave a left-side variable unbound, and unchanged on
/// the other two backends. No sound family reaches the lift with a variable
/// to lift, so the guard is tested by itself.
#[test]
fn proved_only_refuses_to_lift_a_system_variable() {
    use tamarin_term::algebra_backend::AlgebraBackend;
    let k = LVar::new("k", LSort::Fresh, 3);
    for backend in [
        AlgebraBackend::Maude,
        AlgebraBackend::Native,
        AlgebraBackend::ProvedOnly,
    ] {
        assert!(refuse_lift_on_proved_only(backend, &[]).is_ok());
    }
    assert!(refuse_lift_on_proved_only(AlgebraBackend::Maude, &[k]).is_ok());
    assert!(refuse_lift_on_proved_only(AlgebraBackend::Native, &[k]).is_ok());
    let Err(AddEqsError::Maude(message)) =
        refuse_lift_on_proved_only(AlgebraBackend::ProvedOnly, &[k])
    else {
        panic!("proved-only lifts a system variable");
    };
    assert!(message.contains("proved-only does not lift"), "{message}");
}
