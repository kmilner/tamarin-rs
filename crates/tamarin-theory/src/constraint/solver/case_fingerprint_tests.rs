// Currently GPL 3.0; see README.md for licensing details.

use super::*;
use crate::constraint::constraints::{Edge, NodeId};
use crate::constraint::solver::sources::{
    compare_systems_up_to_new_vars, norm_sys_for_compare, remove_redundant_cases_by_normalising,
};
use crate::fact::{FactTag, LNFact, Multiplicity};
use crate::rule::{ConcIdx, IntrRuleACInfo, PremIdx, ProtoRuleACInstInfo, ProtoRuleName, Rule};
use std::sync::Arc;
use tamarin_term::function_symbols::{pair_sym, AcSym, CSym};
use tamarin_term::lterm::{HasFrees, LSort, Name, NameTag};
use tamarin_term::term::unsafe_f_app;
use tamarin_term::vterm::var_term;

/// A small deterministic generator (xorshift64).
struct Gen(u64);

impl Gen {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % bound as u64) as usize
    }
    fn coin(&mut self) -> bool {
        self.below(2) == 0
    }
}

/// The variables of the random systems: two stable variables and five
/// others of mixed sorts, some sharing an index with a stable one.
fn vars() -> Vec<LVar> {
    vec![
        LVar::new("s", LSort::Msg, 1),
        LVar::new("t", LSort::Fresh, 2),
        LVar::new("x", LSort::Msg, 1),
        LVar::new("y", LSort::Msg, 5),
        LVar::new("k", LSort::Fresh, 7),
        LVar::new("p", LSort::Pub, 8),
        // Nameless, at the first index the rename draws: the rename can
        // leave it where it is.
        LVar::new("", LSort::Msg, 3),
    ]
}

fn stable() -> BTreeSet<LVar> {
    vars().into_iter().take(2).collect()
}

/// A random term, stored the way any producer might leave it: AC and C
/// arguments in arbitrary order, AC applications nested or with a single
/// argument, so that only some of them are in `f_app` normal form.
fn term(g: &mut Gen, depth: u32) -> LNTerm {
    let vars = vars();
    let pick = if depth == 0 { g.below(2) } else { g.below(6) };
    match pick {
        0 => var_term(vars[g.below(vars.len())]),
        1 => Term::Lit(Lit::Con(Name::new(NameTag::Pub, ["a", "b"][g.below(2)]))),
        2 => unsafe_f_app(
            FunSym::NoEq(pair_sym()),
            vec![term(g, depth - 1), term(g, depth - 1)],
        ),
        3 => unsafe_f_app(
            FunSym::C(CSym::EMap),
            vec![term(g, depth - 1), term(g, depth - 1)],
        ),
        _ => {
            let sym = [AcSym::Mult, AcSym::Xor][g.below(2)];
            let args = (0..1 + g.below(3)).map(|_| term(g, depth - 1)).collect();
            unsafe_f_app(FunSym::Ac(sym), args)
        }
    }
}

fn facts(g: &mut Gen) -> Vec<LNFact> {
    (0..g.below(3))
        .map(|_| {
            let tag = [
                FactTag::Out,
                FactTag::Fresh,
                FactTag::Proto(Multiplicity::Linear, "St", 1),
            ][g.below(3)];
            LNFact::new(tag, vec![term(g, 2)])
        })
        .collect()
}

fn rule(g: &mut Gen) -> RuleACInst {
    let info = if g.coin() {
        RuleInfo::Intr(IntrRuleACInfo::Coerce)
    } else {
        RuleInfo::Proto(ProtoRuleACInstInfo {
            name: ProtoRuleName::Stand(["R", "S"][g.below(2)]),
            attributes: Default::default(),
            loop_breakers: (0..g.below(2)).map(PremIdx).collect(),
        })
    };
    Rule::new(info, facts(g), facts(g), facts(g))
}

/// A random system over a few node ids, with edges (duplicates included)
/// that the fingerprint does not read.
fn system(g: &mut Gen) -> System {
    let mut sys = System::empty();
    let nodes: Vec<(NodeId, RuleACInst)> = (0..1 + g.below(3))
        .map(|_| (LVar::new("i", LSort::Node, g.below(4) as u64), rule(g)))
        .collect();
    let edges: Vec<Edge> = (0..g.below(3))
        .map(|_| Edge {
            src: (nodes[g.below(nodes.len())].0, ConcIdx(0)),
            tgt: (nodes[g.below(nodes.len())].0, PremIdx(0)),
        })
        .collect();
    let last = g.coin().then(|| nodes[g.below(nodes.len())].0);
    {
        let c = sys.content_mut();
        c.nodes = Arc::new(nodes);
        c.edges = edges;
        c.last_atom = last;
    }
    if g.coin() {
        let es = sys.eq_store_mut();
        es.subst = tamarin_term::subst::Subst::from_list(
            (0..g.below(3))
                .map(|_| (vars()[g.below(7)], term(g, 1)))
                .collect::<Vec<_>>(),
        );
        es.conj = (0..g.below(3))
            .map(|split| crate::tools::equation_store::EqDisj {
                split_id: crate::tools::equation_store::SplitId(split as i64),
                substs: (0..1 + g.below(3))
                    .map(|_| fresh_subst(g))
                    .collect::<Vec<_>>()
                    .into(),
            })
            .collect();
    }
    sys.next_goal_nr = g.below(2) as u64;
    sys
}

/// A disjunction substitution over the variables of [`vars`], whose range
/// holds variables of its own (named `w`) that count as fresh.
fn fresh_subst(g: &mut Gen) -> tamarin_term::subst_vfresh::LNSubstVFresh {
    let range = |g: &mut Gen| -> LNTerm {
        let w = |g: &mut Gen| var_term(LVar::new("w", LSort::Msg, 30 + g.below(3) as u64));
        match g.below(3) {
            0 => w(g),
            1 => unsafe_f_app(FunSym::Ac(AcSym::Mult), vec![w(g), w(g)]),
            _ => unsafe_f_app(FunSym::NoEq(pair_sym()), vec![w(g), term(g, 0)]),
        }
    };
    tamarin_term::subst_vfresh::SubstVFresh::from_list(
        (0..1 + g.below(2))
            .map(|_| (vars()[g.below(7)], range(g)))
            .collect::<Vec<_>>(),
    )
}

/// Rename every non-stable variable injectively and sort-preservingly onto
/// fresh indices (`monotone` keeps AC argument order, the other form
/// re-normalises), and shuffle the nodes and edges.
fn renamed_copy(g: &mut Gen, sys: &System, monotone: bool) -> System {
    let stable = stable();
    let offset = 100 + g.below(50) as u64;
    let mut rename = |v: LVar| {
        if stable.contains(&v) {
            v
        } else {
            LVar::new("r", v.sort, v.idx + offset)
        }
    };
    let mut copy = if monotone {
        sys.clone().map_free_monotone(&mut rename)
    } else {
        sys.clone().map_free(&mut rename)
    };
    let c = copy.content_mut();
    let nodes = Arc::make_mut(&mut c.nodes);
    for i in (1..nodes.len()).rev() {
        nodes.swap(i, g.below(i + 1));
    }
    c.edges.reverse();
    copy
}

/// (1) of the soundness argument: normalisation keeps the fingerprint.
#[test]
fn normalisation_keeps_the_fingerprint() {
    let mut g = Gen(0x9e37_79b9_7f4a_7c15);
    let stable = stable();
    for _ in 0..2000 {
        let sys = system(&mut g);
        let normalised = norm_sys_for_compare(&sys, &stable);
        assert_eq!(system_fp(&sys, &stable), system_fp(&normalised, &stable));
    }
}

/// Renaming the non-stable variables and reordering the nodes keeps the
/// fingerprint, whether or not the rename re-normalises AC arguments.
#[test]
fn renaming_keeps_the_fingerprint() {
    let mut g = Gen(0x2545_f491_4f6c_dd1d);
    let stable = stable();
    for _ in 0..2000 {
        let sys = system(&mut g);
        let monotone = g.coin();
        let copy = renamed_copy(&mut g, &sys, monotone);
        assert_eq!(system_fp(&sys, &stable), system_fp(&copy, &stable));
    }
}

/// The soundness requirement itself, over random pairs and renamed copies:
/// normalised systems that compare `Equal` have equal fingerprints.
#[test]
fn equal_after_normalisation_implies_equal_fingerprints() {
    let mut g = Gen(0x1234_5678_9abc_def1);
    let stable = stable();
    let mut equal_pairs = 0;
    for _ in 0..2000 {
        let a = system(&mut g);
        let b = if g.coin() {
            let monotone = g.coin();
            renamed_copy(&mut g, &a, monotone)
        } else {
            system(&mut g)
        };
        let (na, nb) = (
            norm_sys_for_compare(&a, &stable),
            norm_sys_for_compare(&b, &stable),
        );
        if compare_systems_up_to_new_vars(&na, &nb).is_eq() {
            equal_pairs += 1;
            assert_eq!(system_fp(&a, &stable), system_fp(&b, &stable));
        }
    }
    assert!(equal_pairs > 100, "the test exercises equal pairs");
}

/// Like the full fingerprint, the shape reads only values normalisation keeps
/// and `Equal` systems share.
#[test]
fn equal_after_normalisation_implies_equal_shapes() {
    let mut g = Gen(0x5eed_0f5a_a9e5_1234);
    let stable = stable();
    let (mut equal_pairs, mut different_shapes) = (0, 0);
    for _ in 0..2000 {
        let a = system(&mut g);
        let b = if g.coin() {
            let monotone = g.coin();
            renamed_copy(&mut g, &a, monotone)
        } else {
            system(&mut g)
        };
        assert_eq!(shape_fp(&a), shape_fp(&norm_sys_for_compare(&a, &stable)));
        let (na, nb) = (
            norm_sys_for_compare(&a, &stable),
            norm_sys_for_compare(&b, &stable),
        );
        if compare_systems_up_to_new_vars(&na, &nb).is_eq() {
            equal_pairs += 1;
            assert_eq!(shape_fp(&a), shape_fp(&b));
        } else if shape_fp(&a) != shape_fp(&b) {
            different_shapes += 1;
        }
    }
    assert!(equal_pairs > 100, "the test exercises equal pairs");
    assert!(different_shapes > 100, "the shape separates some systems");
}

/// The shape-grouped check answers `true` whenever all full fingerprints are
/// pairwise distinct, which is what the check answered before shapes.
#[test]
fn grouping_by_shape_keeps_every_distinct_verdict() {
    let mut g = Gen(0x0123_4567_89ab_cdef);
    let stable = stable();
    let (mut grouped_only, mut both) = (0, 0);
    for _ in 0..1000 {
        let mut cases: Vec<System> = Vec::new();
        for _ in 0..2 + g.below(5) {
            let sys = if !cases.is_empty() && g.below(4) == 0 {
                let base = cases[g.below(cases.len())].clone();
                let monotone = g.coin();
                renamed_copy(&mut g, &base, monotone)
            } else {
                system(&mut g)
            };
            cases.push(sys);
        }
        let mut fps: Vec<u64> = cases.iter().map(|s| system_fp(s, &stable)).collect();
        fps.sort_unstable();
        let all_distinct = fps.windows(2).all(|w| w[0] != w[1]);
        let grouped = fingerprints_distinct(cases.iter(), &stable);
        assert!(!all_distinct || grouped);
        if all_distinct {
            both += 1;
        } else if grouped {
            grouped_only += 1;
        }
    }
    assert!(both > 100, "the test exercises distinct lists");
    let _ = grouped_only;
}

/// The fast path and the full path of `remove_redundant_cases` agree on
/// random case lists with and without renamed duplicates.
#[test]
fn fast_path_matches_the_full_path() {
    let mut g = Gen(0x0bad_cafe_dead_beef);
    let stable = stable();
    let mut fast = 0;
    for _ in 0..1000 {
        let mut cases: Vec<(usize, System)> = Vec::new();
        for i in 0..2 + g.below(4) {
            let sys = if !cases.is_empty() && g.below(4) == 0 {
                let base = &cases[g.below(cases.len())].1;
                let monotone = g.coin();
                renamed_copy(&mut g, base, monotone)
            } else {
                system(&mut g)
            };
            cases.push((i, sys));
        }
        let full: Vec<usize> =
            remove_redundant_cases_by_normalising(&stable, |c| &c.1, cases.clone())
                .into_iter()
                .map(|c| c.0)
                .collect();
        let got: Vec<usize> = crate::constraint::solver::sources::remove_redundant_cases(
            true,
            false,
            &stable,
            |c: &(usize, System)| &c.1,
            cases.clone(),
        )
        .into_iter()
        .map(|c| c.0)
        .collect();
        assert_eq!(got, full);
        if fingerprints_distinct(cases.iter().map(|c| &c.1), &stable) {
            fast += 1;
            assert_eq!(full, (0..cases.len()).collect::<Vec<_>>());
        }
    }
    assert!(fast > 100, "the test exercises the fast path");
}

/// The AC reading: nesting, argument order and one-argument applications
/// do not change a term's fingerprint, and a C application's argument
/// order does not either.
#[test]
fn ac_and_c_terms_fingerprint_as_multisets() {
    let stable = stable();
    let var = |v: &LVar| Colours::sort_only(&stable, v);
    let x = var_term(LVar::new("x", LSort::Msg, 1));
    let y = var_term(LVar::new("y", LSort::Msg, 5));
    let z = var_term(LVar::new("z", LSort::Msg, 9));
    let mult = |args: Vec<LNTerm>| unsafe_f_app(FunSym::Ac(AcSym::Mult), args);
    let flat = mult(vec![x.clone(), y.clone(), z.clone()]);
    let nested = mult(vec![z.clone(), mult(vec![y.clone(), x.clone()])]);
    assert_eq!(term_fp(&flat, &var), term_fp(&nested, &var));
    assert_eq!(term_fp(&mult(vec![x.clone()]), &var), term_fp(&x, &var));
    let em =
        |a: &LNTerm, b: &LNTerm| unsafe_f_app(FunSym::C(CSym::EMap), vec![a.clone(), b.clone()]);
    assert_eq!(term_fp(&em(&x, &y), &var), term_fp(&em(&y, &x), &var));
    // A free symbol keeps its argument order.
    let pair =
        |a: &LNTerm, b: &LNTerm| unsafe_f_app(FunSym::NoEq(pair_sym()), vec![a.clone(), b.clone()]);
    let s = var_term(LVar::new("s", LSort::Msg, 1));
    assert_ne!(term_fp(&pair(&s, &x), &var), term_fp(&pair(&x, &s), &var));
}

/// The colours tell apart systems that differ only in which variable occurs
/// where, which a fingerprint reading every renamed variable as its sort
/// alone could not.
#[test]
fn colours_separate_differently_wired_systems() {
    let stable = stable();
    let x = var_term(LVar::new("x", LSort::Msg, 20));
    let y = var_term(LVar::new("y", LSort::Msg, 21));
    let wired = |second: &LNTerm| {
        let mut sys = System::empty();
        let node = |idx, fact: LNFact| {
            (
                LVar::new("i", LSort::Node, idx),
                Rule::new(
                    RuleInfo::Intr(IntrRuleACInfo::Coerce),
                    vec![fact],
                    Vec::new(),
                    Vec::new(),
                ),
            )
        };
        sys.content_mut().nodes = Arc::new(vec![
            node(0, LNFact::new(FactTag::Out, vec![x.clone(), y.clone()])),
            node(1, LNFact::new(FactTag::Out, vec![second.clone()])),
        ]);
        sys
    };
    assert_ne!(
        system_fp(&wired(&x), &stable),
        system_fp(&wired(&y), &stable)
    );
}
