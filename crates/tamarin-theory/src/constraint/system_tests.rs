// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

use super::*;
use crate::fact::LNFact;
use tamarin_term::lterm::{LSort, LVar};

// ===== HS `M.Map` / `Data.Set` order helpers =====

fn node_id(name: &str, idx: u64) -> NodeId {
    LVar::new(name, LSort::Node, idx)
}

/// A bare rule instance — the order helpers only ever read the node id.
fn bare_rule() -> RuleACInst {
    crate::rule::Rule::new(
        crate::rule::RuleInfo::Intr(crate::rule::IntrRuleACInfo::Coerce),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    )
}

#[test]
fn nodes_in_map_order_is_ascending_node_id_not_insertion_order() {
    let mut s = System::empty();
    // `Ord LVar` compares idx FIRST, then sort, then name, so the
    // ascending-idx order here is the reverse of the alphabetical one.
    for id in [node_id("a", 2), node_id("b", 1), node_id("c", 0)] {
        s.nodes_mut().push((id, bare_rule()));
    }
    let ordered: Vec<(u64, String)> = s
        .nodes_in_map_order()
        .iter()
        .map(|p| (p.0.idx, p.0.name.to_string()))
        .collect();
    assert_eq!(
        ordered,
        vec![
            (0, "c".to_string()),
            (1, "b".to_string()),
            (2, "a".to_string())
        ]
    );
    // The stored `Vec` keeps INSERTION order — `set_nodes` picks the
    // surviving rule at an id collision by it — so only the view reorders.
    let stored: Vec<u64> = s.nodes.iter().map(|(id, _)| id.idx).collect();
    assert_eq!(stored, vec![2, 1, 0]);
    // The slice-taking free function is the same materialisation.
    let via_slice: Vec<u64> = nodes_in_map_order(&s.nodes)
        .iter()
        .map(|p| p.0.idx)
        .collect();
    assert_eq!(via_slice, vec![0, 1, 2]);
}

#[test]
fn edges_and_less_atoms_come_out_in_set_order() {
    use crate::constraint::constraints::Reason;
    use crate::rule::{ConcIdx, PremIdx};
    let mut s = System::empty();
    let n = |i| node_id("i", i);
    // `Ord Edge` is derived — `src` then `tgt` — so the (1, ConcIdx 0)
    // edge precedes the (1, ConcIdx 1) one regardless of its target.
    s.content_mut().edges = vec![
        Edge {
            src: (n(2), ConcIdx(0)),
            tgt: (n(3), PremIdx(0)),
        },
        Edge {
            src: (n(1), ConcIdx(1)),
            tgt: (n(2), PremIdx(0)),
        },
        Edge {
            src: (n(1), ConcIdx(0)),
            tgt: (n(9), PremIdx(0)),
        },
    ];
    let edge_order: Vec<(u64, usize)> = s
        .edges_in_set_order()
        .iter()
        .map(|e| (e.src.0.idx, e.src.1 .0))
        .collect();
    assert_eq!(edge_order, vec![(1, 0), (1, 1), (2, 0)]);
    // `Ord LessAtom` is `(smaller, larger)` and IGNORES the reason tag:
    // ordering by `Reason` would put Adversary last, not first.
    s.content_mut().less_atoms = vec![
        LessAtom::new(n(2), n(3), Reason::Formula),
        LessAtom::new(n(1), n(5), Reason::NormalForm),
        LessAtom::new(n(1), n(2), Reason::Adversary),
    ];
    let less_order: Vec<(u64, u64)> = s
        .less_atoms_in_set_order()
        .iter()
        .map(|la| (la.smaller.idx, la.larger.idx))
        .collect();
    assert_eq!(less_order, vec![(1, 2), (1, 5), (2, 3)]);
}

// ===== verified-identity subst_system skip: stamp lifecycle =====

#[test]
fn next_stamp_strictly_increases() {
    let a = tamarin_utils::next_stamp();
    let b = tamarin_utils::next_stamp();
    let c = tamarin_utils::next_stamp();
    assert!(a < b && b < c);
    assert_ne!(a, 0, "0 is the reserved sentinel");
}

#[test]
fn empty_mints_fresh_stamps_and_no_marker() {
    let s = System::empty();
    assert_ne!(s.content_stamp.get(), 0);
    assert_ne!(s.subst_stamp.get(), 0);
    assert_eq!(s.subst_applied_marker.get(), None);
}

#[test]
fn clone_copies_stamps_and_marker_verbatim() {
    let s = System::empty();
    s.subst_applied_marker.set(Some((7, 9)));
    let c = s.clone();
    assert_eq!(c.content_stamp.get(), s.content_stamp.get());
    assert_eq!(c.subst_stamp.get(), s.subst_stamp.get());
    assert_eq!(c.subst_applied_marker.get(), Some((7, 9)));
}

#[test]
fn stamps_and_marker_excluded_from_partial_eq() {
    let a = System::empty();
    let b = a.clone();
    // Diverge every stamp/marker cell but keep content identical.
    b.content_stamp.set(a.content_stamp.get().wrapping_add(1));
    b.subst_stamp.set(a.subst_stamp.get().wrapping_add(1));
    b.subst_applied_marker.set(Some((123, 456)));
    assert_eq!(a, b, "PartialEq must ignore the stamp/marker cells");
}

/// The untracked write doors (`content_mut_untracked` and the per-store
/// `formulas_mut_untracked` / `solved_formulas_mut_untracked`; no
/// `content_stamp` bump, no max-cache invalidation) may be called ONLY from
/// the closed set of whole-system rewriters that manage the
/// stamps/caches themselves.  A new caller fails the build until its stamp
/// reasoning is established (the subst axis is sealed separately by the
/// private `eq_store` field).
///
/// Scans the WHOLE crate `src/` (the methods are `pub(crate)`, so their
/// visibility scope is the whole crate — the scan scope must match).  For
/// each door CALL it records the nearest preceding `fn <name>` and asserts
/// the caller-name set is within the whitelist.  Separately it FORBIDS any
/// raw `content_mut_untracked().formulas` / `.solved_formulas` write, which
/// would bypass the per-store formula stamp bump — those must route through
/// the bumping accessors. Every remaining content-door call immediately
/// projects one field, so no raw `&mut SystemContent` can escape.
#[test]
fn content_untracked_callers_are_enumerated() {
    const ALLOWED: &[&str] = &[
        // `subst_system_once`'s rewrite of the fields after the node ids;
        // the pass folds its change flags into the stamp and marker.
        "subst_fields",
        // Extracted node-ID phase: lowering mutations invalidate both max
        // caches (which bumps content_stamp); subst_system_once folds its
        // change flag into the final verified-identity marker decision.
        "subst_node_ids",
        "set_nodes",
        "rename_precise_system_with",
    ];
    let src_root = concat!(env!("CARGO_MANIFEST_DIR"), "/src");
    // Build the call needles by concatenation so THIS test's own source
    // (and the accessors' doc comments) never contain a literal verbatim and
    // cannot self-flag.  A CALL is `.<method>()`; the definition
    // `fn <method>` has no leading dot and is excluded.  The per-store
    // untracked formula accessors carry the SAME discipline as
    // `content_mut_untracked` — they bump only the per-store stamp, so their
    // caller must own the `content_stamp` bookkeeping — hence the same
    // whitelist.  (`.solved_formulas_mut_untracked()` does not contain
    // `.formulas_mut_untracked()` as a substring — `formulas` is preceded by
    // `_`, not `.` — so the two needles are independent.)
    let call_needles = [
        [".", "content_mut_untracked", "()"].concat(),
        [".", "formulas_mut_untracked", "()"].concat(),
        [".", "solved_formulas_mut_untracked", "()"].concat(),
    ];
    // Raw `content_mut_untracked().formulas` / `.solved_formulas` writes
    // bypass the per-store stamp bump, so they are FORBIDDEN everywhere:
    // every untracked formula write must route through the bumping accessor.
    // (`.lemmas` is intentionally NOT forbidden — it has no per-store stamp.)
    let forbid_needles = [
        ["content_mut_untracked", "().", "formulas"].concat(),
        ["content_mut_untracked", "().", "solved_formulas"].concat(),
    ];
    let mut offenders: Vec<String> = Vec::new();
    let mut forbidden: Vec<String> = Vec::new();
    let mut escapes: Vec<String> = Vec::new();
    // These counters record how many times each door needle and the escape
    // shape matched.  A scan that matches nothing asserts nothing.  So the
    // code below checks that these counts are not zero.
    let mut seen = [0usize; 3];
    let mut files: Vec<std::path::PathBuf> = Vec::new();
    let mut stack = vec![std::path::PathBuf::from(src_root)];
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir).expect("read src dir") {
            let path = entry.expect("dir entry").path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                files.push(path);
            }
        }
    }
    // Out-of-line test modules — `#[cfg(test)]` + `#[path = "<file>"]` +
    // `mod <name>;` in a parent `foo.rs` puts the module's code in a sibling
    // `<file>` (without the path attribute it would be `foo/<name>.rs`) — are
    // whole files of test code; collect them so the scan below skips them
    // entirely.
    let mut test_files: tamarin_utils::FastSet<std::path::PathBuf> =
        tamarin_utils::FastSet::default();
    for path in &files {
        let src = std::fs::read_to_string(path).expect("read source");
        let mut lines = src.lines().peekable();
        while let Some(line) = lines.next() {
            if line.trim_start() != "#[cfg(test)]" {
                continue;
            }
            let path_attr = lines
                .peek()
                .and_then(|n| n.trim_start().strip_prefix("#[path = \""))
                .and_then(|r| r.strip_suffix("\"]"))
                .map(str::to_string);
            if path_attr.is_some() {
                lines.next();
            }
            if let Some(name) = lines
                .peek()
                .and_then(|n| n.trim_start().strip_prefix("mod "))
                .and_then(|r| r.strip_suffix(';'))
            {
                test_files.insert(match &path_attr {
                    Some(file) => path.parent().expect("src file has a parent").join(file),
                    None => path.with_extension("").join(format!("{name}.rs")),
                });
            }
        }
    }
    for path in &files {
        if test_files.contains(path) {
            continue;
        }
        let src = std::fs::read_to_string(path).expect("read source");
        let mut cur_fn = String::from("<file-scope>");
        for line in src.lines() {
            let trimmed = line.trim_start();
            // Stop at the file's `#[cfg(test)]` / `mod tests` boundary:
            // unit tests legitimately exercise the accessor and must not
            // count as production callers (inline test modules sit at
            // file end).
            if trimmed.starts_with("#[cfg(test)]") || trimmed.starts_with("mod tests") {
                break;
            }
            if let Some(rest) = trimmed
                .strip_prefix("fn ")
                .or_else(|| trimmed.strip_prefix("pub fn "))
                .or_else(|| trimmed.strip_prefix("pub(crate) fn "))
            {
                let name: String = rest
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect();
                if !name.is_empty() {
                    cur_fn = name;
                }
            }
            if trimmed.starts_with("//") {
                continue;
            }
            for (i, needle) in call_needles.iter().enumerate() {
                if line.contains(needle) {
                    seen[i] += 1;
                    if !ALLOWED.contains(&cur_fn.as_str()) {
                        offenders.push(format!("{} in fn {}", path.display(), cur_fn));
                    }
                }
            }
            if forbid_needles.iter().any(|n| line.contains(n)) {
                forbidden.push(format!("{} in fn {}", path.display(), cur_fn));
            }
            for (pos, _) in line.match_indices(&call_needles[0]) {
                if !line[pos + call_needles[0].len()..].starts_with('.') {
                    escapes.push(format!("{} in fn {}", path.display(), cur_fn));
                }
            }
        }
    }
    assert!(
        offenders.is_empty(),
        "an untracked content/formula door was called from non-whitelisted \
             fn(s) (verify its stamp discipline, then add to ALLOWED): {offenders:?}"
    );
    assert!(
        forbidden.is_empty(),
        "raw untracked formula-store write(s) bypass the per-store stamp \
             bump — route them through formulas_mut_untracked / \
             solved_formulas_mut_untracked: {forbidden:?}"
    );
    assert!(
        escapes.is_empty(),
        "the untracked content door must project a field immediately: {escapes:?}"
    );
    // A scan that matches nothing also satisfies the three assertions above.
    // A renamed accessor gives that result.  So does a `src` walk that
    // reaches no file in the crate.  The checks below therefore assert that
    // every needle still matches something.  A rename must then update the
    // needles, and it cannot silence this discipline.
    assert!(
        seen.iter().all(|hits| *hits > 0),
        "a door needle matched no call at all — the accessor was renamed or \
             the scan reached no production file, which silences this test: \
             {call_needles:?} hits {seen:?}"
    );
}

/// What a `System` mutation does to the max-var caches.
#[derive(Clone, Copy, Debug)]
enum Caches {
    /// Both caches are cleared.
    Cleared,
    /// Neither cache is touched; the caller invalidates them if needed.
    Untouched,
    /// The full max cache is cleared; the node-only component is kept.
    FullCleared,
    /// The cached max still equals the full walk afterwards.
    Exact,
}

/// Each mutation entry point bumps exactly its stamps and handles the
/// max-var caches as documented.  A missed bump lets `subst_system` skip a
/// needed substitution; a stale cache changes fresh indices.  Each mutation
/// runs on a clone, whose parent must keep its stamps.  The seed holds its
/// largest variable index only in the substitution, so `cleanup` lowers it.
/// Columns: mutation, bumps the content stamp, bumps the subst stamp, caches.
#[test]
fn mutations_bump_exactly_their_stamps() {
    use crate::constraint::solver::reduction::{bounds_max, bounds_max_uncached};
    use crate::fact::FactTag;
    use crate::tools::equation_store::EquationStore;
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;

    type Mutation = fn(&mut System);
    #[rustfmt::skip]
    let rows: &[(&str, Mutation, bool, bool, Caches)] = &[
        ("add_goal", |s| s.add_goal(Goal::Action(mvar(0), LNFact::new(FactTag::Out, vec![]))), true, false, Caches::Exact),
        ("set_eq_store", |s| s.set_eq_store(std::sync::Arc::new(EquationStore::default())), false, true, Caches::FullCleared),
        ("eq_store_mut", |s| _ = s.eq_store_mut(), false, true, Caches::FullCleared),
        ("take_eq_store", |s| assert!(!s.take_eq_store().subst.is_empty()), false, true, Caches::FullCleared),
        ("content_mut", |s| _ = s.content_mut(), true, true, Caches::Cleared),
        ("content_mut_untracked", |s| _ = s.content_mut_untracked(), false, false, Caches::Untouched),
        ("formulas_mut", |s| _ = s.formulas_mut(), true, false, Caches::Untouched),
        ("solved_formulas_mut", |s| _ = s.solved_formulas_mut(), true, false, Caches::Untouched),
        ("lemmas_mut", |s| _ = s.lemmas_mut(), true, false, Caches::Untouched),
        ("formulas_mut_untracked", |s| _ = s.formulas_mut_untracked(), false, false, Caches::Untouched),
        ("solved_formulas_mut_untracked", |s| _ = s.solved_formulas_mut_untracked(), false, false, Caches::Untouched),
        ("set_last_atom", |s| s.set_last_atom(None), true, false, Caches::Untouched),
        ("cleanup", |s| *s = s.clone().cleanup(), true, true, Caches::Exact),
    ];
    let mut parent = System::empty();
    parent.set_last_atom(Some(nvar(0)));
    parent.eq_store_mut().subst =
        tamarin_term::subst::Subst::from_list([(mvar(0), Term::Lit(Lit::Var(mvar(1))))]);
    assert_eq!(bounds_max(&parent), 1);
    let stamps = |s: &System| (s.content_stamp.get(), s.subst_stamp.get());
    let caches = |s: &System| (s.max_var_idx_cache.get(), s.node_max_cache.get());
    let (content, subst) = stamps(&parent);
    for (label, mutate, bumps_content, bumps_subst, cache) in rows {
        let mut child = parent.clone();
        assert_eq!(stamps(&child), (content, subst), "clone copies the stamps");
        let before = caches(&child);
        mutate(&mut child);
        assert_eq!(
            stamps(&parent),
            (content, subst),
            "{label}: parent untouched"
        );
        assert_eq!(
            child.content_stamp.get() != content,
            *bumps_content,
            "{label}: content"
        );
        assert_eq!(
            child.subst_stamp.get() != subst,
            *bumps_subst,
            "{label}: subst"
        );
        match cache {
            Caches::Cleared => assert_eq!(caches(&child), (None, None), "{label}"),
            Caches::Untouched => assert_eq!(caches(&child), before, "{label}"),
            Caches::FullCleared => assert_eq!(caches(&child), (None, before.1), "{label}"),
            Caches::Exact => assert_eq!(bounds_max(&child), bounds_max_uncached(&child), "{label}"),
        }
    }
}

#[test]
fn add_goal_idempotent() {
    let mut s = System::empty();
    let v = LVar::new("k", LSort::Msg, 0);
    let f = LNFact::new(crate::fact::FactTag::Out, vec![]);
    let g = Goal::Action(v, f);
    s.add_goal(g.clone());
    s.add_goal(g);
    assert_eq!(s.goals.len(), 1);
}

/// `add_goal_with_loop_flag` dedups on `==` over the whole `Goal`.  Two
/// independently built, structurally equal `Disj` goals therefore land in one
/// slot: the second insertion ORs its `looping` flag into the stored status,
/// keeps the smaller `nr`, and leaves the stored goal in place, while
/// `next_goal_nr` still advances once per call (HS `insertGoalStatus` and the
/// `combineGoalStatus` it merges with, Reduction.hs).
#[test]
fn add_goal_merges_structurally_equal_disj_goals() {
    use crate::constraint::constraints::Disj;
    use crate::guarded::{gtrue, Guarded};

    let mut s = System::empty();
    let disj = || Goal::Disj(Disj::<Guarded>::new(vec![gtrue()]));
    s.add_goal_with_loop_flag(disj(), false);
    s.add_goal_with_loop_flag(disj(), true);
    assert_eq!(s.goals.len(), 1);
    assert_eq!(s.goals[0].0, disj());
    assert!(s.goals[0].1.looping);
    assert_eq!(s.goals[0].1.nr, 0);
    assert_eq!(s.next_goal_nr, 2);

    // A different Disj is a different key.
    s.add_goal_with_loop_flag(Goal::Disj(Disj::<Guarded>::new(Vec::new())), false);
    assert_eq!(s.goals.len(), 2);
}

#[test]
fn insert_lemma_flattens_top_level_conj() {
    let mut s = System::empty();
    // Use Atom-bearing lemmas so the smart Conj flattening doesn't
    // optimise them away. We just need two leaves that don't
    // recurse further into Conj.
    use crate::atom::ProtoAtom;
    use crate::formula::BLNTerm;
    use tamarin_term::lterm::{BVar, LSort, LVar};
    use tamarin_term::vterm::var_term;
    let mkvar = |n: &str| -> BLNTerm { var_term(BVar::Free(LVar::new(n, LSort::Node, 0))) };
    let l1 = crate::guarded::Guarded::Atom(ProtoAtom::Last(mkvar("i")));
    let l2 = crate::guarded::Guarded::Atom(ProtoAtom::Last(mkvar("j")));
    s.insert_lemma(crate::guarded::Guarded::Conj(
        vec![l1.clone(), l2.clone()].into(),
    ));
    assert_eq!(s.lemmas.len(), 2);
    assert!(crate::guarded::stores_contains(&s.lemmas, &l1));
    assert!(crate::guarded::stores_contains(&s.lemmas, &l2));
}

#[test]
fn formula_to_system_exists_trace_keeps_formula() {
    use crate::theory::TraceQuantifier;
    let f = crate::guarded::gtrue();
    let sys = formula_to_system(
        Vec::new(),
        SourceKind::RawSources,
        TraceQuantifier::ExistsTrace,
        &f,
    );
    // ExistsTrace ⇒ formula kept as-is.
    assert_eq!(sys.formulas.len(), 1);
    assert_eq!(*sys.formulas[0], f);
}

#[test]
fn formula_to_system_all_traces_negates() {
    use crate::theory::TraceQuantifier;
    // For AllTraces lemma `T`, the negation is `gfalse`.
    let f = crate::guarded::gtrue();
    let sys = formula_to_system(
        Vec::new(),
        SourceKind::RawSources,
        TraceQuantifier::AllTraces,
        &f,
    );
    assert_eq!(sys.formulas.len(), 1);
    assert_eq!(*sys.formulas[0], crate::guarded::gfalse());
}

#[test]
fn formula_to_system_partitions_safety_restrictions() {
    use crate::atom::ProtoAtom;
    use crate::formula::BLNTerm;
    use crate::theory::TraceQuantifier;
    use tamarin_term::lterm::{BVar, LSort, LVar};
    use tamarin_term::vterm::var_term;
    let mkvar = |n: &str| -> BLNTerm { var_term(BVar::Free(LVar::new(n, LSort::Node, 0))) };
    // `Last(i)` has a free variable, so `is_safety_formula` rejects it.  It
    // is the non-safety arm of the partition.  It is also the one shape that
    // tells the two arms apart.  `formulas` holds exactly one entry in both
    // cases, the complete conjunction, so its length says nothing.
    let goal = crate::guarded::Guarded::Atom(ProtoAtom::Last(mkvar("j")));
    let unsafe_r = crate::guarded::Guarded::Atom(ProtoAtom::Last(mkvar("i")));
    // gtrue is a safety formula: it has no Ex and no free variables.  gfalse
    // (`Disj []`) is a safety formula too.
    let restrictions = vec![
        crate::guarded::gtrue(),
        crate::guarded::gfalse(),
        unsafe_r.clone(),
    ];
    let sys = formula_to_system(
        restrictions,
        SourceKind::RawSources,
        TraceQuantifier::ExistsTrace,
        &goal,
    );
    // The code conjoins the non-safety restriction onto the goal formula.
    // The goal is ExistsTrace, so the code does not negate it.
    assert_eq!(sys.formulas.len(), 1);
    assert_eq!(
        *sys.formulas[0],
        crate::guarded::Guarded::Conj(vec![goal, unsafe_r.clone()].into())
    );
    // Only the safety restrictions become known-true lemmas.  gtrue is
    // `Conj []`, and `insert_lemma` flattens it to nothing, because the empty
    // conjunction holds no items.  gfalse stays.
    assert!(crate::guarded::stores_contains(
        &sys.lemmas,
        &crate::guarded::gfalse()
    ));
    assert!(
        !crate::guarded::stores_contains(&sys.lemmas, &unsafe_r),
        "a non-safety restriction must not be asserted as a lemma"
    );
}

// =============================================================================
// HasFrees
// =============================================================================

use crate::constraint::constraints::{Disj, Reason, SplitId};
use crate::rule::{ConcIdx, PremIdx};
use crate::tools::equation_store::EqDisj;
use crate::tools::subterm_store::{SortedPairSet, SubtermConstraint};
use tamarin_term::lterm::{frees, frees_list, HasFrees, LNTerm};
use tamarin_term::subst::Subst;
use tamarin_term::subst_vfresh::SubstVFresh;
use tamarin_term::term::Term;
use tamarin_term::vterm::Lit;

/// A node variable, distinguished from every other fixture variable by its
/// index alone: `Ord LVar` compares the index first (LTerm.hs), so a
/// visit sequence reads off as a list of indices.
fn nvar(idx: u64) -> NodeId {
    LVar::new("i", LSort::Node, idx)
}

fn mvar(idx: u64) -> LVar {
    LVar::new("x", LSort::Msg, idx)
}

fn mterm(idx: u64) -> LNTerm {
    Term::Lit(Lit::Var(mvar(idx)))
}

/// A rule instance whose single premise holds `t`, so a walk that reaches the
/// rule shows `t`'s variables after the node id.
fn rule_holding(t: LNTerm) -> RuleACInst {
    crate::rule::Rule::new(
        crate::rule::RuleInfo::Intr(crate::rule::IntrRuleACInfo::Coerce),
        vec![LNFact::new(crate::fact::FactTag::Out, vec![t])],
        Vec::new(),
        Vec::new(),
    )
}

fn subterm_constraint(small: u64, big: u64) -> SubtermConstraint {
    SubtermConstraint {
        small: mterm(small),
        big: mterm(big),
        propagated: true,
    }
}

/// A `last(i.idx)` formula over one free node leaf.
fn last_formula(idx: u64) -> Guarded {
    use crate::atom::ProtoAtom;
    use tamarin_term::lterm::{BVar, LSort, LVar};
    use tamarin_term::vterm::var_term;
    Guarded::Atom(ProtoAtom::Last(var_term(BVar::Free(LVar::new(
        "i",
        LSort::Node,
        idx,
    )))))
}

/// A system carrying a distinct variable in every field of the Haskell record
/// (System.hs).  Each multi-element field is filled in the REVERSE of
/// its `Data.Set` / `Data.Map` order, so a walk that reads the stored `Vec`
/// order instead of the container order comes out backwards.
fn one_variable_per_field_system() -> System {
    let mut s = System::empty();
    s.content_mut().nodes = Arc::new(vec![
        (nvar(20), rule_holding(mterm(21))),
        (nvar(10), rule_holding(mterm(11))),
    ]);
    s.content_mut().edges = vec![
        Edge {
            src: (nvar(32), ConcIdx(0)),
            tgt: (nvar(33), PremIdx(0)),
        },
        Edge {
            src: (nvar(30), ConcIdx(0)),
            tgt: (nvar(31), PremIdx(0)),
        },
    ];
    s.content_mut().less_atoms = vec![
        LessAtom::new(nvar(42), nvar(43), Reason::Fresh),
        LessAtom::new(nvar(40), nvar(41), Reason::Fresh),
    ];
    s.content_mut().last_atom = Some(nvar(50));
    {
        let st = s.subterm_store_mut();
        // The negative subterms carry the HIGHEST indices of the store, so the
        // sequence tells `negSt <> st <> solvedSt` (SubtermStore.hs)
        // apart from any index-ordered walk.
        st.neg_subterms = SortedPairSet::rebuild_from(vec![(mterm(90), mterm(91))]);
        st.old_neg_subterms = SortedPairSet::rebuild_from(vec![(mterm(98), mterm(99))]);
        st.subterms = vec![subterm_constraint(72, 73), subterm_constraint(70, 71)];
        st.solved_subterms = vec![subterm_constraint(80, 81)];
    }
    {
        let es = s.eq_store_mut();
        es.subst = Subst::from_list(vec![(mvar(102), mterm(103)), (mvar(100), mterm(101))]);
        es.conj = vec![EqDisj {
            split_id: SplitId(0),
            substs: vec![
                SubstVFresh::from_list(vec![(mvar(112), mterm(113))]),
                SubstVFresh::from_list(vec![(mvar(110), mterm(111))]),
            ]
            .into(),
        }];
    }
    s.content_mut().formulas = vec![Arc::new(last_formula(121)), Arc::new(last_formula(120))];
    s.content_mut().solved_formulas = vec![Arc::new(last_formula(130))];
    s.content_mut().lemmas = vec![Arc::new(last_formula(140))];
    s.content_mut().goals = Arc::new(vec![
        (
            Goal::Chain((nvar(160), ConcIdx(0)), (nvar(161), PremIdx(0))),
            GoalStatus::default(),
        ),
        (
            Goal::Action(
                nvar(150),
                LNFact::new(crate::fact::FactTag::Out, vec![mterm(151)]),
            ),
            GoalStatus::default(),
        ),
    ]);
    s
}

/// `instance HasFrees System`'s fold (System.hs) over the record at
/// System.hs: the ten variable-bearing fields in declaration order,
/// each `Data.Set` / `Data.Map` field in its container order rather than in
/// the port's insertion order.  `old_neg_subterms` and the domain-only rule
/// for the equation store's disjunctions show up as the two gaps in the
/// sequence.
#[test]
fn for_each_free_walks_fields_in_system_hs_order() {
    let s = one_variable_per_field_system();
    assert_eq!(
        frees_list(&s),
        vec![
            // sNodes: ascending NodeId, each id before its rule's variables.
            nvar(10),
            mvar(11),
            nvar(20),
            mvar(21),
            // sEdges: source before target, atoms in `Ord Edge` order.
            nvar(30),
            nvar(31),
            nvar(32),
            nvar(33),
            // sLessAtoms: smaller before larger, atoms in `Ord LessAtom` order.
            nvar(40),
            nvar(41),
            nvar(42),
            nvar(43),
            // sLastAtom.
            nvar(50),
            // sSubtermStore: negative, then positive, then solved; the two
            // `Vec`-backed halves by `(small, big)`.  `old_neg_subterms`
            // (x.98, x.99) is not walked.
            mvar(90),
            mvar(91),
            mvar(70),
            mvar(71),
            mvar(72),
            mvar(73),
            mvar(80),
            mvar(81),
            // sEqStore: the free substitution's keys and ranges in ascending
            // key order, then the disjunctions — each in `Ord LNSubstVFresh`
            // order and contributing its DOMAIN only, so x.111 and x.113 are
            // not walked.
            mvar(100),
            mvar(101),
            mvar(102),
            mvar(103),
            mvar(110),
            mvar(112),
            // sFormulas, sSolvedFormulas, sLemmas: each store by `Ord Guarded`.
            nvar(120),
            nvar(121),
            nvar(130),
            nvar(140),
            // sGoals: ascending `Ord Goal`, so the Action goal precedes the
            // Chain one that is stored first.
            nvar(150),
            mvar(151),
            nvar(160),
            nvar(161),
        ]
    );
}

/// `instance HasFrees System`'s map (System.hs) rebuilds each
/// `Vec`-backed field where it stands, where HS re-establishes the container
/// with `S.fromList` / `M.fromList` (LTerm.hs, LTerm.hs).  The ranges
/// of the equation store's disjunctions and `old_neg_subterms` are carried
/// over untouched.
#[test]
fn map_free_keeps_storage_order_and_conj_ranges() {
    let mapped = one_variable_per_field_system()
        .map_free(&mut |v: LVar| LVar::new(v.name, v.sort, v.idx + 1000));
    let node_ids: Vec<u64> = mapped.nodes.iter().map(|(id, _)| id.idx).collect();
    assert_eq!(node_ids, vec![1020, 1010]);
    let edge_srcs: Vec<u64> = mapped.edges.iter().map(|e| e.src.0.idx).collect();
    assert_eq!(edge_srcs, vec![1032, 1030]);
    let less: Vec<u64> = mapped.less_atoms.iter().map(|l| l.smaller.idx).collect();
    assert_eq!(less, vec![1042, 1040]);
    assert_eq!(
        *mapped.formulas[0],
        last_formula(1121),
        "the formula store keeps its insertion order"
    );
    assert!(
        matches!(mapped.goals[0].0, Goal::Chain(..)),
        "the goal store keeps its insertion order"
    );
    let subterms: Vec<u64> = mapped
        .subterm_store
        .subterms
        .iter()
        .map(|c| match &c.small {
            Term::Lit(Lit::Var(v)) => v.idx,
            _ => unreachable!("the fixture stores variable terms"),
        })
        .collect();
    assert_eq!(subterms, vec![1072, 1070]);
    assert!(
        mapped.subterm_store.subterms.iter().all(|c| c.propagated),
        "the propagated marker is carried over"
    );
    assert_eq!(
        mapped.subterm_store.old_neg_subterms,
        SortedPairSet::rebuild_from(vec![(mterm(98), mterm(99))])
    );
    assert_eq!(
        mapped.eq_store().conj[0].substs[0].to_list(),
        vec![(mvar(1110), mterm(111))],
        "a disjunction rebuilds set order while keeping its ranges"
    );
}

/// The map's epilogue: both max-var-idx caches are invalidated (a rewrite may
/// LOWER a maximum, and a stale-high cache would seed fresh indices above the
/// ones Haskell picks) and every stamp is fresh, so no inherited no-op verdict
/// survives.
#[test]
fn map_free_mints_stamps_and_invalidates_both_caches() {
    use crate::constraint::solver::reduction::{bounds_max, bounds_max_uncached};
    let s = one_variable_per_field_system();
    // Populate both caches with the pre-map maximum, and set the marker.
    let before = bounds_max(&s);
    assert!(s.max_var_idx_cache.get().is_some());
    assert!(s.node_max_cache.get().is_some());
    s.record_subst_marker();
    let content_stamp = s.content_stamp.get();
    let subst_stamp = s.subst_stamp.get();

    let mapped = s.map_free(&mut |v: LVar| LVar::new(v.name, v.sort, v.idx - 5));
    assert!(mapped.max_var_idx_cache.get().is_none());
    assert!(mapped.node_max_cache.get().is_none());
    assert_ne!(mapped.content_stamp.get(), content_stamp);
    assert_ne!(mapped.subst_stamp.get(), subst_stamp);
    assert!(mapped.subst_applied_marker.get().is_none());

    let uncached = bounds_max_uncached(&mapped);
    assert!(uncached < before, "the rename lowers the maximum");
    assert_eq!(
        bounds_max(&mapped),
        uncached,
        "a stale cache would report {before}"
    );
}

/// `bounds_max` (reduction.rs) is a hand-written twin of this fold, kept for
/// its static dispatch on the solver's hot path.  Lifting any one variable the
/// instance walks above all the others lifts the twin's maximum with it, so
/// the two cover the same fields.  A disjunction goal is the exception the
/// twin makes on purpose: the variables under a disjunction do not raise the
/// fresh-index floor.
#[test]
fn bounds_max_covers_every_field_except_disj_goals() {
    use crate::constraint::solver::reduction::bounds_max_uncached;
    const ABOVE_ALL: u64 = 10_000;
    let walked = frees(&one_variable_per_field_system());
    for v in &walked {
        let bumped = one_variable_per_field_system().map_free(&mut |w: LVar| {
            if w == *v {
                LVar::new(w.name, w.sort, ABOVE_ALL)
            } else {
                w
            }
        });
        assert_eq!(
            bounds_max_uncached(&bumped),
            ABOVE_ALL,
            "the twin does not reach {v:?}"
        );
    }

    let top = walked.last().expect("the fixture carries variables").idx;
    let mut with_disj = one_variable_per_field_system();
    let mut goals = (*with_disj.goals).clone();
    goals.push((
        Goal::Disj(Disj::new(vec![last_formula(ABOVE_ALL)])),
        GoalStatus::default(),
    ));
    with_disj.content_mut().goals = Arc::new(goals);
    assert!(
        frees_list(&with_disj).contains(&nvar(ABOVE_ALL)),
        "the instance reaches a disjunction goal's formulas"
    );
    assert_eq!(
        bounds_max_uncached(&with_disj),
        top,
        "the twin skips a disjunction goal"
    );
}

/// HS derives `Ord GoalStatus` over `_gsSolved`, `_gsNr`, `_gsLoopBreaker`
/// (System.hs).  The port declares `looping` first, so a pair whose
/// `solved` and `looping` disagree in opposite directions settles on
/// `solved`.
#[test]
fn goal_status_ord_follows_the_hs_field_order() {
    let looping_and_unsolved = GoalStatus {
        looping: true,
        solved: false,
        nr: 0,
    };
    let solved_and_not_looping = GoalStatus {
        looping: false,
        solved: true,
        nr: 0,
    };
    assert_eq!(
        looping_and_unsolved.cmp(&solved_and_not_looping),
        std::cmp::Ordering::Less
    );
}

#[test]
fn goal_status_merge_preserves_flags_and_oldest_age() {
    let mut status = GoalStatus {
        solved: true,
        looping: false,
        nr: 7,
    };
    let incoming = GoalStatus {
        solved: false,
        looping: true,
        nr: 3,
    };
    assert!(status.merge_from(&incoming));
    assert_eq!(
        status,
        GoalStatus {
            solved: true,
            looping: true,
            nr: 3,
        }
    );
    assert!(!status.merge_from(&incoming));
}

#[test]
fn goal_status_merge_is_associative_commutative_and_idempotent() {
    let mut statuses = Vec::new();
    for solved in [false, true] {
        for looping in [false, true] {
            for nr in [0, 3, u64::MAX] {
                statuses.push(GoalStatus {
                    solved,
                    looping,
                    nr,
                });
            }
        }
    }
    for a in &statuses {
        assert!(!a.clone().merge_from(a));
        for b in &statuses {
            let mut ab = a.clone();
            let changed = ab.merge_from(b);
            assert_eq!(changed, ab != *a);
            let mut ba = b.clone();
            ba.merge_from(a);
            assert_eq!(ab, ba);
            for c in &statuses {
                let mut left = ab.clone();
                left.merge_from(c);
                let mut bc = b.clone();
                bc.merge_from(c);
                let mut right = a.clone();
                right.merge_from(&bc);
                assert_eq!(left, right);
            }
        }
    }
}

/// HS `alwaysBefore sys i j` is reachability in `rawLessRel`, whose
/// `reachableSet [i]` contains `i`: a node is always before itself.
#[test]
fn always_before_is_reflexive_reachability() {
    use crate::constraint::constraints::Reason;
    let mut s = System::empty();
    let n = |i| node_id("i", i);
    s.add_less(LessAtom::new(n(1), n(2), Reason::Formula));
    let adj = s.build_always_before_adj();
    assert!(s.always_before_with(&adj, &n(1), &n(1)));
    assert!(s.always_before_with(&adj, &n(1), &n(2)));
    assert!(!s.always_before_with(&adj, &n(2), &n(1)));
}

/// A pool of goals for the [`GoalIndex`] tests in which many distinct goals
/// share a shallow key: actions and premises at one node with one tag but
/// different terms, and disjunctions of one length.
fn goal_index_pool() -> Vec<Goal> {
    use crate::constraint::constraints::Disj;
    use crate::guarded::{gfalse, gtrue, Guarded};
    use crate::rule::{ConcIdx, PremIdx};
    use tamarin_term::lterm::pub_term;
    let msg = |n: &str| pub_term::<LVar>(n);
    let mut pool = Vec::new();
    for node in [node_id("i", 0), node_id("j", 1)] {
        for t in ["a", "b", "c"] {
            pool.push(Goal::Action(node, crate::fact::ku_fact(msg(t))));
            pool.push(Goal::Action(node, crate::fact::out_fact(msg(t))));
            pool.push(Goal::Premise(
                (node, PremIdx(0)),
                crate::fact::ku_fact(msg(t)),
            ));
        }
        pool.push(Goal::Premise(
            (node, PremIdx(1)),
            crate::fact::ku_fact(msg("a")),
        ));
        pool.push(Goal::Chain(
            (node, ConcIdx(0)),
            (node_id("k", 2), PremIdx(0)),
        ));
    }
    for id in 0..3 {
        pool.push(Goal::Split(crate::tools::equation_store::SplitId(id)));
    }
    let disj = |alts: Vec<Guarded>| Goal::Disj(Disj::new(alts));
    pool.push(disj(vec![gtrue()]));
    pool.push(disj(vec![gfalse()]));
    pool.push(disj(vec![gtrue(), gfalse()]));
    pool.push(Goal::Subterm((msg("a"), msg("b"))));
    pool.push(Goal::Subterm((msg("b"), msg("a"))));
    pool
}

/// Equal goals get equal keys, also when built independently.
#[test]
fn goal_index_key_agrees_with_goal_equality() {
    let (a, b) = (goal_index_pool(), goal_index_pool());
    for (x, y) in a.iter().zip(&b) {
        assert_eq!(GoalIndex::key(x), GoalIndex::key(y), "{x:?}");
    }
    for x in &a {
        for y in &a {
            if x == y {
                assert_eq!(GoalIndex::key(x), GoalIndex::key(y));
            }
        }
    }
}

/// Against stores built by pseudo-random appends from the pool — duplicates
/// included, so the first-match rule is exercised — `GoalIndex::position`
/// answers what the linear `position` answers for every pool goal, whether
/// the index was built whole, kept up by `push`, or caught up by `sync`.
#[test]
fn goal_index_position_is_the_linear_position() {
    let pool = goal_index_pool();
    let mut state: u64 = 0x2545_f491_4f6c_dd1d;
    let mut rand = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    for _ in 0..200 {
        let len = rand(3 * pool.len());
        let mut goals: Vec<(Goal, GoalStatus)> = Vec::new();
        let mut pushed = GoalIndex::default();
        let mut synced = GoalIndex::default();
        for step in 0..len {
            let g = pool[rand(pool.len())].clone();
            pushed.push(GoalIndex::key(&g));
            goals.push((g, GoalStatus::default()));
            if step % 3 == 0 {
                synced.sync(&goals);
            }
        }
        synced.sync(&goals);
        let whole = GoalIndex::new(&goals);
        for g in &pool {
            let expected = goals.iter().position(|(k, _)| k == g);
            let key = GoalIndex::key(g);
            assert_eq!(whole.position(&goals, g, key), expected, "{g:?}");
            assert_eq!(pushed.position(&goals, g, key), expected, "{g:?}");
            assert_eq!(synced.position(&goals, g, key), expected, "{g:?}");
        }
    }
}

/// `insert_goal_statuses` leaves the system `insert_goal_status` one entry at
/// a time leaves: same goals in the same order, same statuses and counter.
#[test]
fn insert_goal_statuses_is_insert_goal_status_in_turn() {
    let pool = goal_index_pool();
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut rand = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    for _ in 0..200 {
        let mut base = System::empty();
        for _ in 0..rand(pool.len()) {
            let status = GoalStatus {
                looping: rand(2) == 0,
                solved: rand(2) == 0,
                nr: 0,
            };
            base.insert_goal_status(pool[rand(pool.len())].clone(), status);
        }
        let entries: Vec<(Goal, GoalStatus)> = (0..rand(2 * pool.len()))
            .map(|_| {
                let status = GoalStatus {
                    looping: rand(2) == 0,
                    solved: rand(2) == 0,
                    nr: rand(5) as u64,
                };
                (pool[rand(pool.len())].clone(), status)
            })
            .collect();
        let mut one_by_one = base.clone();
        for (g, st) in &entries {
            one_by_one.insert_goal_status(g.clone(), st.clone());
        }
        let mut batched = base.clone();
        batched.insert_goal_statuses(&entries);
        assert_eq!(*batched.goals, *one_by_one.goals);
        assert_eq!(batched.next_goal_nr, one_by_one.next_goal_nr);
    }
}

/// `ReachingSets` answers what `always_before_with` answers, for every source
/// and target of pseudo-random relations on six nodes (cycles, self-loops,
/// duplicate atoms and edges, isolated nodes, a node outside the relation,
/// repeated sources), except a source asked about itself, which the
/// reachability guard skips.
#[test]
fn reaching_sets_answer_always_before_with() {
    use crate::constraint::constraints::{Edge, Reason};
    use crate::rule::{ConcIdx, PremIdx};
    let nodes: Vec<NodeId> = (0..7).map(|i| node_id("n", i)).collect();
    let mut state: u64 = 0x5851_f42d_4c95_7f2d;
    let mut rand = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    for _ in 0..500 {
        let mut s = System::empty();
        // Node 6 never appears in the relation.
        for _ in 0..rand(10) {
            let (a, b) = (nodes[rand(6)], nodes[rand(6)]);
            s.add_less(LessAtom::new(a, b, Reason::Formula));
        }
        for _ in 0..rand(6) {
            let (a, b) = (nodes[rand(6)], nodes[rand(6)]);
            s.add_edge(Edge {
                src: (a, ConcIdx(0)),
                tgt: (b, PremIdx(rand(2))),
            });
        }
        let adj = s.build_always_before_adj();
        let sources: Vec<NodeId> = (0..rand(10)).map(|_| nodes[rand(7)]).collect();
        let mut reaching = ReachingSets::new(&adj, &sources);
        // Twice over the targets: the second pass reads the stored rows.
        for _ in 0..2 {
            for k in &nodes {
                let row = reaching.row(k).to_vec();
                assert_eq!(row.len(), sources.len());
                for (j, reaches) in sources.iter().zip(row) {
                    if j != k {
                        assert_eq!(
                            reaches,
                            s.always_before_with(&adj, j, k),
                            "{j:?} < {k:?} in {:?}",
                            adj.map()
                        );
                    }
                }
            }
        }
    }
}

/// `DenseBefore` answers what `always_before_with` and `reachable_set_adj`
/// answer, for every pair of nodes of pseudo-random relations on six nodes
/// built from less atoms, edges and unsolved chains (cycles, self-loops,
/// duplicates, isolated nodes, a node outside the relation), with every
/// query asked twice so that the reused search state is exercised.
#[test]
fn dense_before_answers_always_before_with() {
    use crate::constraint::constraints::{Edge, Goal, Reason};
    use crate::constraint::solver::goals::reachable_set_adj;
    use crate::rule::{ConcIdx, PremIdx};
    let nodes: Vec<NodeId> = (0..7).map(|i| node_id("n", i)).collect();
    let mut state: u64 = 0x2545_f491_4f6c_dd1d;
    let mut rand = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    for _ in 0..500 {
        let mut s = System::empty();
        // Node 6 never appears in the relation.
        for _ in 0..rand(10) {
            let (a, b) = (nodes[rand(6)], nodes[rand(6)]);
            s.add_less(LessAtom::new(a, b, Reason::Formula));
        }
        for _ in 0..rand(6) {
            let (a, b) = (nodes[rand(6)], nodes[rand(6)]);
            s.add_edge(Edge {
                src: (a, ConcIdx(0)),
                tgt: (b, PremIdx(rand(2))),
            });
        }
        let chains: Vec<_> = (0..rand(3))
            .map(|_| {
                let (a, b) = (nodes[rand(6)], nodes[rand(6)]);
                let status = crate::constraint::system::GoalStatus {
                    solved: rand(3) == 0,
                    ..Default::default()
                };
                (Goal::Chain((a, ConcIdx(0)), (b, PremIdx(0))), status)
            })
            .collect();
        s.content_mut().goals = std::sync::Arc::new(chains);
        let adj = s.build_always_before_adj();
        let dense = DenseBefore::new(&s);
        for _ in 0..2 {
            for j in &nodes {
                for k in &nodes {
                    assert_eq!(
                        dense.always_before(j, k),
                        s.always_before_with(&adj, j, k),
                        "{j:?} < {k:?} in {:?}",
                        adj.map()
                    );
                }
                let after = reachable_set_adj(adj.map(), j, false);
                for k in &nodes {
                    assert_eq!(dense.any_after(j, |m| m == k), after.contains(k));
                }
                assert_eq!(dense.any_after(j, |_| true), !after.is_empty());
            }
        }
    }
}

/// A run of `add_less_indexed` through one `build_less_index` leaves the
/// atoms (order and reasons) a run of `add_less` leaves, and appends exactly
/// where `add_less` grows the list: pseudo-random atoms over five nodes,
/// repeated pairs with other reasons (which overwrite in place) included.
#[test]
fn add_less_indexed_is_add_less_in_turn() {
    use crate::constraint::constraints::{LessAtom, Reason};
    let nodes: Vec<NodeId> = (0..5).map(|i| node_id("n", i)).collect();
    let reasons = [
        Reason::Formula,
        Reason::InjectiveFacts,
        Reason::Fresh,
        Reason::Adversary,
        Reason::NormalForm,
    ];
    let mut state: u64 = 0x6a09_e667_f3bc_c908;
    let mut rand = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    for _ in 0..300 {
        let mut atoms: Vec<LessAtom> = (0..rand(32))
            .map(|_| LessAtom::new(nodes[rand(5)], nodes[rand(5)], reasons[rand(5)]))
            .collect();
        let added = atoms.split_off(rand(atoms.len() + 1));
        let mut base = System::empty();
        for l in atoms {
            base.add_less(l);
        }
        let mut linear = base.clone();
        let mut indexed = base.clone();
        let mut index = indexed.build_less_index();
        for l in &added {
            let before = linear.less_atoms.len();
            linear.add_less(l.clone());
            let appended = indexed.add_less_indexed(l.clone(), &mut index);
            assert_eq!(appended, linear.less_atoms.len() != before);
        }
        let reasons_of = |s: &System| -> Vec<(NodeId, NodeId, Reason)> {
            s.less_atoms
                .iter()
                .map(|la| (la.smaller, la.larger, la.reason))
                .collect()
        };
        assert_eq!(reasons_of(&indexed), reasons_of(&linear));
    }
}

/// `sort_distinct_goals` answers `true` exactly when sorting the goals and
/// merging equal ones (the rebuild of a substitution pass that rewrites no
/// goal) merges nothing, and then leaves the goals that rebuild leaves:
/// pseudo-random goal lists from the pool, in any order, with duplicates and
/// random statuses.
#[test]
fn sort_distinct_goals_is_the_rebuild_that_merges_nothing() {
    let pool = goal_index_pool();
    let mut state: u64 = 0xbb67_ae85_84ca_a73b;
    let mut rand = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    let (mut distinct, mut merged) = (0, 0);
    for round in 0..400 {
        let len = rand(pool.len() + 4);
        let mut goals: Vec<(Goal, GoalStatus)> = (0..len)
            .map(|_| {
                let status = GoalStatus {
                    looping: rand(2) == 0,
                    solved: rand(2) == 0,
                    nr: rand(9) as u64,
                };
                (pool[rand(pool.len())].clone(), status)
            })
            .collect();
        if round % 3 == 0 {
            goals.sort_by(|a, b| a.0.cmp(&b.0));
        }
        // The rebuild: stable sort by goal, then merge equal goals into the
        // first.
        let mut expected = goals.clone();
        expected.sort_by(|a, b| a.0.cmp(&b.0));
        let mut rebuilt: Vec<(Goal, GoalStatus)> = Vec::new();
        let mut any_merge = false;
        for (g, st) in expected {
            match rebuilt.iter_mut().find(|(k, _)| *k == g) {
                Some((_, kept)) => {
                    kept.merge_from(&st);
                    any_merge = true;
                }
                None => rebuilt.push((g, st)),
            }
        }
        let mut sys = System::empty();
        *sys.goals_mut() = goals;
        let answer = sys.sort_distinct_goals();
        assert_eq!(answer, !any_merge);
        if answer {
            distinct += 1;
            assert_eq!(*sys.goals, rebuilt);
        } else {
            merged += 1;
        }
    }
    assert!(distinct > 0 && merged > 0, "{distinct} {merged}");
}
