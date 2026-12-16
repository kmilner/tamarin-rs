// Currently GPL 3.0; see README.md for licensing details.

use super::*;
use crate::fact::{proto_fact, Multiplicity};
use tamarin_term::lterm::{LSort, LVar};
use tamarin_term::vterm::var_term;

fn act(node: u64, x: u64) -> (NodeId, LNFact) {
    (
        LVar::new("i", LSort::Node, node),
        proto_fact(
            Multiplicity::Linear,
            "A",
            vec![var_term(LVar::new("x", LSort::Msg, x))],
        ),
    )
}

fn refs(actions: &[(NodeId, LNFact)]) -> Vec<(NodeId, &LNFact)> {
    actions.iter().map(|(i, f)| (*i, f)).collect()
}

fn eq_formula(n: u64) -> Guarded {
    Guarded::Atom(crate::guarded::lift_free_atom(
        &crate::atom::ProtoAtom::EqE(
            var_term(LVar::new("x", LSort::Msg, n)),
            var_term(LVar::new("x", LSort::Msg, n)),
        ),
    ))
}

#[test]
fn slot_sets_hold_what_was_inserted() {
    let mut s = Slots::default();
    for k in [0, 63, 64, 200] {
        s.insert(k);
    }
    for k in 0..256 {
        assert_eq!(s.contains(k), [0, 63, 64, 200].contains(&k), "{k}");
    }
}

/// Equal actions keep their slot across runs wherever they stand, and an
/// action is new to a universal exactly when it was absent the last time
/// that universal was enumerated.
#[test]
fn actions_keep_their_slots_and_novelty_is_per_universal() {
    let first = [act(0, 0), act(1, 1), act(2, 2)];
    let universal = Arc::new(crate::guarded::gtrue());
    let mut run = RecordRun::new(None, &refs(&first), &[], &[]);
    assert_eq!(run.slots, vec![0, 1, 2]);
    let plan = run.plan(&universal, &refs(&first));
    assert!(plan.novelty.is_none());
    run.enumerated(&universal, plan.carried, Vec::new(), true);
    let record = run.finish(&refs(&first), |_| false);

    let second = [act(2, 2), act(1, 5), act(1, 1), act(2, 2)];
    let mut run = RecordRun::new(Some(&record), &refs(&second), &[], &[]);
    assert_eq!(run.slots, vec![2, 3, 1, 2]);
    let novelty = run
        .plan(&universal, &refs(&second))
        .novelty
        .expect("nothing to check");
    assert_eq!(novelty.is_new, vec![false, true, false, false]);
    // A formula the record does not know is enumerated in full.
    let other = Arc::new(eq_formula(9));
    assert!(run.plan(&other, &refs(&second)).novelty.is_none());
    run.enumerated(&universal, Vec::new(), Vec::new(), true);
    let record = run.finish(&refs(&second), |_| false);

    // Slot 0 (absent last time) is new again.
    let third = [act(0, 0), act(1, 5)];
    let mut run = RecordRun::new(Some(&record), &refs(&third), &[], &[]);
    assert_eq!(run.slots, vec![0, 3]);
    let novelty = run.plan(&universal, &refs(&third)).novelty.unwrap();
    assert_eq!(novelty.is_new, vec![true, false]);
}

/// The leaves a run would skip must be stored; leaves using an action that
/// is gone or was not seen are dropped, not checked; an inexact universal
/// is enumerated in full; universals a run leaves out stay recorded only
/// while kept.
#[test]
fn plans_check_the_leaves_they_skip() {
    let actions = [act(0, 0), act(1, 1)];
    let universal = Arc::new(crate::guarded::gtrue());
    let record = |exact: bool| {
        let mut run = RecordRun::new(None, &refs(&actions), &[], &[]);
        let leaves = vec![
            Leaf::new(&eq_formula(0), vec![0].into(), None),
            Leaf::new(&eq_formula(1), vec![1, 0].into(), None),
            Leaf::new(&eq_formula(2), Vec::new().into(), None),
        ];
        run.enumerated(&universal, Vec::new(), leaves, exact);
        run.finish(&refs(&actions), |_| false)
    };
    let stored =
        |ns: &[u64]| -> Vec<Arc<Guarded>> { ns.iter().map(|&n| Arc::new(eq_formula(n))).collect() };
    // Only action 0 remains: leaf 1 is dropped, leaves 0 and 2 are checked.
    let now = [act(0, 0)];
    let rec = record(true);
    let formulas = stored(&[0]);
    let solved = stored(&[2]);
    let mut run = RecordRun::new(Some(&rec), &refs(&now), &formulas, &solved);
    let plan = run.plan(&universal, &refs(&now));
    assert!(plan.novelty.is_some());
    let carried: Vec<&Leaf> = plan.carried.iter().flat_map(|c| c.iter()).collect();
    assert_eq!(carried.len(), 2);
    assert!(carried.iter().all(|l| l.stored.get().is_some()));
    let formulas = stored(&[0]);
    let mut run = RecordRun::new(Some(&rec), &refs(&now), &formulas, &[]);
    assert!(run.plan(&universal, &refs(&now)).novelty.is_none());
    let formulas = stored(&[0, 1, 2]);
    let rec = record(false);
    let mut run = RecordRun::new(Some(&rec), &refs(&now), &formulas, &[]);
    assert!(run.plan(&universal, &refs(&now)).novelty.is_none());
    // Left out of a run: kept or dropped.
    let rec = record(true);
    for keep in [true, false] {
        let run = RecordRun::new(Some(&rec), &refs(&now), &formulas, &[]);
        let next = run.finish(&refs(&now), |_| keep);
        let mut run = RecordRun::new(Some(&next), &refs(&now), &formulas, &[]);
        assert_eq!(run.plan(&universal, &refs(&now)).novelty.is_some(), keep);
    }
}
