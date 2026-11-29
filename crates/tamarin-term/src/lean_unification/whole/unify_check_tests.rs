//! The rows of a proposed family of unifiers, and the export's verdicts on
//! them.
use super::*;
use crate::function_symbols::AcSym;
use crate::lterm::{pub_term, LSort};
use crate::maude_sig::{nat_maude_sig, xor_maude_sig, MaudeSig};
use crate::term::f_app_ac;
use std::time::{Duration, Instant};
use tamarin_utils::cancellation::{CancellationGuard, CancellationToken};

fn theory(sig: &MaudeSig) -> Arc<Theory> {
    Arc::new(Theory::new(sig).expect("a signature the description expresses"))
}

fn var(name: &str, sort: LSort, idx: u64) -> LNTerm {
    Term::Lit(Lit::Var(LVar::new(name, sort, idx)))
}

fn lvar(name: &str, sort: LSort, idx: u64) -> LVar {
    LVar::new(name, sort, idx)
}

fn xor(args: Vec<LNTerm>) -> LNTerm {
    f_app_ac(AcSym::Xor, args)
}

/// `x0 + x1 =? x2 + x3` with `x0, x1 : Fresh` and `x2, x3 : Msg`, the query
/// of the export's own tests: two unifiers, neither an instance of the other.
fn sums() -> Vec<Equal<LNTerm>> {
    vec![Equal::new(
        xor(vec![var("x", LSort::Fresh, 0), var("x", LSort::Fresh, 1)]),
        xor(vec![var("x", LSort::Msg, 2), var("x", LSort::Msg, 3)]),
    )]
}

/// The total unifier's family of `eqs`, as proved-only reads it without
/// proposed names.
fn total(theory: &Arc<Theory>, eqs: &[Equal<LNTerm>]) -> Substitutions {
    let (family, _) = crate::lean_unification::total_unify(theory, eqs, None, 0).unwrap();
    let mut family = family.unwrap().named(None, None).unwrap();
    for member in &mut family {
        member.sort_unstable_by_key(|(v, _)| *v);
    }
    family
}

fn verdict(theory: &Arc<Theory>, eqs: &[Equal<LNTerm>], family: &Substitutions) -> UnifyCheck {
    let proposal = propose(theory, eqs, family)
        .unwrap()
        .expect("a family that can be written");
    let hints = proposal.hints(&total(theory, eqs)).unwrap();
    proposal.check(&hints, None, 0).unwrap().0
}

/// Every variable of the request has a row under its own identifier and
/// sort, an unbound one as itself; the variables of a range are numbered
/// from the number of the request's variables on; and the rows read back to
/// the family proposed, which is the family the proposal hands out.
#[test]
fn the_rows_sent_read_back_to_the_family_returned() {
    let theory = theory(&xor_maude_sig());
    let (x, y) = (lvar("x", LSort::Msg, 0), lvar("y", LSort::Msg, 0));
    let eqs = vec![Equal::new(
        xor(vec![Term::Lit(Lit::Var(x)), pub_term("a")]),
        xor(vec![pub_term("b"), Term::Lit(Lit::Var(y))]),
    )];
    let w = var("w", LSort::Msg, 9);
    let v = var("v", LSort::Fresh, 9);
    // Bindings in the order of their variables, as a family is listed.
    let family: Substitutions = vec![
        vec![(x, xor(vec![pub_term("a"), pub_term("b"), w.clone()]))],
        vec![(x, xor(vec![v.clone(), w.clone()])), (y, v.clone())],
    ];
    let proposal = propose(&theory, &eqs, &family).unwrap().unwrap();
    assert_eq!(proposal.family(), &family);
    // The request's variables are x (0) and y (1), its names a (0) and b (1).
    let (xor_kind, xor_id) = theory.encode(FunSym::Ac(AcSym::Xor), 2).unwrap();
    assert_eq!(
        proposal.rows(),
        &[
            vec![],
            // w is 2, the first identifier above the request's.
            vec![0, 2, 1, 0, 0, 1, 1, 0, xor_kind, xor_id, 2, 0, 2, 2, xor_kind, xor_id, 2],
            // y is unbound: y ↦ y.
            vec![1, 2, 0, 1, 2],
            vec![],
            // v is 2 and w is 3 in this member.
            vec![0, 2, 0, 2, 1, 0, 3, 2, xor_kind, xor_id, 2],
            vec![1, 2, 0, 2, 1],
        ]
    );
    assert_eq!(proposal.into_family(), family);
}

/// A member whose range names a variable of the request, or whose domain
/// has a variable outside it, is not written: the prover would read the
/// first variable as fresh, and the export says nothing of the second.
#[test]
fn a_family_the_two_readings_disagree_on_is_not_proposed() {
    let theory = theory(&xor_maude_sig());
    let eqs = sums();
    let request = |idx| lvar("x", if idx < 2 { LSort::Fresh } else { LSort::Msg }, idx);
    let w = var("w", LSort::Fresh, 7);
    let shared_range: Substitutions = vec![vec![
        (request(2), var("x", LSort::Fresh, 0)),
        (request(3), var("x", LSort::Fresh, 1)),
    ]];
    assert!(propose(&theory, &eqs, &shared_range).unwrap().is_none());
    let outside: Substitutions = vec![vec![(lvar("z", LSort::Msg, 0), w)]];
    assert!(propose(&theory, &eqs, &outside).unwrap().is_none());
}

/// The total unifier's own family is accepted, in its order or another; a
/// family without one of its two members is refused for the member it does
/// not cover, and one with a member that is no unifier for that member.
#[test]
fn the_check_accepts_complete_families_and_names_what_it_refuses() {
    let theory = theory(&xor_maude_sig());
    let eqs = sums();
    let proved = total(&theory, &eqs);
    assert_eq!(proved.len(), 2, "{proved:?}");
    assert_eq!(verdict(&theory, &eqs, &proved), UnifyCheck::Accepted);
    let reversed: Substitutions = proved.iter().rev().cloned().collect();
    assert_eq!(verdict(&theory, &eqs, &reversed), UnifyCheck::Accepted);
    let first: Substitutions = proved[..1].to_vec();
    assert_eq!(
        verdict(&theory, &eqs, &first),
        UnifyCheck::Refused {
            reason: 4,
            member: 1
        }
    );
    // x3 sent to the image of x2 makes the right side cancel.
    let mut broken = proved.clone();
    let image = broken[1][2].1.clone();
    broken[1][3].1 = image;
    assert_eq!(
        verdict(&theory, &eqs, &broken),
        UnifyCheck::Refused {
            reason: 3,
            member: 1
        }
    );
    // The store answers a repeat with the same verdict.
    let replies = UnifyReplies::default();
    let proposal = propose(&theory, &eqs, &first).unwrap().unwrap();
    let fresh = proposal.check(&[], Some(&replies), 0).unwrap();
    assert_eq!(
        fresh,
        (
            UnifyCheck::Refused {
                reason: 4,
                member: 1
            },
            false
        )
    );
    let stored = proposal.check(&[1, 1], Some(&replies), 0).unwrap();
    assert_eq!(
        stored,
        (
            UnifyCheck::Refused {
                reason: 4,
                member: 1
            },
            true
        )
    );
}

/// `i+i+i+i+j+j+j+n = l+l+l+m+m+m+k+k` over natural numbers, whose total
/// family the check lists and which runs for minutes when nothing stops it.
fn wide_sums() -> Vec<Equal<LNTerm>> {
    let sum = |names: &[&str]| {
        let mut terms = names.iter().rev().map(|name| var(name, LSort::Nat, 0));
        let last = terms.next().unwrap();
        terms.fold(last, |tail, head| crate::builtin::nat_plus(head, tail))
    };
    vec![Equal::new(
        sum(&["i", "i", "i", "i", "j", "j", "j", "n"]),
        sum(&["l", "l", "l", "m", "m", "m", "k", "k"]),
    )]
}

/// The check stops on a cancellation of its request and at its work bound,
/// with the error of each and no verdict.
#[test]
fn the_check_stops_when_cancelled_and_at_its_work_bound() {
    let theory = theory(&nat_maude_sig());
    let eqs = wide_sums();
    let proposal = propose(&theory, &eqs, &Vec::new()).unwrap().unwrap();
    {
        let token = CancellationToken::default();
        let _guard = CancellationGuard::new(Some(token.clone()));
        let canceller = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(300));
            token.request_cancel();
            Instant::now()
        });
        let result = proposal.check(&[], None, 0);
        let returned = Instant::now();
        let requested = canceller.join().unwrap();
        assert_eq!(result, Err(Error::Cancelled));
        assert!(returned.saturating_duration_since(requested) < Duration::from_secs(2));
    }
    let started = Instant::now();
    let result = proposal.check(&[], None, 1 << 20);
    assert_eq!(
        result,
        Err(Error::SearchBudget {
            operation: "unifier check",
            work: 1 << 20
        })
    );
    assert!(started.elapsed() < Duration::from_secs(10));
}
