//! The rows of a proposed family of unifiers, and the export's verdicts on
//! them.
use super::*;
use crate::function_symbols::AcSym;
use crate::lterm::{pub_term, HasFrees, LSort};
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

/// A member whose domain has a variable outside the request is not written:
/// the export says nothing of that variable, and the prover would bind it.
#[test]
fn a_member_that_binds_a_variable_outside_the_request_is_not_proposed() {
    let theory = theory(&xor_maude_sig());
    let eqs = sums();
    let outside: Substitutions = vec![vec![(lvar("z", LSort::Msg, 0), var("w", LSort::Fresh, 7))]];
    assert!(propose(&theory, &eqs, &outside).unwrap().is_none());
}

/// `x + y =? x + z` over messages: its one unifier equates `y` and `z` and
/// leaves `x` free.
fn shared_summand() -> Vec<Equal<LNTerm>> {
    vec![Equal::new(
        xor(vec![var("x", LSort::Msg, 0), var("y", LSort::Msg, 0)]),
        xor(vec![var("x", LSort::Msg, 0), var("z", LSort::Msg, 0)]),
    )]
}

/// A variable of a range spelled like a variable of the request is written
/// as a fresh one, as the prover reads it: `{y ↦ x, z ↦ x}` with `x`
/// unbound is the unifier `y = z = w` with `x` free, which the check
/// accepts, and the proposal hands out the family with the names it came
/// with.
#[test]
fn a_range_variable_spelled_as_a_request_variable_is_written_as_fresh() {
    let theory = theory(&xor_maude_sig());
    let eqs = shared_summand();
    let (x, y, z) = (
        lvar("x", LSort::Msg, 0),
        lvar("y", LSort::Msg, 0),
        lvar("z", LSort::Msg, 0),
    );
    let family: Substitutions = vec![vec![
        (y, Term::Lit(Lit::Var(x))),
        (z, Term::Lit(Lit::Var(x))),
    ]];
    let proposal = propose(&theory, &eqs, &family).unwrap().unwrap();
    // The request's variables are x (0), y (1) and z (2); the x of the
    // range is 3, the first identifier above them, and only x's own row
    // names x.
    assert_eq!(
        proposal.rows(),
        &[
            vec![],
            vec![0, 2, 0, 0, 2],
            vec![1, 2, 0, 3, 2],
            vec![2, 2, 0, 3, 2],
        ]
    );
    assert_eq!(proposal.family(), &family);
    let hints = proposal.hints(&total(&theory, &eqs)).unwrap();
    assert_eq!(
        proposal.check(&hints, None, 0).unwrap().0,
        UnifyCheck::Accepted
    );
    assert_eq!(proposal.into_family(), family);
    // The literal reading, y = z = x, is a unifier too but not a complete
    // set: written as a request variable it would be refused for the
    // proved member it does not cover. That is not what is sent.
}

/// The rows depend on a member only as the prover reads it: renaming the
/// variables of the ranges of the total unifier's family onto names of the
/// request's variables changes no row, the check accepts the renamed
/// family, and the rows read back to it, names and all.
#[test]
fn the_rows_read_back_to_the_family_whatever_its_range_is_called() {
    let theory = theory(&xor_maude_sig());
    let eqs = sums();
    let proved = total(&theory, &eqs);
    // The request's variables are x.0, x.1 : Fresh and x.2, x.3 : Msg.
    let renamed: Substitutions = proved
        .iter()
        .map(|member| {
            let mut names: FxHashMap<LVar, LVar> = FxHashMap::default();
            let (mut fresh, mut msg) = (0, 2);
            member
                .iter()
                .map(|(v, t)| {
                    let t = t.clone().map_free(&mut |w: LVar| {
                        *names.entry(w).or_insert_with(|| {
                            let next = if w.sort == LSort::Fresh {
                                &mut fresh
                            } else {
                                &mut msg
                            };
                            *next += 1;
                            lvar("x", w.sort, *next - 1)
                        })
                    });
                    (*v, t)
                })
                .collect()
        })
        .collect();
    assert_ne!(renamed, proved);
    assert!(renamed
        .iter()
        .flatten()
        .any(|(_, t)| crate::vterm::vars_vterm(t)
            .iter()
            .any(|w| w.idx < 4 && w.name == "x")));
    let original = propose(&theory, &eqs, &proved).unwrap().unwrap();
    let proposal = propose(&theory, &eqs, &renamed).unwrap().unwrap();
    assert_eq!(proposal.rows(), original.rows());
    assert_eq!(proposal.family(), &renamed);
    assert_eq!(verdict(&theory, &eqs, &renamed), UnifyCheck::Accepted);
    // The rows read back through the variables each member's rows were
    // written for. A row that names a variable of the request inside an
    // image is no row `propose` writes, and reads back to nothing.
    let mut written = Vec::new();
    let witnesses: Vec<Vec<LVar>> = renamed
        .iter()
        .map(|member| write_member(&proposal.packet, &theory, member, &mut written).unwrap())
        .collect();
    assert_eq!(written.as_slice(), proposal.rows());
    let read = read_family(&proposal.packet, &written, &witnesses).unwrap();
    assert_eq!(read.as_ref(), Some(&renamed));
    let variables = proposal.packet.variables.values();
    let mut tampered = false;
    'rows: for row in written.iter_mut() {
        let [id, s, tokens @ ..] = row.as_mut_slice() else {
            continue;
        };
        if *tokens == [0, *id, *s] {
            continue;
        }
        for token in tokens.as_chunks_mut::<3>().0 {
            if token[0] == 0 {
                // A variable of the request of that sort other than the
                // row's own, so the row is not read as unbound.
                let request = (0..variables.len())
                    .find(|&at| at as u64 != *id && sort_word(variables[at].sort) == token[2])
                    .unwrap();
                token[1] = request as u64;
                tampered = true;
                break 'rows;
            }
        }
    }
    assert!(tampered);
    assert_eq!(
        read_family(&proposal.packet, &written, &witnesses).unwrap(),
        None
    );
}

/// A member whose literal reading is a unifier but whose fresh reading is
/// not is refused: `{x.2 ↦ x.0, x.3 ↦ x.1}` with `x.0` and `x.1` unbound
/// reads literally as `x.0 + x.1 = x.0 + x.1`, but as the prover reads it,
/// `x.2` and `x.3` go to two fresh variables unrelated to `x.0` and `x.1`.
#[test]
fn a_member_whose_fresh_reading_is_no_unifier_is_refused() {
    let theory = theory(&xor_maude_sig());
    let eqs = sums();
    let request = |idx| lvar("x", if idx < 2 { LSort::Fresh } else { LSort::Msg }, idx);
    let literal: Substitutions = vec![vec![
        (request(2), var("x", LSort::Fresh, 0)),
        (request(3), var("x", LSort::Fresh, 1)),
    ]];
    let proposal = propose(&theory, &eqs, &literal).unwrap().unwrap();
    assert_eq!(proposal.family(), &literal);
    assert_eq!(
        verdict(&theory, &eqs, &literal),
        UnifyCheck::Refused {
            reason: 3,
            member: 0
        }
    );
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

/// The family of a combined call, read as [`total`] reads it.
fn read(family: Unifiers) -> Substitutions {
    let mut family = family.named(None, None).unwrap();
    for member in &mut family {
        member.sort_unstable_by_key(|(v, _)| *v);
    }
    family
}

/// The combined call (`tamarin_theory_unify_checked`) answers with the total
/// unifier's family and the verdict the check gives on its own, keeps both
/// in the store, and answers a repeat with the stored family and no verdict.
#[test]
fn the_combined_call_answers_as_the_unifier_and_the_check_do() {
    let theory = theory(&xor_maude_sig());
    let eqs = sums();
    let proved = total(&theory, &eqs);
    let reversed: Substitutions = proved.iter().rev().cloned().collect();
    let first: Substitutions = proved[..1].to_vec();
    let mut broken = proved.clone();
    let image = broken[1][2].1.clone();
    broken[1][3].1 = image;
    for family in [&proved, &reversed, &first, &broken] {
        let proposal = propose(&theory, &eqs, family).unwrap().unwrap();
        let (unifiers, checked, reused) = proposal.unify_checked(None, 0).unwrap();
        assert_eq!(read(unifiers), proved, "{family:?}");
        assert_eq!(checked, Some(verdict(&theory, &eqs, family)), "{family:?}");
        assert!(!reused);
    }
    let replies = UnifyReplies::default();
    let proposal = propose(&theory, &eqs, &first).unwrap().unwrap();
    let (unifiers, checked, reused) = proposal.unify_checked(Some(&replies), 0).unwrap();
    let refused = UnifyCheck::Refused {
        reason: 4,
        member: 1,
    };
    assert_eq!(
        (read(unifiers), checked, reused),
        (proved.clone(), Some(refused), false)
    );
    // Both replies are stored: the unifier's for the request, the verdict for
    // the request and the rows.
    let (stored, reused) =
        crate::lean_unification::total_unify(&theory, &eqs, Some(&replies), 0).unwrap();
    assert!(reused);
    assert_eq!(read(stored.unwrap()), proved);
    assert_eq!(
        proposal.check(&[], Some(&replies), 0).unwrap(),
        (refused, true)
    );
    let (unifiers, checked, reused) = proposal.unify_checked(Some(&replies), 0).unwrap();
    assert_eq!((read(unifiers), checked, reused), (proved, None, true));
}

/// The combined call stops at its work bound like the check.
#[test]
fn the_combined_call_stops_at_its_work_bound() {
    let theory = theory(&nat_maude_sig());
    let eqs = wide_sums();
    let proposal = propose(&theory, &eqs, &Vec::new()).unwrap().unwrap();
    let started = Instant::now();
    let result = proposal
        .unify_checked(None, 1 << 20)
        .map(|(_, checked, _)| checked);
    assert_eq!(
        result,
        Err(Error::SearchBudget {
            operation: "unifier check",
            work: 1 << 20
        })
    );
    assert!(started.elapsed() < Duration::from_secs(10));
}

/// A proved member is hinted at the proposed member that is a renaming of it
/// up to the order of AC arguments. Every member below has one shape, and a
/// renaming that reorders the arguments of a sum changes the rows, so neither
/// rows nor shapes pair them; the members at the same places are not
/// renamings of each other.
#[test]
fn a_hint_pairs_members_that_are_renamings_up_to_argument_order() {
    let theory = theory(&xor_maude_sig());
    let [x, y, z, w] = ["x", "y", "z", "w"].map(|name| lvar(name, LSort::Msg, 0));
    let eqs = vec![Equal::new(
        xor(vec![
            Term::Lit(Lit::Var(x)),
            Term::Lit(Lit::Var(y)),
            Term::Lit(Lit::Var(w)),
        ]),
        Term::Lit(Lit::Var(z)),
    )];
    // x ↦ p, y ↦ q, w ↦ r, z ↦ p + q.
    let member = |p: &LNTerm, q: &LNTerm, r: &LNTerm| {
        vec![
            (w, r.clone()),
            (x, p.clone()),
            (y, q.clone()),
            (z, xor(vec![p.clone(), q.clone()])),
        ]
    };
    let (a, b) = (var("a", LSort::Msg, 5), var("b", LSort::Msg, 5));
    let (d, e) = (var("d", LSort::Msg, 5), var("e", LSort::Msg, 5));
    let proposed: Substitutions = vec![member(&a, &b, &a), member(&a, &b, &b)];
    let proposal = propose(&theory, &eqs, &proposed).unwrap().unwrap();
    // The second proposed member under a ↦ e, b ↦ d, then the first.
    let proved: Substitutions = vec![member(&e, &d, &d), member(&e, &d, &e)];
    assert_eq!(proposal.hints(&proved).unwrap(), vec![1, 0]);
}
