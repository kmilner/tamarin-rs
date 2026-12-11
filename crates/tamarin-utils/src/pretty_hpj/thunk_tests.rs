// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

use super::*;
use crate::pretty_hpj::reduce::{lazy, Susp};

/// An evaluated text document, built without the public API.
fn text(s: &str) -> Doc {
    Doc::value(Head::TextBeside(
        Txt {
            s: s.into(),
            w: s.chars().count(),
        },
        Doc::shared_empty(),
    ))
}

/// Run `f` on a thread with a 256 KiB stack.  Native recursion that grows
/// with the input (one frame per node) overflows it long before the inputs
/// below are exhausted.
fn on_small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(f)
        .expect("spawn the small-stack thread")
        .join()
        .expect("the small-stack thread panicked");
}

#[test]
fn a_shared_thunk_is_evaluated_once() {
    let shared = lazy(Susp::MkNest { k: 2, p: text("a") });
    let left = lazy(Susp::ElideNest(shared.clone()));
    let right = lazy(Susp::ElideNest(shared));
    let before = applies();
    assert!(matches!(whnf(&left), Head::TextBeside(..)));
    // `left`'s ElideNest and the shared MkNest.
    assert_eq!(applies() - before, 2);
    assert!(matches!(whnf(&right), Head::TextBeside(..)));
    // Only `right`'s ElideNest: the MkNest result is memoised.
    assert_eq!(applies() - before, 3);
    // A forced thunk is a value from then on.
    assert!(left.peek().is_some());
    assert!(matches!(whnf(&left), Head::TextBeside(..)));
    assert_eq!(applies() - before, 3);
}

#[test]
#[should_panic(expected = "depends on itself")]
fn a_document_that_depends_on_itself_is_reported() {
    let d = lazy(Susp::Reduce(Doc::shared_empty()));
    // Tie the knot.  The public combinators cannot build a cycle; this test
    // leaks the two-node cycle it makes.
    *d.0.state.borrow_mut() = State::Suspended(Susp::Reduce(d.clone()));
    whnf(&d);
}

#[test]
fn evaluating_a_deep_chain_does_not_recurse() {
    on_small_stack(|| {
        const DEPTH: isize = 100_000;
        let mut d = text("x");
        for _ in 0..DEPTH {
            d = lazy(Susp::MkNest { k: 1, p: d });
        }
        match whnf(&d) {
            Head::Nest(k, p) => {
                assert_eq!(k, DEPTH);
                assert!(matches!(whnf(&p), Head::TextBeside(..)));
            }
            _ => panic!("mkNest of a text is a Nest"),
        }
    });
}

#[test]
fn dropping_a_long_chain_does_not_recurse() {
    on_small_stack(|| {
        const LEN: usize = 200_000;
        // Suspended nodes, each the only owner of the next.
        let mut suspended = text("x");
        for _ in 0..LEN {
            suspended = lazy(Susp::OneLiner(suspended));
        }
        drop(suspended);
        // Evaluated nodes.
        let mut evaluated = text("x");
        for _ in 0..LEN {
            evaluated = Doc::value(Head::NilAbove(evaluated));
        }
        drop(evaluated);
        // Nodes owned through a list.
        let mut listed = text("x");
        for _ in 0..LEN {
            listed = lazy(Susp::Vert {
                ds: DocList::new(vec![listed]),
            });
        }
        drop(listed);
    });
}
