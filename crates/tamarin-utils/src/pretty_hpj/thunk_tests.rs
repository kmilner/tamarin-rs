// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

use std::rc::Weak;

use super::*;
use crate::pretty_hpj::layout;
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
        // One long list, owned by a thunk.
        let items = || (0..LEN).map(|_| text("x")).collect::<Vec<_>>();
        drop(lazy(Susp::Vert {
            ds: DocList::new(items()),
        }));
        // One long list on its own, and one whose first cell is gone already.
        drop(DocList::new(items()));
        let whole = DocList::new(items());
        let rest = whole.tail();
        drop(whole);
        drop(rest);
    });
}

// Layout must free a list item once it has printed it.  In a large term an
// item is a whole subterm.  A tail of the item list that kept the items
// before it alive would hold every printed subterm, with everything it
// evaluated to, until the last item of the list is printed.
#[test]
fn layout_frees_the_list_items_it_has_passed() {
    const ITEMS: usize = 40;
    let lists: [(&str, fn(DocList) -> Susp); 4] = [
        ("fsep", |ds| Susp::Fill { g: true, ds }),
        ("sep", |ds| Susp::SepX { g: true, ds }),
        ("vcat", |ds| Susp::Vert { ds }),
        ("hsep", |ds| Susp::Horiz { g: true, ds }),
    ];
    for (name, list) in lists {
        let items: Vec<Doc> = (0..ITEMS).map(|i| text(&format!("item{i}"))).collect();
        let alive: Vec<Weak<Thunk>> = items.iter().map(|d| Rc::downgrade(&d.0)).collect();
        // Walk the chosen layout as `lay` does, holding only the part still
        // to print.
        let mut cur = layout::best(30, 30, lazy(list(DocList::new(items))));
        let mut reached = 0;
        loop {
            cur = match whnf(&cur) {
                Head::Empty => break,
                Head::Nest(_, p) | Head::NilAbove(p) => p,
                Head::TextBeside(s, p) => {
                    if s.s.starts_with("item") {
                        assert_eq!(&*s.s, format!("item{reached}"), "{name}");
                        let kept = alive[..reached]
                            .iter()
                            .filter(|item| item.strong_count() > 0)
                            .count();
                        assert_eq!(kept, 0, "{name}: items kept at item {reached}");
                        reached += 1;
                    }
                    p
                }
                _ => panic!("{name}: best returned an unresolved layout"),
            };
        }
        assert_eq!(reached, ITEMS, "{name}");
    }
}
