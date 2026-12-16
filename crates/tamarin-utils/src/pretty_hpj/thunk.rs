// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! The call-by-need runtime under the HughesPJ port.
//!
//! pretty-1.1.3.6 (`Text/PrettyPrint/Annotated/HughesPJ.hs`) relies on GHC's
//! lazy evaluation.  Every field of its `Doc` points to a possibly unevaluated
//! closure, each combinator returns a single constructor, and `best`/`fits`
//! evaluate only as much of a document as layout looks at.  An eager port
//! has to build whole layout alternatives that GHC never evaluates, which
//! makes rendering superlinear in the size of large terms.
//!
//! This module gives the port GHC's evaluation model, so that `reduce.rs` can
//! transliterate HughesPJ.hs equation by equation and keep its complexity:
//!
//! * A [`Doc`] is a shared, memoised thunk.  It stays `Suspended` until
//!   something needs its head constructor, and is then overwritten with that
//!   `Value`.
//! * A suspended computation is a [`Susp`]: plain data, one variant per
//!   HughesPJ function, not a closure.  Its captured documents therefore stay
//!   visible to [`Drop`].
//! * [`whnf`] evaluates a thunk to its head with an explicit stack.  No
//!   native recursion grows with the size of a document.
//! * `Drop` frees uniquely owned children through a work list, for the same
//!   reason.
//!
//! The contract the reduction code keeps:
//!
//! * Construction never forces.
//! * Only `Susp::scrutinee` (HughesPJ's pattern matches), `fits`, `lay` and
//!   `Doc::is_empty` call [`whnf`].
//! * Evaluating a suspension is pure, so the moment of evaluation never
//!   changes the output.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use super::reduce::{Step, Susp};

/// A text run: its bytes and the width it occupies in the layout.  The width
/// is kept apart from the byte length for multi-byte glyphs (`∧` is one
/// column) and for zero-width markup.
#[derive(Clone)]
pub(crate) struct Txt {
    pub(crate) s: Rc<str>,
    pub(crate) w: usize,
}

/// The head constructor of an evaluated document: HS `data Doc a`
/// (HughesPJ.hs), with every `Doc` field lazy as in GHC.
#[derive(Clone)]
pub(crate) enum Head {
    /// HS `Empty`.
    Empty,
    /// HS `NilAbove p`: a line break, then `p`.
    NilAbove(Doc),
    /// HS `TextBeside s p`.
    TextBeside(Txt, Doc),
    /// HS `Nest k p`.
    Nest(isize, Doc),
    /// HS `Union p q`: layout picks `p` when its first line fits, else `q`.
    Union(Doc, Doc),
    /// HS `NoDoc`, the empty set of layouts.
    NoDoc,
    /// HS `Beside p g q`: an unreduced `<>` (`g = false`) or `<+>`.
    Beside(Doc, bool, Doc),
    /// HS `Above p g q`: an unreduced `$$` (`g = false`) or `$+$`.
    Above(Doc, bool, Doc),
}

/// A HughesPJ document (HS `Doc`).  It is a shared, memoised thunk: `clone`
/// is a reference-count increment, and the document is evaluated at most once
/// however many places share it.
#[derive(Clone)]
pub struct Doc(Rc<Thunk>);

pub(crate) struct Thunk {
    state: RefCell<State>,
}

enum State {
    /// Evaluated to its head constructor.
    Value(Head),
    /// Not evaluated yet: one pending HughesPJ function application.
    Suspended(Susp),
    /// Being evaluated.  Meeting this state again means a document depends on
    /// itself (GHC's `<<loop>>`).
    Evaluating,
}

enum Begin {
    Value(Head),
    Suspended(Susp),
}

thread_local! {
    /// The shared `Empty`, so that leaves and smart constructors do not
    /// allocate one each.
    static EMPTY: Doc = Doc::value(Head::Empty);
    /// The evaluator's frame stack, reused across calls.  [`whnf`] takes it
    /// out and puts it back; a nested call from `fits` finds it taken and
    /// starts its own.
    static FRAMES: Cell<Vec<Frame>> = const { Cell::new(Vec::new()) };
}

#[cfg(debug_assertions)]
thread_local! {
    /// How many [`whnf`] calls are running on this thread (`fits` nests them).
    static EVAL_DEPTH: Cell<u32> = const { Cell::new(0) };
}

#[cfg(test)]
thread_local! {
    /// The number of suspensions applied on this thread, for the scaling tests.
    static APPLIES: Cell<u64> = const { Cell::new(0) };
}

/// The number of suspensions applied on this thread so far.
#[cfg(test)]
pub(crate) fn applies() -> u64 {
    APPLIES.with(Cell::get)
}

/// Whether a suspension is being evaluated on this thread.  `html_mode()`
/// asserts that it is not: the HTML flag is read when a document is built,
/// never while one is evaluated, so deferring evaluation cannot change bytes.
#[cfg(debug_assertions)]
pub(crate) fn evaluating() -> bool {
    EVAL_DEPTH.with(|d| d.get() > 0)
}

impl Doc {
    /// An evaluated document with head `h`.
    pub(crate) fn value(h: Head) -> Doc {
        Doc(Rc::new(Thunk {
            state: RefCell::new(State::Value(h)),
        }))
    }

    /// A suspended application of one HughesPJ function.
    pub(crate) fn suspend(s: Susp) -> Doc {
        Doc(Rc::new(Thunk {
            state: RefCell::new(State::Suspended(s)),
        }))
    }

    /// The shared `Empty` document.
    pub(crate) fn shared_empty() -> Doc {
        // A call during thread-local teardown gets its own `Empty`.
        EMPTY
            .try_with(Doc::clone)
            .unwrap_or_else(|_| Doc::value(Head::Empty))
    }

    /// The head constructor, if this document is already evaluated.
    pub(crate) fn peek(&self) -> Option<Head> {
        match &*self.0.state.borrow() {
            State::Value(h) => Some(h.clone()),
            _ => None,
        }
    }

    /// Start evaluating: take the suspension out and black-hole the thunk.
    fn begin(&self) -> Begin {
        let mut st = self.0.state.borrow_mut();
        match &*st {
            State::Value(h) => Begin::Value(h.clone()),
            State::Evaluating => panic!("pretty_hpj: a document depends on itself (<<loop>>)"),
            State::Suspended(_) => match std::mem::replace(&mut *st, State::Evaluating) {
                State::Suspended(s) => Begin::Suspended(s),
                _ => unreachable!("matched Suspended above"),
            },
        }
    }

    /// Memoise the head this thunk evaluated to.
    fn finish(&self, h: Head) {
        *self.0.state.borrow_mut() = State::Value(h);
    }
}

/// A HughesPJ list (`[Doc]`): a cons list, as in HS.  `sep` and `fill` walk
/// their item lists one tail at a time, so a tail must cost O(1), and it must
/// not keep the items before it alive.  Layout drops a cell when it moves
/// past its item.  That frees the item, with everything it evaluated to,
/// while the rest of the list is still to print.  A tail that shares one
/// vector with the whole list also costs O(1), but it holds every printed
/// item until the last one is printed.
#[derive(Clone)]
pub(crate) struct DocList(Option<Rc<Cons>>);

struct Cons {
    head: Doc,
    tail: DocList,
}

impl DocList {
    pub(crate) fn new(items: Vec<Doc>) -> DocList {
        items.into_iter().rev().fold(DocList(None), |tail, head| {
            DocList(Some(Rc::new(Cons { head, tail })))
        })
    }

    /// The first item, or `None` for `[]`.
    pub(crate) fn head(&self) -> Option<&Doc> {
        self.0.as_ref().map(|cell| &cell.head)
    }

    /// Everything after the first item.  Only called on a non-empty list.
    pub(crate) fn tail(&self) -> DocList {
        debug_assert!(self.0.is_some(), "tail of []");
        let cell = self.0.as_ref();
        cell.map_or(DocList(None), |cell| cell.tail.clone())
    }

    /// Queue for [`Drop`] the items of the cells this list owns alone, so
    /// that `Thunk::drop` frees them from its work list.  Dropping the list
    /// there would free every item in a nested `Thunk::drop`: one native
    /// frame per level of lists within items.
    pub(crate) fn release(mut self, work: &mut Vec<Doc>) {
        let mut next = self.0.take();
        while let Some(cell) = next.and_then(Rc::into_inner) {
            let Cons { head, mut tail } = cell;
            release(work, head);
            next = tail.0.take();
        }
    }
}

/// Free the cells this list owns alone in a loop.  Without this, dropping a
/// list would recurse once per cell.
impl Drop for DocList {
    fn drop(&mut self) {
        let mut next = self.0.take();
        while let Some(mut cell) = next.and_then(Rc::into_inner) {
            next = cell.tail.0.take();
            // `cell` drops here with no tail left: one frame deep.
        }
    }
}

/// Hand a child document to [`Drop`]'s work list.  A child that something
/// else still references is only decremented: its thunk stays alive, so
/// dropping the handle cannot recurse.
pub(crate) fn release(work: &mut Vec<Doc>, d: Doc) {
    if Rc::strong_count(&d.0) == 1 {
        work.push(d);
    }
}

impl Head {
    fn release(self, work: &mut Vec<Doc>) {
        match self {
            Head::Empty | Head::NoDoc => {}
            Head::NilAbove(p) | Head::TextBeside(_, p) | Head::Nest(_, p) => release(work, p),
            Head::Union(p, q) | Head::Beside(p, _, q) | Head::Above(p, _, q) => {
                release(work, p);
                release(work, q);
            }
        }
    }
}

impl State {
    fn release(self, work: &mut Vec<Doc>) {
        match self {
            State::Value(h) => h.release(work),
            State::Suspended(s) => s.release(work),
            State::Evaluating => {}
        }
    }
}

/// Free a document graph without recursion.  A long chain of uniquely owned
/// thunks (a large term's spine) would otherwise drop one native frame per
/// node and overflow the stack.
impl Drop for Thunk {
    fn drop(&mut self) {
        let state = std::mem::replace(self.state.get_mut(), State::Evaluating);
        // Allocates only when a child is owned by this thunk alone.
        let mut work: Vec<Doc> = Vec::new();
        state.release(&mut work);
        while let Some(Doc(rc)) = work.pop() {
            if let Some(mut child) = Rc::into_inner(rc) {
                let state = std::mem::replace(child.state.get_mut(), State::Evaluating);
                state.release(&mut work);
                // `child` drops here with no children left: one frame deep.
            }
        }
    }
}

/// What the evaluator does next.
enum Ctl {
    /// Evaluate this document to its head.
    Eval(Doc),
    /// Apply this suspension once its scrutinee (if any) is evaluated.
    Run(Susp),
    /// Pass this head to the innermost waiting frame.
    Ret(Head),
}

enum Frame {
    /// Memoise the head being returned into this thunk.
    Update(Doc),
    /// Apply this suspension to the head being returned (its scrutinee's).
    Resume(Susp),
}

fn apply(s: Susp, h: Option<Head>) -> Ctl {
    #[cfg(test)]
    APPLIES.with(|c| c.set(c.get() + 1));
    match s.apply(h) {
        Step::Whnf(h) => Ctl::Ret(h),
        Step::Tail(d) => Ctl::Eval(d),
        Step::Call(s) => Ctl::Run(s),
    }
}

/// Evaluate `root` to its head constructor (weak head normal form) and
/// return a copy of it.  Every thunk evaluated on the way is memoised.
///
/// This is an explicit-stack machine rather than a recursive function.
/// Every HughesPJ function scrutinises at most one document, so a suspension
/// either produces its result directly or first needs one other document's
/// head.  In the second case it waits on the frame stack.  `Tail` and `Call`
/// results keep the `Update` frame of the thunk being evaluated, as GHC's
/// update frames do, so indirections are memoised as well.
pub(crate) fn whnf(root: &Doc) -> Head {
    if let Some(h) = root.peek() {
        return h;
    }
    #[cfg(debug_assertions)]
    EVAL_DEPTH.with(|d| d.set(d.get() + 1));
    let mut frames = FRAMES.with(Cell::take);
    let mut ctl = Ctl::Eval(root.clone());
    let head = loop {
        ctl = match ctl {
            Ctl::Eval(d) => match d.begin() {
                Begin::Value(h) => Ctl::Ret(h),
                Begin::Suspended(s) => {
                    frames.push(Frame::Update(d));
                    Ctl::Run(s)
                }
            },
            Ctl::Run(s) => {
                // `Ok(head)` when the scrutinee is already evaluated,
                // `Err(doc)` when it must be evaluated first.
                let scrutinee = s.scrutinee().map(|x| x.peek().ok_or_else(|| x.clone()));
                match scrutinee {
                    None => apply(s, None),
                    Some(Ok(h)) => apply(s, Some(h)),
                    Some(Err(x)) => {
                        frames.push(Frame::Resume(s));
                        Ctl::Eval(x)
                    }
                }
            }
            Ctl::Ret(h) => match frames.pop() {
                None => break h,
                Some(Frame::Update(d)) => {
                    d.finish(h.clone());
                    Ctl::Ret(h)
                }
                Some(Frame::Resume(s)) => apply(s, Some(h)),
            },
        };
    };
    FRAMES.with(|c| c.set(frames));
    #[cfg(debug_assertions)]
    EVAL_DEPTH.with(|d| d.set(d.get() - 1));
    head
}

#[cfg(test)]
#[path = "thunk_tests.rs"]
mod tests;
