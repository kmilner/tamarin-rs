// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Layout selection and printing: `best`, `nicest1`, `fits` and `display`
//! (PageMode), and `easyDisplay` (OneLineMode), from pretty-1.1.3.6
//! (`Text/PrettyPrint/Annotated/HughesPJ.hs`).
//!
//! `best` picks one layout from every `Union` by testing whether the first
//! line of its left alternative fits.  On the lazy runtime that test evaluates
//! at most one ribbon's width of the alternative.  The rest is evaluated
//! once, while the chosen layout is printed.  `fits` and the printers are
//! loops, so no native recursion grows with the document.

use super::reduce::{lazy, Step, Susp};
use super::thunk::{whnf, Doc, Head};

/// HS `best w r (reduceDoc doc)`: the document with every `Union` resolved,
/// at line length `w` and ribbon `r`.
pub(crate) fn best(w: isize, r: isize, doc: Doc) -> Doc {
    lazy(Susp::Get {
        w,
        r,
        p: lazy(Susp::Reduce(doc)),
    })
}

/// `best`'s `get1 w sl (reduceDoc doc)`: as [`best`], for a document that
/// starts `sl` columns into a line.
pub(crate) fn best_at(w: isize, r: isize, sl: isize, doc: Doc) -> Doc {
    lazy(Susp::Get1 {
        w,
        r,
        sl,
        p: lazy(Susp::Reduce(doc)),
    })
}

/// `best`'s local `get w p`, on the head of `p`.
pub(super) fn get(w: isize, r: isize, h: Head) -> Step {
    match h {
        // get _ Empty               = Empty
        Head::Empty => Step::Whnf(Head::Empty),
        // get _ NoDoc               = NoDoc
        Head::NoDoc => Step::Whnf(Head::NoDoc),
        // get w (NilAbove p)        = nilAbove_ (get w p)
        Head::NilAbove(p) => Step::Whnf(Head::NilAbove(lazy(Susp::Get { w, r, p }))),
        // get w (TextBeside s p)    = textBeside_ s (get1 w (annotSize s) p)
        Head::TextBeside(s, p) => {
            let sl = s.w as isize;
            Step::Whnf(Head::TextBeside(s, lazy(Susp::Get1 { w, r, sl, p })))
        }
        // get w (Nest k p)          = nest_ k (get (w - k) p)
        Head::Nest(k, p) => Step::Whnf(Head::Nest(k, lazy(Susp::Get { w: w - k, r, p }))),
        // get w (p `Union` q)       = nicest w r (get w p) (get w q)
        Head::Union(p, q) => Step::Call(Susp::Nicest1 {
            w,
            r,
            sl: 0,
            p: lazy(Susp::Get { w, r, p }),
            q: lazy(Susp::Get { w, r, p: q }),
        }),
        // get _ (Above {}) / (Beside {}) = error
        Head::Above(..) | Head::Beside(..) => panic!("pretty_hpj: best on an unreduced document"),
    }
}

/// `best`'s local `get1 w sl p`, on the head of `p`.
pub(super) fn get1(w: isize, r: isize, sl: isize, h: Head) -> Step {
    match h {
        // get1 _ _  Empty               = Empty
        Head::Empty => Step::Whnf(Head::Empty),
        // get1 _ _  NoDoc               = NoDoc
        Head::NoDoc => Step::Whnf(Head::NoDoc),
        // get1 w sl (NilAbove p)        = nilAbove_ (get (w - sl) p)
        Head::NilAbove(p) => Step::Whnf(Head::NilAbove(lazy(Susp::Get { w: w - sl, r, p }))),
        // get1 w sl (TextBeside s p)    = textBeside_ s (get1 w (sl + annotSize s) p)
        Head::TextBeside(s, p) => {
            let sl = sl + s.w as isize;
            Step::Whnf(Head::TextBeside(s, lazy(Susp::Get1 { w, r, sl, p })))
        }
        // get1 w sl (Nest _ p)          = get1 w sl p
        Head::Nest(_, p) => Step::Call(Susp::Get1 { w, r, sl, p }),
        // get1 w sl (p `Union` q)       = nicest1 w r sl (get1 w sl p) (get1 w sl q)
        Head::Union(p, q) => Step::Call(Susp::Nicest1 {
            w,
            r,
            sl,
            p: lazy(Susp::Get1 { w, r, sl, p }),
            q: lazy(Susp::Get1 { w, r, sl, p: q }),
        }),
        // get1 _ _ (Above {}) / (Beside {}) = error
        Head::Above(..) | Head::Beside(..) => panic!("pretty_hpj: best on an unreduced document"),
    }
}

/// HS `nicest1 w r sl p q | fits ((w `min` r) - sl) p = p | otherwise = q`.
///
/// This is the one suspension that evaluates other documents itself: `fits`
/// calls `whnf` from inside the running evaluation.  The nesting is bounded
/// by the layout choices decided at one position of a single line.  The
/// remaining width bounds those, since every nested group starts after at
/// least one character (zero-width markup aside).
pub(super) fn nicest1(w: isize, r: isize, sl: isize, p: Doc, q: Doc) -> Step {
    if fits(w.min(r) - sl, p.clone()) {
        Step::Tail(p)
    } else {
        Step::Tail(q)
    }
}

/// HS `fits n p`: whether the first line of `p` fits in `n` columns.  It
/// evaluates `p` only up to its first line break, or until `n` is exhausted.
fn fits(mut n: isize, mut d: Doc) -> bool {
    loop {
        // fits n _ | n < 0 = False
        if n < 0 {
            return false;
        }
        d = match whnf(&d) {
            // fits _ NoDoc            = False
            Head::NoDoc => return false,
            // fits _ Empty            = True
            // fits _ (NilAbove _)     = True
            Head::Empty | Head::NilAbove(_) => return true,
            // fits n (TextBeside s p) = fits (n - annotSize s) p
            Head::TextBeside(s, p) => {
                n -= s.w as isize;
                p
            }
            // HS raises an error on Nest/Union here.  `best` never hands
            // either to `fits` (invariant 4 of HughesPJ.hs: a Union's
            // alternatives start with text or a line break).  Release builds
            // keep going as the earlier port did; checked builds stop.
            Head::Nest(_, p) | Head::Union(p, _) => {
                debug_assert!(false, "pretty_hpj: fits reached a Nest or Union");
                p
            }
            Head::Above(..) | Head::Beside(..) => {
                panic!("pretty_hpj: fits on an unreduced document")
            }
        };
    }
}

/// HS `display` in PageMode (its `lay`/`lay1`/`lay2`), appending to `out`.
///
/// `line_start` is `lay` (at the start of a line, where `Nest` moves the
/// column and the first text emits the indent) as opposed to `lay2`
/// (mid-line, where `Nest` does nothing).  Both continue at column `k` after
/// a line break (`lay2 k (NilAbove p) = nlText <> lay k p`).  `doc` is moved
/// in, so the parts already printed are freed while the rest is printed.
pub(crate) fn lay(k0: isize, doc: Doc, out: &mut String, line_start0: bool) {
    let mut k = k0;
    let mut line_start = line_start0;
    let mut cur = doc;
    loop {
        cur = match whnf(&cur) {
            Head::Empty => return,
            Head::Nest(k1, p) => {
                if line_start {
                    k += k1;
                }
                p
            }
            Head::NilAbove(p) => {
                out.push('\n');
                line_start = true;
                p
            }
            Head::TextBeside(s, p) => {
                // The first text of a line emits the indent.  The buffer is
                // only checked for a trailing newline, which is O(1).
                if line_start && (out.is_empty() || out.ends_with('\n')) {
                    for _ in 0..k.max(0) {
                        out.push(' ');
                    }
                }
                out.push_str(&s.s);
                k += s.w as isize;
                line_start = false;
                p
            }
            Head::NoDoc => {
                panic!("pretty_hpj::lay: NoDoc reached — best should have picked a fitting alternative")
            }
            Head::Union(..) => panic!("pretty_hpj::lay: Union — best did not reduce"),
            Head::Above(..) | Head::Beside(..) => {
                panic!("pretty_hpj::lay: an unreduced document")
            }
        };
    }
}

/// HS `easyDisplay spaceText (\_ y -> y)` on `reduceDoc doc`, the OneLineMode
/// printer.  Every `Union` takes its second alternative (the one guaranteed
/// free of `NoDoc`), every `Nest` is dropped, and every line break becomes one
/// space.
pub(crate) fn one_line(doc: Doc, out: &mut String) {
    let mut cur = lazy(Susp::Reduce(doc));
    loop {
        cur = match whnf(&cur) {
            Head::Empty => return,
            Head::NilAbove(p) => {
                out.push(' ');
                p
            }
            Head::TextBeside(s, p) => {
                out.push_str(&s.s);
                p
            }
            Head::Nest(_, p) => p,
            Head::Union(_, q) => q,
            Head::NoDoc => panic!("pretty_hpj::one_line_render: NoDoc"),
            Head::Above(..) | Head::Beside(..) => {
                panic!("pretty_hpj::one_line_render: an unreduced document")
            }
        };
    }
}
