// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! The HughesPJ equations of pretty-1.1.3.6
//! (`Text/PrettyPrint/Annotated/HughesPJ.hs`), transliterated onto the lazy
//! runtime in `thunk.rs`.
//!
//! Each HS function that GHC evaluates lazily is one [`Susp`] variant.  Each
//! of its equations is one match arm, with the HS clause next to it.
//! [`Susp::scrutinee`] names the one document an HS function pattern-matches
//! on, and it is the only place this module forces anything.
//!
//! Every arm allocates a constant number of thunks.  The rest of a result
//! stays a suspension until `fits` or `lay` needs it.  That keeps a `<>` from
//! copying its left operand, an `fsep` from building its one-line alternative
//! in full, and a rejected alternative from being rebuilt.  Together they give
//! the port the cost of the original: each layout choice inspects at most a
//! ribbon's width of its first alternative.

use super::layout;
use super::thunk::{release, Doc, DocList, Head, Txt};

/// The result of applying one suspension.
pub(crate) enum Step {
    /// The result's head constructor is known.
    Whnf(Head),
    /// The result is the value of another document (an indirection, e.g.
    /// `beside Empty _ q = q`).
    Tail(Doc),
    /// The result is that of another equation (a tail call, e.g.
    /// `mkNest k (Nest k1 p) = mkNest (k + k1) p`).
    Call(Susp),
}

/// One suspended HughesPJ function application (a defunctionalised closure).
///
/// `g` is HS's `Bool` (`True` puts a space between beside documents and
/// forbids overlap between above ones).  `k` is a nesting offset.  `ys`/`ds`
/// are HS lists.  The `text_rest` flags mark the `rest` thunk that the
/// `TextBeside` equations of `beside` and `aboveNest` build, whose
/// `case p of Empty -> …` differs from the function's own `Empty` equation.
pub(crate) enum Susp {
    /// HS `beside_ p g q` (`<>`, `<+>`).  Checks `q`, then `p`, for `Empty`.
    BesideSmart {
        p: Doc,
        g: bool,
        q: Doc,
        checked_q: bool,
    },
    /// HS `above_ p g q` (`$$`, `$+$`).  Checks `q`, then `p`, for `Empty`.
    AboveSmart {
        p: Doc,
        g: bool,
        q: Doc,
        checked_q: bool,
    },
    /// HS `reduceDoc p`.
    Reduce(Doc),
    /// HS `beside p g q`, `q` reduced.
    Beside {
        p: Doc,
        g: bool,
        q: Doc,
        text_rest: bool,
    },
    /// HS `above p g q`, `q` reduced.
    Above { p: Doc, g: bool, q: Doc },
    /// HS `aboveNest p g k q`, both reduced.
    AboveNest {
        p: Doc,
        g: bool,
        k: isize,
        q: Doc,
        text_rest: bool,
    },
    /// HS `nilAboveNest g k q`.
    NilAboveNest { g: bool, k: isize, q: Doc },
    /// HS `nilBeside g p`.
    NilBeside { g: bool, p: Doc },
    /// HS `oneLiner p`.
    OneLiner(Doc),
    /// HS `elideNest p`.
    ElideNest(Doc),
    /// HS `mkNest k p`.
    MkNest { k: isize, p: Doc },
    /// HS `mkUnion p q`.
    MkUnion { p: Doc, q: Doc },
    /// HS `snd . reduceHoriz . foldr (\p q -> Beside p g q) empty`
    /// (`hsep` for `g`, `hcat` otherwise).
    Horiz { g: bool, ds: DocList },
    /// HS `snd . reduceVert . foldr (\p q -> Above p False q) empty` (`vcat`).
    Vert { ds: DocList },
    /// HS `sepX g ds` (`sep` for `g`, `cat` otherwise).
    SepX { g: bool, ds: DocList },
    /// HS `sep1 g p k ys`.
    Sep1 {
        g: bool,
        p: Doc,
        k: isize,
        ys: DocList,
    },
    /// HS `sepNB g p k ys`.
    SepNB {
        g: bool,
        p: Doc,
        k: isize,
        ys: DocList,
    },
    /// HS `fill g ds` (`fsep` for `g`, `fcat` otherwise).
    Fill { g: bool, ds: DocList },
    /// HS `fill1 g p k ys`.
    Fill1 {
        g: bool,
        p: Doc,
        k: isize,
        ys: DocList,
    },
    /// HS `fillNB g p k ys`.
    FillNB {
        g: bool,
        p: Doc,
        k: isize,
        ys: DocList,
    },
    /// HS `fillNB g Empty k ys`: skips the leading `Empty` items of `ys`,
    /// then continues as `fillNBE`.
    FillNBSkip { g: bool, k: isize, ys: DocList },
    /// `best`'s local `get w p`, with the ribbon `r`.
    Get { w: isize, r: isize, p: Doc },
    /// `best`'s local `get1 w sl p`, with the ribbon `r`.
    Get1 {
        w: isize,
        r: isize,
        sl: isize,
        p: Doc,
    },
    /// Resume `nicest1` at `fits n cursor`, choosing between p and q.
    Fits {
        n: isize,
        cursor: Doc,
        p: Doc,
        q: Doc,
    },
}

/// A suspended application.  Never evaluates anything.
pub(crate) fn lazy(s: Susp) -> Doc {
    Doc::suspend(s)
}

/// HS `spaceText`: a one-column `" "`.
fn space() -> Txt {
    thread_local! {
        static SPACE: Txt = Txt { s: " ".into(), w: 1 };
    }
    SPACE.try_with(Txt::clone).unwrap_or_else(|_| Txt {
        s: " ".into(),
        w: 1,
    })
}

/// HS `indent k` as a text run of `k` spaces.
fn indent(k: isize) -> Txt {
    let n = usize::try_from(k).expect("indent of a positive width");
    Txt {
        s: " ".repeat(n).into(),
        w: n,
    }
}

/// The scrutinee's head, which every function that has one receives.
fn head(h: Option<Head>) -> Head {
    h.expect("pretty_hpj: a scrutinising suspension applied without its scrutinee")
}

/// The first item of a list the caller knows is non-empty.
fn first(ds: &DocList) -> Doc {
    ds.head().expect("pretty_hpj: list head of []").clone()
}

impl Susp {
    /// The document this HS function pattern-matches on.  For the list
    /// functions it is the list's first item, so `None` also means `[]`.
    /// `SepX` and `Fill` match on nothing.
    pub(crate) fn scrutinee(&self) -> Option<&Doc> {
        match self {
            Susp::BesideSmart {
                p, q, checked_q, ..
            }
            | Susp::AboveSmart {
                p, q, checked_q, ..
            } => Some(if *checked_q { p } else { q }),
            Susp::Reduce(p)
            | Susp::Beside { p, .. }
            | Susp::Above { p, .. }
            | Susp::AboveNest { p, .. }
            | Susp::NilBeside { p, .. }
            | Susp::OneLiner(p)
            | Susp::ElideNest(p)
            | Susp::MkNest { p, .. }
            | Susp::MkUnion { p, .. }
            | Susp::Sep1 { p, .. }
            | Susp::SepNB { p, .. }
            | Susp::Fill1 { p, .. }
            | Susp::FillNB { p, .. }
            | Susp::Get { p, .. }
            | Susp::Get1 { p, .. } => Some(p),
            Susp::NilAboveNest { q, .. } => Some(q),
            Susp::Horiz { ds, .. } | Susp::Vert { ds } => ds.head(),
            Susp::FillNBSkip { ys, .. } => ys.head(),
            Susp::Fits { cursor, .. } => Some(cursor),
            Susp::SepX { .. } | Susp::Fill { .. } => None,
        }
    }

    /// Apply this function to its scrutinee's head `h` (see
    /// [`Susp::scrutinee`]).
    pub(crate) fn apply(self, h: Option<Head>) -> Step {
        match self {
            // beside_ p _ Empty = p
            // beside_ Empty _ q = q
            // beside_ p g q     = Beside p g q
            Susp::BesideSmart {
                p,
                g,
                q,
                checked_q: false,
            } => match head(h) {
                Head::Empty => Step::Tail(p),
                _ => Step::Call(Susp::BesideSmart {
                    p,
                    g,
                    q,
                    checked_q: true,
                }),
            },
            Susp::BesideSmart {
                p,
                g,
                q,
                checked_q: true,
            } => match head(h) {
                Head::Empty => Step::Tail(q),
                _ => Step::Whnf(Head::Beside(p, g, q)),
            },
            // above_ p _ Empty = p
            // above_ Empty _ q = q
            // above_ p g q     = Above p g q
            Susp::AboveSmart {
                p,
                g,
                q,
                checked_q: false,
            } => match head(h) {
                Head::Empty => Step::Tail(p),
                _ => Step::Call(Susp::AboveSmart {
                    p,
                    g,
                    q,
                    checked_q: true,
                }),
            },
            Susp::AboveSmart {
                p,
                g,
                q,
                checked_q: true,
            } => match head(h) {
                Head::Empty => Step::Tail(q),
                _ => Step::Whnf(Head::Above(p, g, q)),
            },

            Susp::Reduce(_) => match head(h) {
                // reduceDoc (Beside p g q) = beside p g (reduceDoc q)
                Head::Beside(p, g, q) => Step::Call(Susp::Beside {
                    p,
                    g,
                    q: lazy(Susp::Reduce(q)),
                    text_rest: false,
                }),
                // reduceDoc (Above  p g q) = above  p g (reduceDoc q)
                Head::Above(p, g, q) => Step::Call(Susp::Above {
                    p,
                    g,
                    q: lazy(Susp::Reduce(q)),
                }),
                // reduceDoc p = p
                other => Step::Whnf(other),
            },

            Susp::Beside {
                p: pd,
                g,
                q,
                text_rest,
            } => beside(pd, g, q, text_rest, head(h)),

            Susp::Above { p: pd, g, q } => match head(h) {
                // above (Above p g1 q1)  g2 q2 = above p g1 (above q1 g2 q2)
                Head::Above(p1, g1, q1) => Step::Call(Susp::Above {
                    p: p1,
                    g: g1,
                    q: lazy(Susp::Above { p: q1, g, q }),
                }),
                // above p@(Beside{})     g  q  = aboveNest (reduceDoc p) g 0 (reduceDoc q)
                Head::Beside(..) => Step::Call(Susp::AboveNest {
                    p: lazy(Susp::Reduce(pd)),
                    g,
                    k: 0,
                    q: lazy(Susp::Reduce(q)),
                    text_rest: false,
                }),
                // above p                g  q  = aboveNest p             g 0 (reduceDoc q)
                _ => Step::Call(Susp::AboveNest {
                    p: pd,
                    g,
                    k: 0,
                    q: lazy(Susp::Reduce(q)),
                    text_rest: false,
                }),
            },

            Susp::AboveNest {
                g, k, q, text_rest, ..
            } => above_nest(g, k, q, text_rest, head(h)),

            Susp::NilAboveNest { g, k, q: qd } => match head(h) {
                // nilAboveNest _ _ Empty       = Empty
                Head::Empty => Step::Whnf(Head::Empty),
                // nilAboveNest g k (Nest k1 q) = nilAboveNest g (k + k1) q
                Head::Nest(k1, q) => Step::Call(Susp::NilAboveNest { g, k: k + k1, q }),
                // nilAboveNest g k q | not g && k > 0 = textBeside_ (NoAnnot (Str (indent k)) k) q
                _ if !g && k > 0 => Step::Whnf(Head::TextBeside(indent(k), qd)),
                //                    | otherwise      = nilAbove_ (mkNest k q)
                _ => Step::Whnf(Head::NilAbove(lazy(Susp::MkNest { k, p: qd }))),
            },

            Susp::NilBeside { g, p: pd } => match head(h) {
                // nilBeside _ Empty      = Empty
                Head::Empty => Step::Whnf(Head::Empty),
                // nilBeside g (Nest _ p) = nilBeside g p
                Head::Nest(_, p) => Step::Call(Susp::NilBeside { g, p }),
                // nilBeside g p | g         = textBeside_ spaceText p
                _ if g => Step::Whnf(Head::TextBeside(space(), pd)),
                //               | otherwise = p
                other => Step::Whnf(other),
            },

            Susp::OneLiner(_) => match head(h) {
                // oneLiner NoDoc            = NoDoc
                Head::NoDoc => Step::Whnf(Head::NoDoc),
                // oneLiner Empty            = Empty
                Head::Empty => Step::Whnf(Head::Empty),
                // oneLiner (NilAbove _)     = NoDoc
                Head::NilAbove(_) => Step::Whnf(Head::NoDoc),
                // oneLiner (TextBeside s p) = textBeside_ s (oneLiner p)
                Head::TextBeside(s, p) => Step::Whnf(Head::TextBeside(s, lazy(Susp::OneLiner(p)))),
                // oneLiner (Nest k p)       = nest_ k (oneLiner p)
                Head::Nest(k, p) => Step::Whnf(Head::Nest(k, lazy(Susp::OneLiner(p)))),
                // oneLiner (p `Union` _)    = oneLiner p
                Head::Union(p, _) => Step::Call(Susp::OneLiner(p)),
                Head::Above(..) | Head::Beside(..) => {
                    panic!("pretty_hpj: oneLiner on an unreduced document")
                }
            },

            Susp::ElideNest(_) => match head(h) {
                // elideNest (Nest _ d) = d
                Head::Nest(_, d) => Step::Tail(d),
                // elideNest d          = d
                other => Step::Whnf(other),
            },

            Susp::MkNest { k, p: pd } => match head(h) {
                // mkNest k (Nest k1 p) = mkNest (k + k1) p
                Head::Nest(k1, p) => Step::Call(Susp::MkNest { k: k + k1, p }),
                // mkNest _ NoDoc       = NoDoc
                Head::NoDoc => Step::Whnf(Head::NoDoc),
                // mkNest _ Empty       = Empty
                Head::Empty => Step::Whnf(Head::Empty),
                // mkNest 0 p           = p
                other if k == 0 => Step::Whnf(other),
                // mkNest k p           = nest_ k p
                _ => Step::Whnf(Head::Nest(k, pd)),
            },

            Susp::MkUnion { p: pd, q } => match head(h) {
                // mkUnion Empty _ = Empty
                Head::Empty => Step::Whnf(Head::Empty),
                // mkUnion p q     = p `union_` q
                _ => Step::Whnf(Head::Union(pd, q)),
            },

            // hsep/hcat = snd . reduceHoriz . foldr (\p q -> Beside p g q) empty.
            // `eliminateEmpty` drops an `Empty` item and otherwise returns
            // `Beside p g rest` without looking at the rest of the list
            // ("lazy on its second argument, avoiding a stack overflow").
            Susp::Horiz { g, ds } => match h {
                None => Step::Whnf(Head::Empty),
                Some(Head::Empty) => Step::Call(Susp::Horiz { g, ds: ds.tail() }),
                Some(_) => Step::Whnf(Head::Beside(
                    first(&ds),
                    g,
                    lazy(Susp::Horiz { g, ds: ds.tail() }),
                )),
            },
            // vcat = snd . reduceVert . foldr (\p q -> Above p False q) empty
            Susp::Vert { ds } => match h {
                None => Step::Whnf(Head::Empty),
                Some(Head::Empty) => Step::Call(Susp::Vert { ds: ds.tail() }),
                Some(_) => Step::Whnf(Head::Above(
                    first(&ds),
                    false,
                    lazy(Susp::Vert { ds: ds.tail() }),
                )),
            },

            Susp::SepX { g, ds } => match ds.head() {
                // sepX _ []     = empty
                None => Step::Whnf(Head::Empty),
                // sepX x (p:ps) = sep1 x (reduceDoc p) 0 ps
                Some(p) => Step::Call(Susp::Sep1 {
                    g,
                    p: lazy(Susp::Reduce(p.clone())),
                    k: 0,
                    ys: ds.tail(),
                }),
            },
            Susp::Sep1 { g, k, ys, .. } => sep1(g, k, ys, head(h)),
            Susp::SepNB { g, p: pd, k, ys } => match head(h) {
                // sepNB g (Nest _ p) k ys = sepNB g p k ys
                Head::Nest(_, p) => Step::Call(Susp::SepNB { g, p, k, ys }),
                // sepNB g Empty k ys
                //   = oneLiner (nilBeside g (reduceDoc rest)) `mkUnion`
                //     nilAboveNest False k (reduceDoc (vcat ys))
                //   where rest | g = hsep ys | otherwise = hcat ys
                Head::Empty => Step::Call(Susp::MkUnion {
                    p: lazy(Susp::OneLiner(lazy(Susp::NilBeside {
                        g,
                        p: lazy(Susp::Reduce(lazy(Susp::Horiz { g, ds: ys.clone() }))),
                    }))),
                    q: lazy(Susp::NilAboveNest {
                        g: false,
                        k,
                        q: lazy(Susp::Reduce(lazy(Susp::Vert { ds: ys }))),
                    }),
                }),
                // sepNB g p k ys = sep1 g p k ys
                _ => Step::Call(Susp::Sep1 { g, p: pd, k, ys }),
            },

            Susp::Fill { g, ds } => match ds.head() {
                // fill _ []     = empty
                None => Step::Whnf(Head::Empty),
                // fill g (p:ps) = fill1 g (reduceDoc p) 0 ps
                Some(p) => Step::Call(Susp::Fill1 {
                    g,
                    p: lazy(Susp::Reduce(p.clone())),
                    k: 0,
                    ys: ds.tail(),
                }),
            },
            Susp::Fill1 { g, k, ys, .. } => fill1(g, k, ys, head(h)),
            Susp::FillNB { g, p: pd, k, ys } => match head(h) {
                // fillNB g (Nest _ p)  k ys = fillNB g p k ys
                Head::Nest(_, p) => Step::Call(Susp::FillNB { g, p, k, ys }),
                // fillNB _ Empty _ [] / (Empty:ys) / (y:ys): see FillNBSkip
                Head::Empty => Step::Call(Susp::FillNBSkip { g, k, ys }),
                // fillNB g p k ys = fill1 g p k ys
                _ => Step::Call(Susp::Fill1 { g, p: pd, k, ys }),
            },
            Susp::FillNBSkip { g, k, ys } => match h {
                // fillNB _ Empty _ []         = Empty
                None => Step::Whnf(Head::Empty),
                // fillNB g Empty k (Empty:ys) = fillNB g Empty k ys
                Some(Head::Empty) => Step::Call(Susp::FillNBSkip {
                    g,
                    k,
                    ys: ys.tail(),
                }),
                // fillNB g Empty k (y:ys)     = fillNBE g k y ys
                Some(_) => fill_nbe(g, k, ys),
            },

            Susp::Get { w, r, .. } => layout::get(w, r, head(h)),
            Susp::Get1 { w, r, sl, .. } => layout::get1(w, r, sl, head(h)),
            Susp::Fits { n, p, q, .. } => layout::fits(n, p, q, head(h)),
        }
    }

    /// Queue this suspension's documents for `Drop` (see `thunk.rs`).
    pub(crate) fn release(self, work: &mut Vec<Doc>) {
        match self {
            Susp::BesideSmart { p, q, .. }
            | Susp::AboveSmart { p, q, .. }
            | Susp::Beside { p, q, .. }
            | Susp::Above { p, q, .. }
            | Susp::AboveNest { p, q, .. }
            | Susp::MkUnion { p, q } => {
                release(work, p);
                release(work, q);
            }
            Susp::Fits { cursor, p, q, .. } => {
                release(work, cursor);
                release(work, p);
                release(work, q);
            }
            Susp::Reduce(p)
            | Susp::NilAboveNest { q: p, .. }
            | Susp::NilBeside { p, .. }
            | Susp::OneLiner(p)
            | Susp::ElideNest(p)
            | Susp::MkNest { p, .. }
            | Susp::Get { p, .. }
            | Susp::Get1 { p, .. } => release(work, p),
            Susp::Horiz { ds, .. }
            | Susp::Vert { ds }
            | Susp::SepX { ds, .. }
            | Susp::Fill { ds, .. }
            | Susp::FillNBSkip { ys: ds, .. } => ds.release(work),
            Susp::Sep1 { p, ys, .. }
            | Susp::SepNB { p, ys, .. }
            | Susp::Fill1 { p, ys, .. }
            | Susp::FillNB { p, ys, .. } => {
                release(work, p);
                ys.release(work);
            }
        }
    }
}

/// HS `beside p g q` (`q` reduced), on the head of `p` (the document `pd`).
fn beside(pd: Doc, g: bool, q: Doc, text_rest: bool, h: Head) -> Step {
    let next = |p: Doc, q: Doc| {
        lazy(Susp::Beside {
            p,
            g,
            q,
            text_rest: false,
        })
    };
    match h {
        // The `rest` of the TextBeside equation:
        //   case p of Empty -> nilBeside g q
        Head::Empty if text_rest => Step::Call(Susp::NilBeside { g, p: q }),
        // beside NoDoc               _ _   = NoDoc
        Head::NoDoc => Step::Whnf(Head::NoDoc),
        // beside (p1 `Union` p2)     g q   = beside p1 g q `union_` beside p2 g q
        Head::Union(p1, p2) => Step::Whnf(Head::Union(next(p1, q.clone()), next(p2, q))),
        // beside Empty               _ q   = q
        Head::Empty => Step::Tail(q),
        // beside (Nest k p)          g q   = nest_ k $! beside p g q
        Head::Nest(k, p) => Step::Whnf(Head::Nest(k, next(p, q))),
        // beside p@(Beside p1 g1 q1) g2 q2
        //          | g1 == g2              = beside p1 g1 $! beside q1 g2 q2
        Head::Beside(p1, g1, q1) if g1 == g => Step::Call(Susp::Beside {
            p: p1,
            g: g1,
            q: next(q1, q),
            text_rest: false,
        }),
        //          | otherwise             = beside (reduceDoc p) g2 q2
        // beside p@(Above{})         g q   = let !d = reduceDoc p in beside d g q
        Head::Beside(..) | Head::Above(..) => Step::Call(Susp::Beside {
            p: lazy(Susp::Reduce(pd)),
            g,
            q,
            text_rest: false,
        }),
        // beside (NilAbove p)        g q   = nilAbove_ $! beside p g q
        Head::NilAbove(p) => Step::Whnf(Head::NilAbove(next(p, q))),
        // beside (TextBeside t p)    g q   = TextBeside t rest
        //   where rest = case p of { Empty -> nilBeside g q; _ -> beside p g q }
        Head::TextBeside(t, p) => Step::Whnf(Head::TextBeside(
            t,
            lazy(Susp::Beside {
                p,
                g,
                q,
                text_rest: true,
            }),
        )),
    }
}

/// HS `aboveNest p g k q` (both reduced), on the head of `p`.
fn above_nest(g: bool, k: isize, q: Doc, text_rest: bool, h: Head) -> Step {
    let next = |p: Doc, k: isize, q: Doc, text_rest: bool| {
        lazy(Susp::AboveNest {
            p,
            g,
            k,
            q,
            text_rest,
        })
    };
    match h {
        // The `rest` of the TextBeside equation:
        //   case p of Empty -> nilAboveNest g k1 q
        Head::Empty if text_rest => Step::Call(Susp::NilAboveNest { g, k, q }),
        // aboveNest NoDoc               _ _ _ = NoDoc
        Head::NoDoc => Step::Whnf(Head::NoDoc),
        // aboveNest (p1 `Union` p2)     g k q = aboveNest p1 g k q `union_` aboveNest p2 g k q
        Head::Union(p1, p2) => Step::Whnf(Head::Union(
            next(p1, k, q.clone(), false),
            next(p2, k, q, false),
        )),
        // aboveNest Empty               _ k q = mkNest k q
        Head::Empty => Step::Call(Susp::MkNest { k, p: q }),
        // aboveNest (Nest k1 p)         g k q = nest_ k1 (aboveNest p g (k - k1) q)
        Head::Nest(k1, p) => Step::Whnf(Head::Nest(k1, next(p, k - k1, q, false))),
        // aboveNest (NilAbove p)        g k q = nilAbove_ (aboveNest p g k q)
        Head::NilAbove(p) => Step::Whnf(Head::NilAbove(next(p, k, q, false))),
        // aboveNest (TextBeside s p)    g k q = TextBeside s rest
        //   where !k1  = k - annotSize s
        //         rest = case p of { Empty -> nilAboveNest g k1 q; _ -> aboveNest p g k1 q }
        Head::TextBeside(s, p) => {
            let k1 = k - s.w as isize;
            Step::Whnf(Head::TextBeside(s, next(p, k1, q, true)))
        }
        // aboveNest (Above {}) / (Beside {}) = error
        Head::Above(..) | Head::Beside(..) => {
            panic!("pretty_hpj: aboveNest on an unreduced document")
        }
    }
}

/// HS `sep1 g p k ys` (`p` reduced), on the head of `p`.
fn sep1(g: bool, k: isize, ys: DocList, h: Head) -> Step {
    // reduceDoc (vcat ys)
    let vcat_ys = |ys: DocList| lazy(Susp::Reduce(lazy(Susp::Vert { ds: ys })));
    match h {
        // sep1 _ NoDoc               _ _  = NoDoc
        Head::NoDoc => Step::Whnf(Head::NoDoc),
        // sep1 g (p `Union` q)       k ys = sep1 g p k ys `union_`
        //                                   aboveNest q False k (reduceDoc (vcat ys))
        Head::Union(p, q) => Step::Whnf(Head::Union(
            lazy(Susp::Sep1 {
                g,
                p,
                k,
                ys: ys.clone(),
            }),
            lazy(Susp::AboveNest {
                p: q,
                g: false,
                k,
                q: vcat_ys(ys),
                text_rest: false,
            }),
        )),
        // sep1 g Empty               k ys = mkNest k (sepX g ys)
        Head::Empty => Step::Call(Susp::MkNest {
            k,
            p: lazy(Susp::SepX { g, ds: ys }),
        }),
        // sep1 g (Nest n p)          k ys = nest_ n (sep1 g p (k - n) ys)
        Head::Nest(n, p) => Step::Whnf(Head::Nest(n, lazy(Susp::Sep1 { g, p, k: k - n, ys }))),
        // sep1 _ (NilAbove p)        k ys = nilAbove_ (aboveNest p False k (reduceDoc (vcat ys)))
        Head::NilAbove(p) => Step::Whnf(Head::NilAbove(lazy(Susp::AboveNest {
            p,
            g: false,
            k,
            q: vcat_ys(ys),
            text_rest: false,
        }))),
        // sep1 g (TextBeside s p) k ys    = textBeside_ s (sepNB g p (k - annotSize s) ys)
        Head::TextBeside(s, p) => {
            let k = k - s.w as isize;
            Step::Whnf(Head::TextBeside(s, lazy(Susp::SepNB { g, p, k, ys })))
        }
        // sep1 _ (Above {}) / (Beside {}) = error
        Head::Above(..) | Head::Beside(..) => panic!("pretty_hpj: sep1 on an unreduced document"),
    }
}

/// HS `fill1 g p k ys` (`p` reduced), on the head of `p`.
fn fill1(g: bool, k: isize, ys: DocList, h: Head) -> Step {
    match h {
        // fill1 _ NoDoc               _ _  = NoDoc
        Head::NoDoc => Step::Whnf(Head::NoDoc),
        // fill1 g (p `Union` q)       k ys = fill1 g p k ys `union_`
        //                                    aboveNest q False k (fill g ys)
        Head::Union(p, q) => Step::Whnf(Head::Union(
            lazy(Susp::Fill1 {
                g,
                p,
                k,
                ys: ys.clone(),
            }),
            lazy(Susp::AboveNest {
                p: q,
                g: false,
                k,
                q: lazy(Susp::Fill { g, ds: ys }),
                text_rest: false,
            }),
        )),
        // fill1 g Empty               k ys = mkNest k (fill g ys)
        Head::Empty => Step::Call(Susp::MkNest {
            k,
            p: lazy(Susp::Fill { g, ds: ys }),
        }),
        // fill1 g (Nest n p)          k ys = nest_ n (fill1 g p (k - n) ys)
        Head::Nest(n, p) => Step::Whnf(Head::Nest(n, lazy(Susp::Fill1 { g, p, k: k - n, ys }))),
        // fill1 g (NilAbove p)        k ys = nilAbove_ (aboveNest p False k (fill g ys))
        Head::NilAbove(p) => Step::Whnf(Head::NilAbove(lazy(Susp::AboveNest {
            p,
            g: false,
            k,
            q: lazy(Susp::Fill { g, ds: ys }),
            text_rest: false,
        }))),
        // fill1 g (TextBeside s p)    k ys = textBeside_ s (fillNB g p (k - annotSize s) ys)
        Head::TextBeside(s, p) => {
            let k = k - s.w as isize;
            Step::Whnf(Head::TextBeside(s, lazy(Susp::FillNB { g, p, k, ys })))
        }
        // fill1 _ (Above {}) / (Beside {}) = error
        Head::Above(..) | Head::Beside(..) => panic!("pretty_hpj: fill1 on an unreduced document"),
    }
}

/// HS `fillNBE g k y ys`, where `yys` is the list `y:ys`:
///
/// ```text
/// fillNBE g k y ys
///   = nilBeside g (fill1 g ((elideNest . oneLiner . reduceDoc) y) k' ys)
///     `mkUnion` nilAboveNest False k (fill g (y:ys))
///   where k' = if g then k - 1 else k
/// ```
fn fill_nbe(g: bool, k: isize, yys: DocList) -> Step {
    let y = first(&yys);
    let k1 = if g { k - 1 } else { k };
    let flat = lazy(Susp::NilBeside {
        g,
        p: lazy(Susp::Fill1 {
            g,
            p: lazy(Susp::ElideNest(lazy(Susp::OneLiner(lazy(Susp::Reduce(y)))))),
            k: k1,
            ys: yys.tail(),
        }),
    });
    let broken = lazy(Susp::NilAboveNest {
        g: false,
        k,
        q: lazy(Susp::Fill { g, ds: yys }),
    });
    Step::Call(Susp::MkUnion { p: flat, q: broken })
}
