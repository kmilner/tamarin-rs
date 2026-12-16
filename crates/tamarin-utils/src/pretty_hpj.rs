// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! HughesPJ-faithful pretty-printer Doc engine.
//!
//! Port of `Text.PrettyPrint.HughesPJ` (pretty-1.1.3.6) — the non-annotated
//! module used in production (HS `Text/PrettyPrint/Class.hs`), whose
//! definitions live in `Text/PrettyPrint/Annotated/HughesPJ.hs`.
//!
//! The library's complexity depends on lazy evaluation: each combinator
//! returns one constructor and leaves the rest of the document unevaluated,
//! and `best` evaluates only the first line of each layout alternative it
//! considers.  The port therefore runs on a small call-by-need runtime:
//!
//! * `thunk.rs`: [`Doc`] as a memoised thunk, the weak-head evaluator, and an
//!   iterative `Drop`;
//! * `reduce.rs`: the HughesPJ equations (`reduceDoc`, `beside`, `above`,
//!   `aboveNest`, `sep1`, `fill1`, …), one match arm per equation;
//! * `layout.rs`: `best`, `nicest1`, `fits`, and the PageMode and OneLineMode
//!   printers.
//!
//! This file is the public API: the combinators, rendering, and the
//! HtmlDoc/highlight layer.  No combinator evaluates anything.  Each
//! allocates one suspended thunk, and a list combinator one list cell per
//! item as well, so a combinator costs O(1) for each document it is given.
//! Rendering evaluates each part of a document at most once, and each layout
//! decision looks at no more than a ribbon's width of output, as in HS.  No
//! native recursion grows with the size of a document.
//!
//! Defaults: `lineWidth = 110` (HS src/Main/Console.hs), threaded into
//! HughesPJ's `lineLength` field, `ribbonsPerLine = 1.5` (HS HughesPJ.hs),
//! giving `ribbon = round(110/1.5) = 73` (HS HughesPJ.hs).  Annotations
//! (`AnnotStart`/`AnnotEnd`) are not ported: the output is text only.

mod layout;
mod reduce;
mod thunk;

pub use thunk::Doc;

use std::rc::Rc;

use reduce::{lazy, Susp};
use thunk::{whnf, DocList, Head, Txt};

// HS `flushRight` (`Extension/Prelude.hs`): left-pad with spaces to a
// given character width, no truncation.
use crate::prelude_ext::flush_right;

/// HS `lineWidth` from `src/Main/Console.hs`, threaded into HughesPJ's
/// `lineLength` field.
pub const LINE_LENGTH: usize = 110;
/// HS `ribbonLen = round(lineLength / ribbonsPerLine)` =
/// `round(110/1.5) = 73` (`pretty-1.1.3.6/Text/PrettyPrint/HughesPJ.hs`).
pub const RIBBON: usize = 73;

use std::sync::atomic::{AtomicUsize, Ordering};

/// Width of the bare [`Doc::render`]: the console's 110/73 for the CLI
/// (`src/Main/Console.hs`), or HughesPJ's default 100/67, which the
/// interactive server installs once at startup (HS web `render`).
static DISPLAY_LINE_LENGTH: AtomicUsize = AtomicUsize::new(LINE_LENGTH);
static DISPLAY_RIBBON: AtomicUsize = AtomicUsize::new(RIBBON);

/// HughesPJ's own `style` default — `lineLength = 100`, ribbon
/// `round(100/1.5) = 67`.
///
/// This is the width of every document HS renders WITHOUT threading
/// `Main.Console`'s `lineWidth` through: the whole interactive web surface,
/// and the dot / JSON graph serializers on both the web and the batch side.
/// `LINE_LENGTH`/`RIBBON` above are the console width, which only the CLI's
/// `renderDoc` installs.
pub const DEFAULT_LINE_LENGTH: usize = 100;
pub const DEFAULT_RIBBON: usize = 67;

/// A page wider than any document this tree builds, so every `sep`, `fsep`
/// and `fcat` takes its flat branch and no break is inserted anywhere.
/// HughesPJ's `OneLineMode` ([`Doc::one_line_render`]) is a different string:
/// it takes each `Union`'s line-breaking branch and turns every break into
/// one space.
pub const FLAT_WIDTH: usize = usize::MAX / 4;

/// Override the bare-`render()` display width process-wide (see
/// [`DISPLAY_LINE_LENGTH`]).  Called once by the interactive server with
/// `(DEFAULT_LINE_LENGTH, DEFAULT_RIBBON)`.
pub fn set_display_width(line_length: usize, ribbon: usize) {
    DISPLAY_LINE_LENGTH.store(line_length, Ordering::Relaxed);
    DISPLAY_RIBBON.store(ribbon, Ordering::Relaxed);
}

thread_local! {
    /// The full "HtmlDoc" render mode: a faithful port of HS building every
    /// web pane through the `HtmlDoc Doc` transformer (`Text/PrettyPrint/Html.hs`).
    /// When enabled:
    ///   * [`Doc::text`]/[`Doc::char`] run `escapeHtmlEntities` on their content
    ///     BEFORE it enters the layout, exactly as the `Document (HtmlDoc d)`
    ///     instance (`Html.hs`) — so the stored bytes are already escaped
    ///     and the HughesPJ fill measures each token at its escaped-entity width
    ///     (`<`/`>` = 4, `&`/`'` = 5, `"` = 6).
    ///   * the highlight combinators ([`keyword`]/[`operator`]/[`comment`] via
    ///     [`Doc::highlight`]) wrap their argument in a `<span class="hl_*">…</span>`
    ///     emitted as ZERO-WIDTH text (HS `withTag`, `Html.hs`,
    ///     `highlight`, `Html.hs`), so markup never perturbs line breaks.
    ///     In plain mode they are the identity (HS plain `Doc` instance,
    ///     `Highlight.hs`), so the `--prove` byte-identity corpus is
    ///     untouched (the flag defaults to `false`).
    ///
    /// Scoped via [`HtmlDocGuard`]; presentation-only, never affects verdicts.
    static HTML_MODE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// RAII guard enabling the full HtmlDoc render mode on the current thread until
/// dropped (see [`HTML_MODE`]).  Restores the previous value on drop.
#[must_use = "dropping this guard immediately ends the scope it protects"]
pub struct HtmlDocGuard(bool);

impl HtmlDocGuard {
    /// Enable HtmlDoc mode for the current thread; the previous value is
    /// restored when the returned guard is dropped.
    pub fn enable() -> Self {
        HtmlDocGuard(HTML_MODE.with(|c| c.replace(true)))
    }

    /// Force PLAIN mode for the current thread (previous value restored on
    /// drop).  For plain-text side channels rendered while an enclosing
    /// page render holds an `enable()` guard — e.g. the oracle/tactic
    /// goal strings, which HS produces with the plain `render $
    /// prettyGoal` regardless of the surrounding widget (ProofMethod.hs):
    /// HTML spans/entities in oracle stdin break the oracle's regexes.
    pub fn disable() -> Self {
        HtmlDocGuard(HTML_MODE.with(|c| c.replace(false)))
    }
}

impl Drop for HtmlDocGuard {
    fn drop(&mut self) {
        HTML_MODE.with(|c| c.set(self.0));
    }
}

/// Whether the full HtmlDoc render mode is active on this thread.
///
/// Read only while documents are built, never while one is evaluated:
/// evaluation is deferred until rendering, possibly outside the
/// `HtmlDocGuard` scope the document was built in.
#[inline]
pub fn html_mode() -> bool {
    #[cfg(debug_assertions)]
    debug_assert!(
        !thunk::evaluating(),
        "pretty_hpj: html_mode() read while a document is evaluated; evaluation must be pure"
    );
    HTML_MODE.with(|c| c.get())
}

/// HS `escapeHtmlEntities` (`Text/PrettyPrint/Html.hs`, copied there
/// from blaze-html) — escape the five HTML metacharacters in the exact HS
/// order/mapping so escaped column widths and output bytes match.
pub fn escape_html_entities(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '&' => out.push_str("&amp;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            x => out.push(x),
        }
    }
    out
}

// ============================================================================
// Documents
// ============================================================================

impl Doc {
    /// HS `empty`.
    pub fn empty() -> Doc {
        Doc::shared_empty()
    }

    /// `text s` with `width = s.chars().count()` — the number of
    /// codepoints, exactly matching HS `P.text`'s `length s` (HS
    /// likewise counts codepoints, not terminal columns, so wide glyphs
    /// like CJK count as 1 in both).
    pub fn text<S: AsRef<str>>(s: S) -> Doc {
        let s = s.as_ref();
        // HS `Document (HtmlDoc d)` (`Html.hs`): `text = HtmlDoc . text .
        // escapeHtmlEntities`.  In HtmlDoc mode we escape the content up front so
        // the stored bytes AND the layout width are the escaped form (a `<`
        // costs 4 columns, matching HS).  In plain mode this is the byte-faithful
        // `--prove` path — no escaping, visible-column width.
        if html_mode() {
            let esc = escape_html_entities(s);
            let w = esc.chars().count();
            Doc::text_w(&esc, w)
        } else {
            Doc::text_w(s, s.chars().count())
        }
    }

    /// `text` with explicit width.  Use when `chars().count()` doesn't
    /// match the rendered column count (e.g. zero-width markers).
    pub fn text_w(s: &str, width: usize) -> Doc {
        if s.is_empty() && width == 0 {
            Doc::empty()
        } else {
            Doc::value(Head::TextBeside(
                Txt {
                    s: Rc::from(s),
                    w: width,
                },
                Doc::empty(),
            ))
        }
    }

    /// `text s` for a run that may be EMPTY.  Unlike [`Doc::text`], `""`
    /// stays a zero-width text run instead of collapsing to `empty`, which
    /// is what HughesPJ's `text ""` is: `nilBeside` drops a `<+>` separator
    /// only for `Empty`, so `d <+> text ""` keeps its space while
    /// `d <+> empty` does not.  Use this at any port of a `d <+> text s`
    /// chain over a possibly-absent `s`.
    pub fn text_hs<S: AsRef<str>>(s: S) -> Doc {
        let s = s.as_ref();
        if s.is_empty() {
            Doc::value(Head::TextBeside(
                Txt {
                    s: Rc::from(""),
                    w: 0,
                },
                Doc::empty(),
            ))
        } else {
            Doc::text(s)
        }
    }

    /// HS `char c = text [c]`, also under `HtmlDoc` (`Html.hs`).
    pub fn char(c: char) -> Doc {
        Doc::text(c.encode_utf8(&mut [0u8; 4]))
    }

    /// HS `<>`: `beside_ p False q`.
    pub fn beside(self, other: Doc) -> Doc {
        lazy(Susp::BesideSmart {
            p: self,
            g: false,
            q: other,
            checked_q: false,
        })
    }

    /// HS `<+>`: `beside_ p True q` (beside with one space, unless either
    /// side is `empty`).
    pub fn beside_sp(self, other: Doc) -> Doc {
        lazy(Susp::BesideSmart {
            p: self,
            g: true,
            q: other,
            checked_q: false,
        })
    }

    /// HS `$$`: `above_ p False q` (above, overlapping a short last line of
    /// `self` with an indented first line of `other`).
    pub fn above(self, other: Doc) -> Doc {
        lazy(Susp::AboveSmart {
            p: self,
            g: false,
            q: other,
            checked_q: false,
        })
    }

    /// HS `$+$`: `above_ p True q` (above, never overlapping).
    pub fn above_g(self, other: Doc) -> Doc {
        lazy(Susp::AboveSmart {
            p: self,
            g: true,
            q: other,
            checked_q: false,
        })
    }

    /// HS `nest k p = mkNest k (reduceDoc p)`.
    pub fn nest(self, n: isize) -> Doc {
        lazy(Susp::MkNest {
            k: n,
            p: lazy(Susp::Reduce(self)),
        })
    }

    /// HS `isEmpty`: whether this document is `empty`.  Evaluates only its
    /// head constructor.
    pub fn is_empty(&self) -> bool {
        matches!(whnf(self), Head::Empty)
    }

    /// Render at the process-wide display width (see
    /// [`set_display_width`]): 110/73 for the CLI, 100/67 for the
    /// interactive web server.
    pub fn render(self) -> String {
        self.render_with(
            DISPLAY_LINE_LENGTH.load(Ordering::Relaxed),
            DISPLAY_RIBBON.load(Ordering::Relaxed),
        )
    }

    /// HS `renderStyle` in PageMode at line length `line_length` and ribbon
    /// `ribbon`: `display` of `best lineLength ribbon (reduceDoc doc)`.
    pub fn render_with(self, line_length: usize, ribbon: usize) -> String {
        let mut out = String::new();
        let best = layout::best(line_length as isize, ribbon as isize, self);
        layout::lay(0, best, &mut out, true);
        out
    }

    /// Render assuming `sl_initial` chars have already been emitted on
    /// the current line (e.g. when this Doc is laid out mid-line after
    /// a leading prefix).  Mirrors HS's `get1 w r sl_initial d`.
    /// The returned string is the Doc's rendering with continuation
    /// lines indented to start at column 0 (caller must pad as needed).
    pub fn render_at(self, line_length: usize, ribbon: usize, sl_initial: usize) -> String {
        let mut out = String::new();
        let sl = sl_initial as isize;
        let best = layout::best_at(line_length as isize, ribbon as isize, sl, self);
        // `sl_initial` doesn't appear in `out` (it's just budget bookkeeping);
        // continuation lines come from `lay`'s nest tracking.
        layout::lay(sl, best, &mut out, false);
        out
    }

    /// HS `renderStyle (defaultStyle { mode = OneLineMode })` —
    /// `fullRender OneLineMode … = easyDisplay spaceText (\_ y -> y) …
    /// (reduceDoc doc)` (pretty-1.1.3.6 `Text.PrettyPrint.HughesPJ`,
    /// `fullRender`/`easyDisplay`): every `Union` takes its SECOND
    /// (fully-laid-out) branch — the one guaranteed free of `NoDoc` —
    /// every `Nest` is dropped, and every `NilAbove` (line break) becomes
    /// exactly ONE space.  Used by HS `System/Dot.hs`'s `oneLineRender`
    /// to measure each record field's used width for `renderBalanced`.
    pub fn one_line_render(&self) -> String {
        let mut out = String::new();
        layout::one_line(self.clone(), &mut out);
        out
    }
}

// ============================================================================
// Highlighting + HTML markup (port of Text.PrettyPrint.Highlight / .Html).
// All markup is emitted as ZERO-WIDTH text so it never perturbs the layout
// the plain `--prove` path already produces byte-for-byte.  The highlight
// combinators are the identity in plain mode; the `with_tag`
// helpers are web-pane-only (never reached from `--prove`) and always emit
// their tags, mirroring HS's `HtmlDoc`/`NoHtmlDoc` split.
// ============================================================================

/// HS `HighlightStyle` (`Text/PrettyPrint/Highlight.hs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Hl {
    Keyword,
    Comment,
    Operator,
}

/// HS `hlClass` (`Text/PrettyPrint/Html.hs`).
fn hl_class(h: Hl) -> &'static str {
    match h {
        Hl::Comment => "hl_comment",
        Hl::Keyword => "hl_keyword",
        Hl::Operator => "hl_operator",
    }
}

impl Doc {
    /// HS `highlight` — `withTag "span" [("class", hlClass style)]` in the
    /// `HtmlDoc` instance (`Html.hs`), the identity in the plain `Doc`
    /// instance (`Highlight.hs`).
    pub fn highlight(self, style: Hl) -> Doc {
        if html_mode() {
            with_tag("span", &[("class", hl_class(style))], self)
        } else {
            self
        }
    }
}

/// HS `attribute` (`Html.hs`): ` key="escaped-value"`.
fn push_attribute(buf: &mut String, key: &str, value: &str) {
    buf.push(' ');
    buf.push_str(key);
    buf.push_str("=\"");
    buf.push_str(&escape_html_entities(value));
    buf.push('"');
}

/// HS `withTag tag attrs inner` (`Html.hs`):
/// `unescapedZeroWidthText open <> inner <> unescapedZeroWidthText close`.
/// The open/close tags are ZERO-WIDTH (they don't move any line break), and the
/// inner document is laid out normally.  Used only when building web panes.
pub fn with_tag(tag: &str, attrs: &[(&str, &str)], inner: Doc) -> Doc {
    let mut open = String::from("<");
    open.push_str(tag);
    for (k, v) in attrs {
        push_attribute(&mut open, k, v);
    }
    open.push('>');
    let close = format!("</{tag}>");
    Doc::text_w(&open, 0)
        .beside(inner)
        .beside(Doc::text_w(&close, 0))
}

/// The opening `<span class="hl_*">` tag for a highlight style, or the empty
/// string in plain mode.  Together with [`hl_close`] this is the exact markup
/// HS `withTag "span"`/`highlight` emits (zero-width), exposed for the few
/// String-based printers that wrap an already-rendered MULTI-LINE block (e.g.
/// a `multiComment` around an expanded-formula block); injecting these at the
/// block's start/end is the same mechanism, and it leaves the plain-mode bytes
/// unchanged (both tags are the empty string in plain mode).
pub fn hl_open(style: Hl) -> String {
    if html_mode() {
        format!("<span class=\"{}\">", hl_class(style))
    } else {
        String::new()
    }
}

/// The closing `</span>` tag for a highlight style, or the empty string in
/// plain mode.  See [`hl_open`].  The style is accepted for call-site symmetry
/// with [`hl_open`] (every `</span>` is identical regardless of class).
pub fn hl_close(_style: Hl) -> String {
    if html_mode() {
        "</span>".to_string()
    } else {
        String::new()
    }
}

// -- General highlighters (HS Highlight.hs) -----------------------------

pub fn comment(d: Doc) -> Doc {
    d.highlight(Hl::Comment)
}
pub fn keyword(d: Doc) -> Doc {
    d.highlight(Hl::Keyword)
}
pub fn operator(d: Doc) -> Doc {
    d.highlight(Hl::Operator)
}

pub fn comment_(s: &str) -> Doc {
    comment(Doc::text(s))
}
pub fn keyword_(s: &str) -> Doc {
    keyword(Doc::text(s))
}
pub fn operator_(s: &str) -> Doc {
    operator(Doc::text(s))
}

/// HS `opParens d = operator_ "(" <> d <> operator_ ")"` (`Highlight.hs`).
pub fn op_parens(d: Doc) -> Doc {
    operator_("(").beside(d).beside(operator_(")"))
}

/// HS `parens p = char '(' <> p <> char ')'` (`Text/PrettyPrint/Class.hs`) — PLAIN parens
/// (no highlight), used e.g. around `(modulo AC)`.
pub fn parens(d: Doc) -> Doc {
    Doc::char('(').beside(d).beside(Doc::char(')'))
}

/// HS `doubleQuotes p = char '"' <> p <> char '"'` (`Text/PrettyPrint/Class.hs`).
pub fn double_quotes(d: Doc) -> Doc {
    Doc::text("\"").beside(d).beside(Doc::text("\""))
}

// -- Postprocessing (HS Html.hs) --------------------------------------

/// HS `postprocessHtmlDoc = unlines . map (addBreak . indent) . lines`
/// (`Html.hs`): every line's leading spaces become `&nbsp;` runs, a
/// `<br/>` is appended to every line, and lines are re-joined with `\n` (with a
/// trailing `\n`, matching `unlines`).  `lines` treats `\n` as a terminator, so
/// a trailing `\n` in the input does NOT create an extra empty line.
pub fn postprocess_html(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + s.len() / 4);
    let mut rest = s;
    loop {
        let (line, tail, more) = match rest.find('\n') {
            Some(idx) => (&rest[..idx], &rest[idx + 1..], true),
            None => {
                if rest.is_empty() {
                    break;
                }
                (rest, "", false)
            }
        };
        let mut suffix_offset = 0;
        for c in line.chars() {
            if c != ' ' {
                break;
            }
            out.push_str("&nbsp;");
            suffix_offset += c.len_utf8();
        }
        out.push_str(&line[suffix_offset..]);
        out.push_str("<br/>");
        out.push('\n');
        if !more {
            break;
        }
        rest = tail;
    }
    out
}

// ============================================================================
// List combinators (HS `sep`, `fsep`, `fcat`, `hsep`, `hcat`, `vcat`)
// ============================================================================

/// HS `sep` — try one line (separated by spaces); else vertical.
pub fn sep(ds: Vec<Doc>) -> Doc {
    lazy(Susp::SepX {
        g: true,
        ds: DocList::new(ds),
    })
}

/// HS `fsep` — fill-style paragraph (greedy wrap), space-separated.
pub fn fsep(ds: Vec<Doc>) -> Doc {
    lazy(Susp::Fill {
        g: true,
        ds: DocList::new(ds),
    })
}

/// HS `fcat` — fill-style paragraph, no separator.
pub fn fcat(ds: Vec<Doc>) -> Doc {
    lazy(Susp::Fill {
        g: false,
        ds: DocList::new(ds),
    })
}

/// HS `nestShort' lead finish body =
///   nestShort (length lead + 1) (text lead) (text finish) body
///   = sep [ text lead $$ nest n body, text finish ]`
/// where `$$` is HughesPJ `above` and `n = length lead + 1`
/// (Text/PrettyPrint/Class.hs).  Shared by the formula, fact and
/// SAPIC renderers.
pub fn nest_short_doc(lead: &str, finish: &str, body: Doc) -> Doc {
    let n = lead.chars().count() as isize + 1;
    let above = Doc::text(lead).above(body.nest(n));
    sep(vec![above, Doc::text(finish)])
}

/// HS `hsep = snd . reduceHoriz . foldr (\p q -> Beside p True q) empty`
/// (HughesPJ.hs): `<+>` over the list, `empty` items dropped.
pub fn hsep(ds: Vec<Doc>) -> Doc {
    lazy(Susp::Horiz {
        g: true,
        ds: DocList::new(ds),
    })
}

/// HS `hcat = snd . reduceHoriz . foldr (\p q -> Beside p False q) empty`
/// (HughesPJ.hs): `<>` over the list, `empty` items dropped.
pub fn hcat(ds: Vec<Doc>) -> Doc {
    lazy(Susp::Horiz {
        g: false,
        ds: DocList::new(ds),
    })
}

/// HS `vcat = snd . reduceVert . foldr (\p q -> Above p False q) empty`
/// (HughesPJ.hs): `$$` over the list, `empty` items dropped.
pub fn vcat(ds: Vec<Doc>) -> Doc {
    lazy(Susp::Vert {
        ds: DocList::new(ds),
    })
}

// ============================================================================
// Punctuation helpers (HS `punctuate`).
// ============================================================================

/// `punctuate sep docs` — interleave `sep` after each non-last doc.
/// E.g. `punctuate "," [a;b;c]` → `[a<>"," ; b<>"," ; c]`.
pub fn punctuate(sep: Doc, ds: Vec<Doc>) -> Vec<Doc> {
    let n = ds.len();
    if n == 0 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(n);
    for (i, d) in ds.into_iter().enumerate() {
        if i + 1 == n {
            out.push(d);
        } else {
            out.push(d.beside(sep.clone()));
        }
    }
    out
}

// ============================================================================
// Numbered lists + blank-line vertical join (HS Class.hs `numbered`,
// `numbered'`, `$--$`).
// ============================================================================

/// HS `$--$` (`Text/PrettyPrint/Class.hs`): vertical concatenation with an empty
/// line in between — `caseEmptyDoc`-guarded `d1 $-$ text "" $-$ d2`, where
/// Class's `$-$` is HughesPJ `$+$` (`Text/PrettyPrint/Class.hs`) = [`Doc::above_g`].
/// The separator is [`Doc::text_hs`]`("")` so it survives as a blank line
/// (indented under a surrounding `nest`).
pub fn above_blank(d1: Doc, d2: Doc) -> Doc {
    if d2.is_empty() {
        return d1;
    }
    if d1.is_empty() {
        return d2;
    }
    d1.above_g(Doc::text_hs("")).above_g(d2)
}

/// HS `numbered` (`Text/PrettyPrint/Class.hs`):
/// `foldr1 ($-$) $ intersperse vsep $ map pp $ zip [1..] ds` with
/// `pp (i, d) = text (flushRight nWidth (show i)) <> d` and
/// `nWidth = length (show (length ds))`.  `[]` yields the empty doc.
pub fn numbered(vsep: Doc, ds: Vec<Doc>) -> Doc {
    if ds.is_empty() {
        return Doc::empty();
    }
    let n_width = ds.len().to_string().len();
    let entries: Vec<Doc> = ds
        .into_iter()
        .enumerate()
        .map(|(i, d)| Doc::text(flush_right(n_width, &(i + 1).to_string())).beside(d))
        .collect();
    // `foldr1 ($-$) (intersperse vsep entries)` — right fold over the
    // interleaved list.
    let n = entries.len();
    let mut interleaved: Vec<Doc> = Vec::with_capacity(2 * n - 1);
    for (i, e) in entries.into_iter().enumerate() {
        if i > 0 {
            interleaved.push(vsep.clone());
        }
        interleaved.push(e);
    }
    let mut acc = interleaved
        .pop()
        .expect("numbered: non-empty by construction");
    for d in interleaved.into_iter().rev() {
        acc = d.above_g(acc);
    }
    acc
}

/// HS `numbered'` (`Text/PrettyPrint/Class.hs`):
/// `numbered (text "") . map (text ". " <>)`.
pub fn numbered_prime(ds: Vec<Doc>) -> Doc {
    numbered(
        Doc::text_hs(""),
        ds.into_iter().map(|d| Doc::text(". ").beside(d)).collect(),
    )
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
#[path = "pretty_hpj_tests.rs"]
mod tests;
