// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

use super::*;

/// The hpj-layout table: `name, width, ribbon, doc, expected`.  `doc` is a
/// `Text.PrettyPrint.HughesPJ` expression in Haskell syntax and `expected`
/// the bytes pretty-1.1.3.6 renders it to at that line length and ribbon
/// (`\n` and `\\` escaped).
const HPJ_CASES: &str = include_str!("hpj_cases.tsv");

/// A value of the HughesPJ expression subset the table uses.
enum Val {
    Doc(Doc),
    List(Vec<Doc>),
    Int(isize),
    Str(String),
}

impl Val {
    fn doc(self) -> Doc {
        match self {
            Val::Doc(d) => d,
            _ => panic!("expected a Doc"),
        }
    }
    fn list(self) -> Vec<Doc> {
        match self {
            Val::List(ds) => ds,
            _ => panic!("expected a [Doc]"),
        }
    }
}

/// A recursive-descent reader of HughesPJ expressions: string and char
/// literals, integers, lists, parentheses, the combinators `text`, `char`,
/// `zeroWidthText`, `empty`, `nest`, `sep`, `fsep`, `fcat`, `hcat`, `hsep`,
/// `vcat` and `punctuate`, and the operators `<>`/`<+>` (infixl 6) and
/// `$$`/`$+$` (infixl 5).  `text ""` is HS's zero-width text, not `empty`.
struct Expr<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> Expr<'a> {
    fn parse(src: &'a str) -> Doc {
        let mut e = Expr { src, pos: 0 };
        let d = e.above().doc();
        e.skip_ws();
        assert_eq!(e.pos, src.len(), "trailing input in {src:?}");
        d
    }

    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn skip_ws(&mut self) {
        self.pos = self.src.len() - self.rest().trim_start().len();
    }

    fn eat(&mut self, tok: &str) -> bool {
        self.skip_ws();
        if self.rest().starts_with(tok) {
            self.pos += tok.len();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, tok: &str) {
        assert!(self.eat(tok), "expected {tok:?} at {:?}", self.rest());
    }

    fn above(&mut self) -> Val {
        let mut d = self.beside();
        loop {
            if self.eat("$+$") {
                d = Val::Doc(d.doc().above_g(self.beside().doc()));
            } else if self.eat("$$") {
                d = Val::Doc(d.doc().above(self.beside().doc()));
            } else {
                return d;
            }
        }
    }

    fn beside(&mut self) -> Val {
        let mut d = self.atom();
        loop {
            if self.eat("<+>") {
                d = Val::Doc(d.doc().beside_sp(self.atom().doc()));
            } else if self.eat("<>") {
                d = Val::Doc(d.doc().beside(self.atom().doc()));
            } else {
                return d;
            }
        }
    }

    /// A combinator applied to its arguments.
    fn app(&mut self, ident: &str) -> Val {
        match ident {
            "empty" => Val::Doc(Doc::empty()),
            "text" => match self.atom() {
                Val::Str(s) => Val::Doc(Doc::text_hs(s)),
                _ => panic!("text takes a string"),
            },
            "char" => match self.atom() {
                Val::Str(s) => Val::Doc(Doc::char(s.chars().next().unwrap())),
                _ => panic!("char takes a char"),
            },
            // HS `zeroWidthText`, the markup run `with_tag` builds.  The port
            // never builds an empty one, so the tables do not use it either.
            "zeroWidthText" => match self.atom() {
                Val::Str(s) if !s.is_empty() => Val::Doc(Doc::text_w(&s, 0)),
                _ => panic!("zeroWidthText takes a non-empty string"),
            },
            "nest" => match self.atom() {
                Val::Int(k) => Val::Doc(self.atom().doc().nest(k)),
                _ => panic!("nest takes an Int"),
            },
            "punctuate" => {
                let p = self.atom().doc();
                Val::List(punctuate(p, self.atom().list()))
            }
            "sep" => Val::Doc(sep(self.atom().list())),
            "fsep" => Val::Doc(fsep(self.atom().list())),
            "fcat" => Val::Doc(fcat(self.atom().list())),
            "hcat" => Val::Doc(hcat(self.atom().list())),
            "hsep" => Val::Doc(hsep(self.atom().list())),
            "vcat" => Val::Doc(vcat(self.atom().list())),
            other => panic!("unknown combinator {other:?}"),
        }
    }

    fn atom(&mut self) -> Val {
        self.skip_ws();
        let rest = self.rest();
        let ident_len = rest
            .find(|c: char| !c.is_ascii_alphabetic())
            .unwrap_or(rest.len());
        if ident_len > 0 {
            self.pos += ident_len;
            self.app(&rest[..ident_len])
        } else if self.eat("(") {
            let v = if self.rest().starts_with('-') {
                Val::Int(self.int())
            } else {
                self.above()
            };
            self.expect(")");
            v
        } else if self.eat("[") {
            let mut ds = Vec::new();
            if !self.eat("]") {
                loop {
                    ds.push(self.above().doc());
                    if self.eat("]") {
                        break;
                    }
                    self.expect(",");
                }
            }
            Val::List(ds)
        } else if rest.starts_with('"') || rest.starts_with('\'') {
            let quote = rest.chars().next().unwrap();
            let end = rest[1..].find(quote).expect("unterminated literal");
            self.pos += end + 2;
            Val::Str(rest[1..=end].to_string())
        } else {
            Val::Int(self.int())
        }
    }

    fn int(&mut self) -> isize {
        let rest = self.rest();
        let len = rest
            .char_indices()
            .find(|&(i, c)| !(c.is_ascii_digit() || (i == 0 && c == '-')))
            .map_or(rest.len(), |(i, _)| i);
        self.pos += len;
        rest[..len]
            .parse()
            .unwrap_or_else(|_| panic!("expected an expression at {rest:?}"))
    }
}

fn unescape(s: &str) -> String {
    let mut out = String::new();
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('\\') => out.push('\\'),
                other => panic!("bad escape \\{other:?}"),
            }
        } else {
            out.push(c);
        }
    }
    out
}

#[test]
fn every_hpj_layout_row_renders_as_hughes_pj() {
    let mut rows = 0;
    for line in HPJ_CASES.lines().skip(1) {
        let cols: Vec<&str> = line.split('\t').collect();
        let [name, width, ribbon, doc, expected] = cols[..] else {
            panic!("malformed row: {line:?}");
        };
        let out = Expr::parse(doc).render_with(width.parse().unwrap(), ribbon.parse().unwrap());
        assert_eq!(out, unescape(expected), "{name}:\n{out}");
        rows += 1;
    }
    assert!(rows > 0);
}

/// The differential fuzz table: seeded random documents with the bytes the
/// real pretty-1.1.3.6 renders, from `scripts/capture_hpj_fuzz.py`.
/// Columns: `name, mode, width, ribbon, doc, expected`; `mode` is `page`
/// ([`Doc::render_with`]) or `oneline` ([`Doc::one_line_render`]).
const HPJ_FUZZ_CASES: &str = include_str!("hpj_fuzz_cases.tsv");

#[test]
fn every_hpj_fuzz_row_renders_as_hughes_pj() {
    let mut rows = 0;
    let mut failures = Vec::new();
    for line in HPJ_FUZZ_CASES.lines() {
        if line.starts_with('#') || line.starts_with("name\t") {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        let [name, mode, width, ribbon, doc, expected] = cols[..] else {
            panic!("malformed row: {line:?}");
        };
        let d = Expr::parse(doc);
        let out = match mode {
            "page" => d.render_with(width.parse().unwrap(), ribbon.parse().unwrap()),
            "oneline" => d.one_line_render(),
            other => panic!("{name}: unknown mode {other:?}"),
        };
        if out != unescape(expected) {
            failures.push(format!(
                "{name} ({mode} {width}/{ribbon}): {doc}\n  want {expected:?}\n  got  {out:?}"
            ));
        }
        rows += 1;
    }
    assert!(rows > 1000, "fuzz table too small: {rows} rows");
    assert!(
        failures.is_empty(),
        "{} of {rows} fuzz rows differ from pretty-1.1.3.6; first ones:\n{}",
        failures.len(),
        failures[..failures.len().min(8)].join("\n")
    );
}

// ---------------------------------------------------------------------------
// Scaling: rendering work is linear in the output, and nothing recurses
// natively in proportion to the document.
// ---------------------------------------------------------------------------

/// `f(a, b, …)` the way `pp_fun` (`tamarin-term` `pretty.rs`) prints an
/// application: `text "f(" <> fsep (punctuate comma args) <> text ")"`.
fn fun(f: &str, args: Vec<Doc>) -> Doc {
    Doc::text(format!("{f}("))
        .beside(fsep(punctuate(Doc::char(','), args)))
        .beside(Doc::text(")"))
}

/// A balanced binary term of the given depth, built without sharing.
fn tree(depth: u32) -> Doc {
    if depth == 0 {
        Doc::text("~k")
    } else {
        fun("f", vec![tree(depth - 1), tree(depth - 1)])
    }
}

/// `g(~k, …, ~k)` with `n` arguments: one `fsep` of `n` items.
fn wide(n: usize) -> Doc {
    fun("g", (0..n).map(|_| Doc::text("~k")).collect())
}

/// A formula-like nest of `sep`s, the shape `nest_short_doc` and the formula
/// printers build.
fn nested_sep(depth: u32) -> Doc {
    if depth == 0 {
        Doc::text("A(x)")
    } else {
        sep(vec![
            Doc::text("All x."),
            nested_sep(depth - 1).nest(2),
            Doc::text("==>"),
            nested_sep(depth - 1).nest(2),
        ])
    }
}

/// `vcat` of `n` lines, each a short `fsep`.
fn lines(n: usize) -> Doc {
    vcat(
        (0..n)
            .map(|i| fsep(vec![Doc::text(format!("line{i}")), Doc::text("=")]).nest(2))
            .collect(),
    )
}

/// Render `d` at the CLI width; the output and the number of suspensions
/// the evaluator applied.
fn measured(d: Doc) -> (String, u64) {
    let before = thunk::applies();
    let out = d.render_with(LINE_LENGTH, RIBBON);
    (out, thunk::applies() - before)
}

/// The evaluator's work per output byte stays flat as a document grows 16×.
/// The eager engine this replaced did about 5× the work per doubling of a
/// term (an f(·,·) tree of depth 14 took 24 s to render).  The bounds leave
/// room for the mild logarithmic factor of nested layout choices: a tree
/// measured 17.6 steps/byte at depth 8, 21.3 at depth 12 and 24.2 at depth 16.
#[test]
fn rendering_work_is_linear_in_the_output() {
    let shapes: [(&str, fn(u32) -> Doc, u32, u32); 4] = [
        ("tree", tree, 8, 12),
        ("wide", |e| wide(1 << e), 8, 12),
        ("nested_sep", nested_sep, 6, 10),
        ("lines", |e| lines(1 << e), 8, 12),
    ];
    for (name, build, small, large) in shapes {
        let (s_out, s_work) = measured(build(small));
        let (l_out, l_work) = measured(build(large));
        assert!(
            l_out.len() >= 12 * s_out.len(),
            "{name}: inputs too close in size"
        );
        let s_rate = s_work as f64 / s_out.len() as f64;
        let l_rate = l_work as f64 / l_out.len() as f64;
        assert!(
            l_rate <= 1.5 * s_rate && l_rate <= 32.0,
            "{name}: {s_rate:.2} steps/byte at {} bytes, {l_rate:.2} at {} bytes",
            s_out.len(),
            l_out.len()
        );
    }
}

/// Rendering a large document needs no stack in proportion to it: the
/// eager engine overflowed the 8 MiB main stack on a term of depth 12.
#[test]
fn rendering_a_large_document_runs_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let deep = tree(14).render_with(LINE_LENGTH, RIBBON);
            assert_eq!(deep.matches("~k").count(), 1 << 14);
            let broad = wide(100_000).render_with(LINE_LENGTH, RIBBON);
            assert_eq!(broad.matches("~k").count(), 100_000);
            let flat = tree(14).one_line_render();
            assert!(!flat.contains('\n'));
        })
        .expect("spawn the small-stack thread")
        .join()
        .expect("rendering on a 256 KiB stack");
}

#[test]
fn fits_uses_the_frame_stack_for_long_lines() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            const N: usize = 512;
            let flat = fun("LIST", vec![Doc::text("x"); N]);
            assert_eq!(
                flat.render_with(FLAT_WIDTH, FLAT_WIDTH),
                format!("LIST({})", vec!["x"; N].join(", "))
            );
            let markup = fcat(vec![Doc::text_w("<b>", 0); N]);
            assert_eq!(markup.render_with(LINE_LENGTH, RIBBON), "<b>".repeat(N));
        })
        .expect("spawn the small-stack thread")
        .join()
        .expect("layout choices fit a 256 KiB stack");
}

#[test]
fn html_mode_is_one_engine_flag() {
    // One flag drives the whole engine: `html_mode()` reports what
    // `HtmlDocGuard` set, and `Doc::text` escapes and measures against the
    // same flag.
    assert!(!html_mode());
    {
        let _g = HtmlDocGuard::enable();
        assert!(html_mode());
        assert_eq!(Doc::text("<a>").render(), "&lt;a&gt;");
    }
    assert!(!html_mode());
    assert_eq!(Doc::text("<a>").render(), "<a>");
}

#[test]
fn escape_html_entities_basics() {
    assert_eq!(
        escape_html_entities("<a href=\"x\">&'</a>"),
        "&lt;a href=&quot;x&quot;&gt;&amp;&#39;&lt;/a&gt;"
    );
}

#[test]
fn tall_document_with_suffix() {
    let column = vcat(vec![Doc::text("x"); 50_000]);
    let doc = column.above_g(Doc::text("end"));
    assert_eq!(doc.render(), "x\n".repeat(50_000) + "end");
}
