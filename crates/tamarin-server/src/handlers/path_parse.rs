// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Parse the wildcard path segment after `/thy/trace/<idx>/<section>/`
//! into a [`TheoryPath`], mirroring Haskell's `parseTheoryPath` in
//! `src/Web/Types.hs`.
//!
//! The frontend URL-encodes spaces and special characters, so we
//! percent-decode each segment first.

use percent_encoding::percent_decode_str;

/// A theory-internal path, mirroring Haskell `TheoryPath`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TheoryPath {
    Help,
    Rules,
    Message,
    Tactic,
    Lemma(String),
    Source {
        kind: SourceKind,
        src_idx: i64,
        case_idx: i64,
    },
    Proof {
        lemma: String,
        sub: Vec<String>,
    },
    Method {
        lemma: String,
        idx: i64,
        sub: Vec<String>,
    },
    Edit(String),
    Add(String),
    Delete(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SourceKind {
    Refined,
    Raw,
}

/// Yesod's `PathMultiPiece TheoryPath`. Axum's `Path` decodes the entire
/// wildcard at once, so use the matched route to locate it in the raw URI.
impl<S: Send + Sync> axum::extract::FromRequestParts<S> for TheoryPath {
    type Rejection = axum::http::StatusCode;

    async fn from_request_parts(
        parts: &mut axum::http::request::Parts,
        state: &S,
    ) -> Result<Self, Self::Rejection> {
        use axum::extract::{MatchedPath, OriginalUri};
        use axum::http::StatusCode;
        let route = MatchedPath::from_request_parts(parts, state)
            .await
            .map_err(|_| StatusCode::INTERNAL_SERVER_ERROR)?;
        let prefix = route
            .as_str()
            .strip_suffix("/{*path}")
            .ok_or(StatusCode::INTERNAL_SERVER_ERROR)?;
        // MatchedPath includes the mount prefix when this router is nested.
        let path = parts
            .extensions
            .get::<OriginalUri>()
            .map_or(&parts.uri, |uri| &uri.0)
            .path();
        let (start, _) = path
            .match_indices('/')
            .nth(prefix.matches('/').count())
            .ok_or(StatusCode::NOT_FOUND)?;
        parse(&path[start + 1..]).ok_or(StatusCode::NOT_FOUND)
    }
}

impl TheoryPath {
    /// Render to the same shape Haskell does (for emitting URLs back
    /// to the frontend).  See `renderTheoryPath` / the
    /// `prefixWithUnderscore` quirk in Haskell.
    pub fn render(&self) -> Vec<String> {
        let segs: Vec<String> = match self {
            TheoryPath::Help => vec!["help".into()],
            TheoryPath::Rules => vec!["rules".into()],
            TheoryPath::Message => vec!["message".into()],
            TheoryPath::Tactic => vec!["tactic".into()],
            TheoryPath::Lemma(n) => vec!["lemma".into(), n.clone()],
            TheoryPath::Source {
                kind,
                src_idx,
                case_idx,
            } => {
                let k = match kind {
                    SourceKind::Refined => "refined",
                    SourceKind::Raw => "raw",
                };
                vec![
                    "cases".into(),
                    k.into(),
                    src_idx.to_string(),
                    case_idx.to_string(),
                ]
            }
            TheoryPath::Proof { lemma, sub } => {
                let mut v = vec!["proof".into(), lemma.clone()];
                v.extend(sub.iter().cloned());
                v
            }
            TheoryPath::Method { lemma, idx, sub } => {
                let mut v = vec!["method".into(), lemma.clone(), idx.to_string()];
                v.extend(sub.iter().cloned());
                v
            }
            TheoryPath::Edit(n) => vec!["edit".into(), n.clone()],
            TheoryPath::Add(n) => vec!["add".into(), n.clone()],
            TheoryPath::Delete(n) => vec!["delete".into(), n.clone()],
        };
        segs.iter().map(|s| prefix_with_underscore(s)).collect()
    }
}

/// Yesod `getUrlRender` of a theory route: `/thy/trace/<idx>/<route>`
/// followed by `path`'s segments (`renderTheoryPath`, Web/Types.hs), each
/// escaped by [`url_path_escape`]. `route` holds the route's own pieces
/// (e.g. `main`, `autoprove/idfs/0/False`), which need no escaping.
pub(crate) fn theory_url(idx: usize, route: &str, path: &TheoryPath) -> String {
    let mut url = format!("/thy/trace/{idx}/{route}");
    for seg in path.render() {
        url.push('/');
        url.push_str(&url_path_escape(&seg));
    }
    url
}

/// One path piece as Yesod renders it: `joinPath` (yesod-core) adds a dash to
/// a piece made only of dashes, then http-types `encodePathSegment`
/// percent-encodes every UTF-8 byte outside `[A-Za-z0-9-_.~:@&=+$,]`.
pub(crate) fn url_path_escape(s: &str) -> String {
    let dashed;
    let s = if s.bytes().all(|b| b == b'-') {
        dashed = format!("-{s}");
        dashed.as_str()
    } else {
        s
    };
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || b"-_.~:@&=+$,".contains(&b) {
            out.push(char::from(b));
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

/// Match Haskell's `prefixWithUnderscore`.  Empty + `_*` strings get
/// an extra leading `_` to avoid the empty-segment trap in Yesod.
pub(crate) fn prefix_with_underscore(s: &str) -> String {
    if s.is_empty() {
        "_".into()
    } else if s.starts_with('_') {
        format!("_{}", s)
    } else {
        s.to_string()
    }
}

/// Inverse of [`prefix_with_underscore`].
pub(crate) fn unprefix_underscore(s: &str) -> String {
    if s == "_" {
        String::new()
    } else if s.starts_with("__") {
        s[1..].to_string()
    } else {
        s.to_string()
    }
}

/// Decode a wildcard-captured URL path into its logical segments: strip
/// leading slashes, split on `/`, drop empty segments, percent-decode,
/// then reverse [`prefix_with_underscore`] per segment.
///
/// Mirrors Haskell's `prefixWithUnderscore` invariant: empty case names
/// are encoded as `_` on the URL so adjacent slashes don't collapse, and
/// segments starting with `_` get a leading extra `_`;
/// [`unprefix_underscore`] reverses that here.  Trailing empty segments
/// are dropped by the empty-segment filter, so a leading-only vs both-end
/// trim of `/` is immaterial.
pub(crate) fn decode_segments(raw: &str) -> Vec<String> {
    raw.trim_start_matches('/')
        .split('/')
        .filter(|s| !s.is_empty())
        .map(|s| percent_decode_str(s).decode_utf8_lossy().to_string())
        .map(|s| unprefix_underscore(&s))
        .collect()
}

/// Parse a wildcard-captured path (e.g. `proof/Alice/case_1/0`) into a
/// `TheoryPath`.  Returns `None` on malformed input.
pub(crate) fn parse(raw: &str) -> Option<TheoryPath> {
    parse_segs(&decode_segments(raw))
}

fn parse_segs(segs: &[String]) -> Option<TheoryPath> {
    let (head, rest) = segs.split_first()?;
    match head.as_str() {
        "help" => Some(TheoryPath::Help),
        "rules" => Some(TheoryPath::Rules),
        "message" => Some(TheoryPath::Message),
        "tactic" => Some(TheoryPath::Tactic),
        "lemma" => rest.first().map(|n| TheoryPath::Lemma(n.clone())),
        "edit" => rest.first().map(|n| TheoryPath::Edit(n.clone())),
        "add" => rest.first().map(|n| TheoryPath::Add(n.clone())),
        "delete" => rest.first().map(|n| TheoryPath::Delete(n.clone())),
        "proof" => {
            // Mirror Haskell `parseProof` (`src/Web/Types.hs`):
            //   parseProof (y:ys) = Just (TheoryProof y ys)
            // i.e. the sub-path is taken AS-IS (after `unprefixUnderscore`
            // each segment).  We do NOT pop trailing empty segments:
            // `proof/<lemma>` is the lemma root (sub = []), while
            // `proof/<lemma>/_` is the sub-path with a single empty
            // case name (sub = [""]) — these are distinct paths in
            // the proof tree (Simplify produces a child with case
            // name "" so this distinction matters at every step).
            let lemma = rest.first()?.clone();
            let sub: Vec<String> = rest.get(1..).unwrap_or(&[]).to_vec();
            Some(TheoryPath::Proof { lemma, sub })
        }
        "method" => {
            // Mirror Haskell `parseMethod` (`src/Web/Types.hs`):
            //   parseMethod (y:z:zs) = safeRead z >>= Just . TheoryMethod y zs
            // i.e. the sub-path is taken AS-IS (after `unprefixUnderscore`
            // each segment) — including a single empty trailing
            // segment, which encodes the inner proof case named "".
            //
            // We intentionally do NOT pop trailing empty segments here
            // (same as the `proof` branch above): the method URL is constructed
            // from the proof-tree path, and each `/_` denotes a real
            // path segment.  Popping would conflate the lemma-root
            // application with applying-at-inner-empty-case (which
            // simplify produces a lot of), routing the click to the
            // wrong node.
            let lemma = rest.first()?.clone();
            // `parseMethod`'s `safeRead z` is the same `ReadS Int` the case
            // indices go through, so `method/<lemma>/1x` and `method/<lemma>/(1)`
            // select method 1 just as `…/1` does.
            let idx = safe_read_int(rest.get(1)?)?;
            let sub: Vec<String> = rest.get(2..).unwrap_or(&[]).to_vec();
            Some(TheoryPath::Method { lemma, idx, sub })
        }
        "cases" => {
            let kind = match rest.first()?.as_str() {
                "refined" => SourceKind::Refined,
                "raw" => SourceKind::Raw,
                _ => return None,
            };
            let src_idx = safe_read_int(rest.get(1)?)?;
            let case_idx = safe_read_int(rest.get(2)?)?;
            Some(TheoryPath::Source {
                kind,
                src_idx,
                case_idx,
            })
        }
        _ => None,
    }
}

/// Haskell `parseCases`'s `safeRead = listToMaybe . map fst . reads`
/// (`src/Web/Types.hs`) at `ReadS Int`: the two case indices are SIGNED, so
/// a negative one parses and reaches the handler, which reproduces Haskell's
/// bounds error (see `handlers::theory::source_case_system`).
///
/// `reads` runs `Text.Read.Lex` over the segment and keeps whatever it did not
/// consume, so the accepted forms are wider than a decimal parse:
///
///   - leading whitespace is skipped and trailing input ignored — `1x` and
///     `1,2` both read as 1;
///   - the number may sit in nested parentheses, whitespace inside allowed:
///     `(-1)`, `( -1 )`, `((1))`.  An unbalanced `(1` is no parse, while a
///     stray `-1)` reads as -1 (the `)` is leftovers);
///   - `-` negates the following NUMBER TOKEN, so `- 1` reads while `-(1)`
///     does not; `+` is no Haskell token at all;
///   - `0x`/`0o` prefix a hexadecimal / octal literal (`0x10` is 16), and
///     there is no binary literal, so `0b101` reads as 0 with `b101` left
///     over — as does a bare `0x`;
///   - a decimal point or exponent followed by a digit makes the token
///     fractional, which is no `Int` (`1.5` and `1e2` are no parse, `1.` reads
///     as 1);
///   - the literal is `fromInteger`'d into a 64-bit `Int`, so an over-long one
///     wraps (`99999999999999999999` reads as 7766279631452241919).
fn safe_read_int(s: &str) -> Option<i64> {
    read_int_token(s).map(|(value, _leftovers)| value)
}

/// One `reads`-style `Int` with the input it did not consume.
///
/// `readNumber`'s `parens` accepts any nesting depth, so the opening run is
/// counted rather than recursed through — the segment is client-supplied and
/// arbitrarily long.
fn read_int_token(s: &str) -> Option<(i64, &str)> {
    let mut head = s.trim_start();
    let mut depth = 0usize;
    while let Some(inner) = head.strip_prefix('(') {
        depth += 1;
        head = inner.trim_start();
    }
    // `-` negates the number token that follows it, and sits INSIDE the parens.
    let (value, mut rest) = match head.strip_prefix('-') {
        Some(after_sign) => {
            let (value, rest) = read_number_token(after_sign.trim_start())?;
            (value.wrapping_neg(), rest)
        }
        None => read_number_token(head)?,
    };
    for _ in 0..depth {
        rest = rest.trim_start().strip_prefix(')')?;
    }
    Some((value, rest))
}

/// One `Text.Read.Lex` number token, converted as `Read Int`'s `convertInt`
/// does.
fn read_number_token(s: &str) -> Option<(i64, &str)> {
    let bytes = s.as_bytes();
    if bytes.first() == Some(&b'0') {
        let radix = match bytes.get(1) {
            Some(b'x' | b'X') => Some(16),
            Some(b'o' | b'O') => Some(8),
            _ => None,
        };
        // Without digits behind it the prefix is not a literal: the `0` is the
        // whole token and the rest is leftovers.
        if let Some(digits) = radix.and_then(|r| read_digits(&s[2..], r)) {
            return Some(digits);
        }
    }
    let (value, rest) = read_digits(s, 10)?;
    if is_fractional_suffix(rest) {
        return None;
    }
    Some((value, rest))
}

/// Digits in `radix`, accumulated the way `fromInteger` truncates to `Int`.
fn read_digits(s: &str, radix: u32) -> Option<(i64, &str)> {
    let mut value: i64 = 0;
    let mut end = 0;
    for (i, c) in s.char_indices() {
        let Some(digit) = c.to_digit(radix) else {
            break;
        };
        value = value
            .wrapping_mul(i64::from(radix))
            .wrapping_add(i64::from(digit));
        end = i + c.len_utf8();
    }
    if end == 0 {
        return None;
    }
    Some((value, &s[end..]))
}

/// Whether what follows the digits turns them into a fractional literal — a
/// `.` or an exponent, each with at least one digit behind it.
fn is_fractional_suffix(rest: &str) -> bool {
    let bytes = rest.as_bytes();
    match bytes.first() {
        Some(b'.') => bytes.get(1).is_some_and(u8::is_ascii_digit),
        Some(b'e' | b'E') => match bytes.get(1) {
            Some(b'+' | b'-') => bytes.get(2).is_some_and(u8::is_ascii_digit),
            other => other.is_some_and(u8::is_ascii_digit),
        },
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn help_and_rules() {
        assert_eq!(parse("help"), Some(TheoryPath::Help));
        assert_eq!(parse("/help/"), Some(TheoryPath::Help));
        assert_eq!(parse("rules"), Some(TheoryPath::Rules));
    }
    #[test]
    fn lemma_basic() {
        assert_eq!(
            parse("lemma/Alice"),
            Some(TheoryPath::Lemma("Alice".into()))
        );
    }
    #[test]
    fn proof_path() {
        let p = parse("proof/Alice/case_1/0").unwrap();
        assert!(
            matches!(p, TheoryPath::Proof { lemma, sub } if lemma == "Alice" && sub == vec!["case_1", "0"])
        );
    }
    #[test]
    fn method_path() {
        let p = parse("method/Alice/3/0").unwrap();
        assert!(
            matches!(p, TheoryPath::Method { lemma, idx, sub } if lemma == "Alice" && idx == 3 && sub == vec!["0"])
        );
    }
    /// [`TheoryPath::render`] runs every segment through
    /// [`prefix_with_underscore`].  An empty case name therefore appears in
    /// the URL as `_`.  A case name that starts with `_` gets one more `_`.
    /// The [`unprefix_underscore`] call in [`decode_segments`] removes that
    /// prefix again.  A rendered path therefore parses back to the path it
    /// came from.
    #[test]
    fn render_prefixes_underscores_and_round_trips() {
        let p = TheoryPath::Proof {
            lemma: "X".into(),
            sub: vec![String::new(), "_a".into()],
        };
        assert_eq!(p.render(), vec!["proof", "X", "_", "__a"]);
        for p in [
            TheoryPath::Help,
            TheoryPath::Lemma("_L".into()),
            TheoryPath::Proof {
                lemma: "X".into(),
                sub: vec![],
            },
            TheoryPath::Proof {
                lemma: "X".into(),
                sub: vec![String::new(), "_a".into()],
            },
            TheoryPath::Method {
                lemma: "X".into(),
                idx: 3,
                sub: vec![String::new()],
            },
        ] {
            let url = p.render().join("/");
            assert_eq!(parse(&url), Some(p.clone()), "{p:?} rendered as {url}");
        }
    }
    /// Pinned against the oracle's `next/<unknown>/lemma/<x>` echo, which
    /// re-renders the parsed path through `getUrlRender`.
    #[test]
    fn url_escaping_matches_yesod() {
        for (name, url) in [
            ("a~b:c@d&e=f+g$h,i", "a~b:c@d&e=f+g$h,i"),
            ("a\u{e9}b", "a%C3%A9b"),
            ("a b!'*();", "a%20b%21%27%2A%28%29%3B"),
            ("-", "--"),
            ("--", "---"),
            ("_x", "__x"),
        ] {
            assert_eq!(
                theory_url(1, "main", &TheoryPath::Lemma(name.into())),
                format!("/thy/trace/1/main/lemma/{url}"),
            );
        }
    }
    /// `parseCases`'s `safeRead` reads `Int`, so the case indices are signed:
    /// `cases/raw/-1/1` parses (and then raises the same bounds error as
    /// `cases/raw/0/1` in the handler).
    #[test]
    fn case_indices_are_signed() {
        assert_eq!(
            parse("cases/raw/-1/1"),
            Some(TheoryPath::Source {
                kind: SourceKind::Raw,
                src_idx: -1,
                case_idx: 1,
            })
        );
        assert_eq!(
            parse("cases/refined/007/-0"),
            Some(TheoryPath::Source {
                kind: SourceKind::Refined,
                src_idx: 7,
                case_idx: 0,
            })
        );
        assert_eq!(parse("cases/raw/-/1"), None);
        assert_eq!(parse("cases/raw/1"), None);
    }

    /// Every form of [`safe_read_int`]'s doc comment, each pinned against the
    /// oracle through the `/thy/trace/1/json/cases/refined/<i>/1` route.
    #[test]
    fn case_indices_read_haskell_int_tokens() {
        let read = |s: &str| safe_read_int(s);
        // Trailing input is leftovers, leading whitespace is skipped.
        assert_eq!(read("1x"), Some(1));
        assert_eq!(read("1,2"), Some(1));
        assert_eq!(read("1 "), Some(1));
        assert_eq!(read("  1"), Some(1));
        assert_eq!(read("\t-1"), Some(-1));
        assert_eq!(read("-1x"), Some(-1));
        assert_eq!(read("-1)"), Some(-1));
        // Parentheses, nested, whitespace inside — but balanced, and the
        // number token must be complete before the `)`.
        assert_eq!(read("(-1)"), Some(-1));
        assert_eq!(read("((-1))"), Some(-1));
        assert_eq!(read("( -1 )"), Some(-1));
        assert_eq!(read("(1)x"), Some(1));
        assert_eq!(read("(1"), None);
        assert_eq!(read("(1x)"), None);
        // `-` negates a number token, not an expression; `+` is no token.
        assert_eq!(read("- 1"), Some(-1));
        assert_eq!(read("-(1)"), None);
        assert_eq!(read("+1"), None);
        // Hexadecimal and octal literals; no binary ones, and a prefix with no
        // digits behind it is just the `0`.
        assert_eq!(read("0x10"), Some(16));
        assert_eq!(read("0o10"), Some(8));
        assert_eq!(read("0b101"), Some(0));
        assert_eq!(read("0x"), Some(0));
        assert_eq!(read("0xg"), Some(0));
        assert_eq!(read("007"), Some(7));
        // A fractional literal is no `Int`; a `.` with no digit behind it is
        // leftovers.
        assert_eq!(read("1.5"), None);
        assert_eq!(read("1e2"), None);
        assert_eq!(read("1E+2"), None);
        assert_eq!(read("1."), Some(1));
        assert_eq!(read("1e"), Some(1));
        // Not numbers at all.
        assert_eq!(read("'1'"), None);
        assert_eq!(read(""), None);
        assert_eq!(read("-"), None);
        // `fromInteger` truncates to a 64-bit `Int`.
        assert_eq!(read("99999999999999999999"), Some(7766279631452241919));
        assert_eq!(read("-99999999999999999999"), Some(-7766279631452241919));
        // Nesting depth is bounded only by the segment length, and the segment
        // comes from the URL.
        let deep = format!("{}-1{}", "(".repeat(100_000), ")".repeat(100_000));
        assert_eq!(read(&deep), Some(-1));
        // One `)` short: still unbalanced, still no parse.
        assert_eq!(read(&deep[..deep.len() - 1]), None);
    }
    // Haskell `parseProof (y:ys) = Just (TheoryProof y ys)`: no trailing
    // strip — `proof/<lemma>` is the root (sub=[]), `proof/<lemma>/_`
    // is the inner sub-path with single empty case (sub=[""]).
    #[test]
    fn proof_root_vs_inner_empty_case() {
        let root = parse("proof/Alice").unwrap();
        assert!(
            matches!(&root, TheoryPath::Proof { lemma, sub } if lemma == "Alice" && sub.is_empty()),
            "got {:?}",
            root
        );
        let inner = parse("proof/Alice/_").unwrap();
        assert!(
            matches!(&inner, TheoryPath::Proof { lemma, sub } if lemma == "Alice" && sub == &[""]),
            "got {:?}",
            inner
        );
    }
    // Method path: `method/<lemma>/<N>` applies method N at lemma root
    // (sub=[]); `method/<lemma>/<N>/_` applies at the inner empty-case
    // sub-path (sub=[""]).  Without this distinction the click on a
    // post-simplify sub-case's method list would resolve to the
    // wrong proof node.
    #[test]
    fn method_root_vs_inner_empty_case() {
        let root = parse("method/Alice/1").unwrap();
        assert!(
            matches!(&root, TheoryPath::Method { lemma, idx, sub }
            if lemma == "Alice" && *idx == 1 && sub.is_empty()),
            "got {:?}",
            root
        );
        let inner = parse("method/Alice/1/_").unwrap();
        assert!(
            matches!(&inner, TheoryPath::Method { lemma, idx, sub }
            if lemma == "Alice" && *idx == 1 && sub == &[""]),
            "got {:?}",
            inner
        );
    }
}
