// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Structured tactics and their pretty-printing.
//!
//! Mirrors the Haskell reference:
//!   - data type:  `Theory.Constraint.System.Tactic / Prio / Deprio`
//!     (lib/theory/src/Theory/Constraint/System.hs)
//!   - parser:     `Theory.Text.Parser.Tactics`
//!     (lib/theory/src/Theory/Text/Parser/Tactics.hs)
//!   - pretty:     `prettyTactic` (lib/theory/src/TheoryObject.hs)
//!
//! Tactics are parsed directly into [`Tactic`] by `tamarin-parser`; this
//! module renders that shared representation.

pub use tamarin_parser::{PrioBlock, SelectorExpr, SelectorLeaf, SelectorPredicate, Tactic};

/// Render via the ported HS `prettyTactic` (TheoryObject.hs).
pub fn render(tactic: &Tactic) -> String {
    use crate::pretty_hpj::{self as hpj, Doc};
    hpj::vcat(vec![
        hpj::keyword_("tactic").beside(Doc::text(format!(": {}", tactic.name))),
        hpj::keyword_("presort").beside(Doc::text(format!(": {}", tactic.presort))),
        hpj::sep(vec![
            hpj::vcat(
                tactic
                    .prios
                    .iter()
                    .map(|b| render_block("prio", b))
                    .collect(),
            ),
            hpj::vcat(
                tactic
                    .deprios
                    .iter()
                    .map(|b| render_block("deprio", b))
                    .collect(),
            ),
        ]),
    ])
    .render()
}

/// `ppBlock` for one block: `<kw>: {ranking}` $-$ nest-2 prettified lines.
fn render_block(kw: &str, b: &PrioBlock) -> crate::pretty_hpj::Doc {
    use crate::pretty_hpj::{self as hpj, Doc};
    hpj::vcat(vec![
        hpj::keyword_(kw).beside(Doc::text(format!(": {{{}}}", b.ranking))),
        hpj::vcat(b.selectors.iter().map(render_selector).collect()).nest(2),
    ])
}

/// Keep quoted arguments intact and highlight only the selector operators.
fn render_selector(selector: &SelectorExpr) -> crate::pretty_hpj::Doc {
    use crate::pretty_hpj::{self as hpj, Doc};
    match selector {
        SelectorExpr::Leaf(leaf) => Doc::text(leaf.source()),
        SelectorExpr::Not(expr) => hpj::operator_("not").beside_sp(render_selector(expr)),
        SelectorExpr::And(left, right) => render_selector(left)
            .beside_sp(hpj::operator_("&"))
            .beside_sp(render_selector(right)),
        SelectorExpr::Or(left, right) => render_selector(left)
            .beside_sp(hpj::operator_("|"))
            .beside_sp(render_selector(right)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(name: &str, body: &str) -> Tactic {
        parse_tactic(&format!("tactic: {name}\n{body}"))
    }

    fn parse_tactic(text: &str) -> Tactic {
        let source = format!("theory T begin\n{text}\nend");
        tamarin_parser::parse_theory(&source, &[])
            .expect("tactic parses")
            .items
            .into_iter()
            .find_map(|item| match item {
                tamarin_parser::TheoryItem::Tactic(tactic) => Some(tactic),
                _ => None,
            })
            .expect("tactic item")
    }

    #[test]
    fn saved_tactic_preserves_quoted_arguments() {
        let source = r#"tactic: whitespace
presort: S
prio: {id}
  regex ".*!KU\( KDF\(<Ksession.*"
  regex "a  b" & not regex "x | y"
  defaultNoise "a  b" "diff"
deprio: {id}
  regex "  leading and trailing  " | regex "a & b not c""#;
        let tactic = parse_tactic(source);
        let saved = render(&tactic);
        assert_eq!(saved, source);
        assert_eq!(parse_tactic(&saved), tactic);
    }

    #[test]
    fn html_tactics_highlight_keywords_and_operators_and_escape_text() {
        let tactic = parse(
            "example",
            "prio: {id}\n regex \"<tag>  & not | x\" & not regex \"other\"\n",
        );
        let _html = crate::pretty_hpj::HtmlDocGuard::enable();
        let html = render(&tactic);
        assert!(
            html.contains("class=\"hl_keyword\">tactic</span>"),
            "{html}"
        );
        assert!(html.contains("class=\"hl_keyword\">prio</span>"), "{html}");
        assert!(
            html.contains("class=\"hl_operator\">&amp;</span>"),
            "{html}"
        );
        assert!(html.contains("class=\"hl_operator\">not</span>"), "{html}");
        assert!(html.contains("&lt;tag&gt;  &amp; not | x"), "{html}");
        assert!(!html.contains("<tag>"));
    }

    /// HS spthy `identLetter` excludes `.` (Token.hs), so a function name
    /// containing `.` is not tokenized as one identifier: HS parses `foo` then
    /// requires a `"` and rejects the `.` (confirmed against the HS prover:
    /// `unexpected "." expecting letter or digit or """`). The Rust parser
    /// likewise stops the function name at `.`, leaving invalid input for the
    /// enclosing theory parser to reject.
    #[test]
    fn dot_is_not_an_ident_letter() {
        let source = "theory T begin\ntactic: x\nprio:\n  foo.bar \"a\"\nend";
        assert!(tamarin_parser::parse_theory(source, &[]).is_err());
        // A dot-free name parses normally.
        let t = parse("x", "prio:\n  regex \"a\"\n");
        assert_eq!(t.prios[0].selectors.len(), 1);
        assert!(matches!(
            t.prios[0].selectors[0],
            SelectorExpr::Leaf(ref l) if l.source() == r#"regex "a""#
        ));
    }
}
