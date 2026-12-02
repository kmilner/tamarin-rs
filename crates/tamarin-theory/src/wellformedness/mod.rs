// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Wellformedness checks over a Tamarin theory.
//!
//! Port of `Theory.Tools.Wellformedness` from
//! `lib/theory/src/Theory/Tools/Wellformedness.hs`.  Each check function
//! corresponds to a Haskell `*Report` / `*Check` function, grouped by the HS
//! family it belongs to: [`rules`] walks the rules, [`facts`] the
//! `factReports` group, [`lemmas`] the lemma annotations and the
//! `--prove`/`--lemma` arguments, [`formulas`] (with [`check_terms`]) the
//! lemma and restriction formulas, [`mult`] the multiplication restriction,
//! and [`equations`] the subterm-convergence and AC-coherence warnings.
//!
//! [`check_wellformedness`] is HS's `checkWellformedness`
//! (Wellformedness.hs): one pass over the translated theory that
//! runs the checks in the order of HS's list literal.  Both drivers — the
//! batch CLI (`run.rs`) and the web server's theory load (`theory_io.rs`) —
//! call it once, after the SAPIC and accountability translations, so the
//! rules SAPIC generated and the lemmas accountability appended are in
//! scope.  Both paths hand it the file's live Maude handle when startup
//! succeeds, which variant validation needs. Without Maude, static checks
//! remain available, but explicit variant families cannot be validated and
//! must not be admitted for later proof search.
//!
//! Every check reads the theory's items through `Theory::items`,
//! [`Theory::rules`] and [`Theory::lemmas`], which hand them out in item
//! order, and nothing in the pass reorders that list: an item's index in
//! `Theory::items` is its identity, and the report follows it.

use std::collections::BTreeSet;

use tamarin_term::algebra_session::AlgebraSession;
use tamarin_term::lterm::{LNTerm, LVar};
use tamarin_term::pretty::pretty_nterm;

use crate::pretty_hpj::{self as hpj, Doc};
use crate::rule::{pretty_proto_rule_name, ProtoRuleE};
use crate::theory::Theory;
use crate::tools::rule_variants::VariantsError;

pub mod check_terms;
pub mod equations;
pub mod facts;
pub mod formulas;
pub mod lemmas;
pub mod mult;
pub mod rules;
pub mod variants;

// =============================================================================
// Error type
// =============================================================================

/// A wellformedness diagnostic. `topic` matches exactly the underlined
/// header string Tamarin emits (e.g. `"Reserved names"`,
/// `"Fact arity issues"`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WfError {
    /// Short title used for grouping/ordering — matches HS's
    /// `underlineTopic` argument exactly (e.g. `"Reserved names"`).
    pub topic: String,
    /// Fully-formatted HS-style block for this entry.  When multiple
    /// `WfError`s share a topic the `format_wf_block` formatter
    /// concatenates the messages, separated by blank lines, beneath
    /// the topic header (which is part of `message`).  Rendered at
    /// HughesPJ's default style, the plain `render` that `addComment`
    /// (TheoryObject.hs) applies.
    pub message: String,
    /// Fatal batch errors render the same document with Console.renderDoc's
    /// wider style. Keep its rendered text because Doc contains non-Send Rc
    /// nodes, while reports are also stored in shared server state.
    console_message: Option<String>,
}

impl WfError {
    pub fn new(topic: impl Into<String>, message: impl Into<String>) -> Self {
        WfError {
            topic: topic.into(),
            message: message.into(),
            console_message: None,
        }
    }

    /// A `WfError` whose body is a ready `Doc`, framed the way
    /// `prettyWfErrorReport` frames a plain topic group:
    /// `text topic $-$ nest 2 body`, rendered into
    /// [`WfError::message`].
    pub fn block(topic: impl Into<String>, body: Doc) -> Self {
        let topic = topic.into();
        let message = Doc::text(&topic)
            .above_g(body.nest(2))
            .render_with(hpj::DEFAULT_LINE_LENGTH, hpj::DEFAULT_RIBBON);
        WfError {
            topic,
            message,
            console_message: None,
        }
    }

    /// A block with an underlined heading, retaining the bare grouping topic.
    /// Haskell opts into `underlineTopic` per check; accountability uses plain
    /// headings and must not inherit the rule checks' formatting.
    pub fn underlined_block(topic: impl Into<String>, body: Doc) -> Self {
        let topic = topic.into();
        let block = Doc::text(underline_topic(&topic)).above_g(body.nest(2));
        let message = block
            .clone()
            .render_with(hpj::DEFAULT_LINE_LENGTH, hpj::DEFAULT_RIBBON);
        let console_message = Some(block.render_with(hpj::LINE_LENGTH, hpj::RIBBON));
        WfError {
            topic,
            message,
            console_message,
        }
    }

    pub(crate) fn console_message(&self) -> &str {
        self.console_message.as_deref().unwrap_or(&self.message)
    }

    /// A `WfError` whose body is HS's `text info $-$ nest 2 (fsep $ punctuate
    /// comma cells)` paragraph fill — `unboundCheck`
    /// (Wellformedness.hs), `reservedFactNameRules'`
    /// (Wellformedness.hs) and `specialFactsUsage'`
    /// (Wellformedness.hs).
    ///
    /// HS builds such a body as ONE `Doc` and lets the layout engine break it,
    /// so a cell that overruns the ribbon does not merely get a line of its
    /// own: it breaks at its OWN `sep`/`fsep`/`fcat` points, dropping
    /// `prettyLNFact`'s closing `)` onto the next line and refilling the
    /// argument list at the `nestShort'` indent
    /// (Text/PrettyPrint/Class.hs).  `cells` are those documents —
    /// `prettyLNFact` (Theory/Model/Fact.hs) or `prettyLVar`
    /// (`prettyVarList`, TheoryObject.hs) — and the body is laid out
    /// here, into [`WfError::message`].
    ///
    /// `info` is HS's `text info`, the body's first line; the `nest 2`
    /// `prettyWfErrorReport` applies to every body of a topic group
    /// (Wellformedness.hs) is baked in, because the break decisions
    /// depend on the body's absolute column.
    pub fn filled(topic: impl Into<String>, info: impl Into<String>, cells: Vec<Doc>) -> Self {
        // HS `fsep $ punctuate comma cells` with `comma = char ','`
        // (Text/PrettyPrint/Class.hs).
        let list = hpj::fsep(hpj::punctuate(Doc::char(','), cells));
        // `above_g` is HughesPJ's `$+$`, which HS's `$-$` maps to
        // (Text/PrettyPrint/Class.hs); `info` is a single `text` (its
        // `<->` join cannot break), so it keeps its trailing spaces on the
        // line above the fill.
        let message = Doc::text(info.into())
            .above_g(list.nest(2))
            .nest(2)
            .render_with(hpj::DEFAULT_LINE_LENGTH, hpj::DEFAULT_RIBBON);
        WfError {
            topic: topic.into(),
            message,
            console_message: None,
        }
    }
}

pub type WfReport = Vec<WfError>;

// =============================================================================
// The pass
// =============================================================================

/// Port of HS `checkWellformedness` (Wellformedness.hs): every
/// check of HS's list literal, run once over the TRANSLATED theory, in that
/// list's order.
///
/// HS's `incompleteMSRs :: Bool` is a literal `False` at its only call site
/// (`checkTranslatedTheory`, TheoryLoader.hs), so `factReports`' two
/// `inexistentActions` arms are unreachable and stay unported; the parameter
/// is absent here.  HS's `SignatureWithMaude` argument reaches only
/// `ruleVariantsReport` and `acCoherenceReport`; every other check that needs
/// the signature reads it off the theory (`get (sigpMaudeSig . thySignature)
/// thy`, Wellformedness.hs), which is what `thy.signature` is here.
///
/// Variant checks need a live Maude process. Without it, theories declaring
/// explicit families return an error, even if those families might be valid:
/// missing validation must not become permission to use them after recovery.
/// With a handle, call [`crate::tools::rule_variants::populate_rule_variants`]
/// first: the no-variant check reads those cached computation results.
/// `acCoherenceReport` (appended after the list) also asks the algebra
/// backend, so it is absent without a handle.
/// Frontends normally use [`crate::closed_theory::close_theory`],
/// which owns that ordering and the subsequent fatal-error policy.
pub fn check_wellformedness(
    thy: &Theory,
    algebra: Option<&AlgebraSession>,
) -> Result<WfReport, VariantsError> {
    // WF reports are plain text even when the interactive caller is building
    // an HTML document. Keep that invariant at the pass boundary so every
    // current and future sub-report is covered uniformly.
    let _plain = crate::pretty_hpj::HtmlDocGuard::disable();
    let variants = match algebra {
        Some(algebra) => variants::explicit_variants_report(thy, algebra)?,
        None if thy.rules().any(|r| !r.rule_ac.is_empty()) => {
            return Err(VariantsError::MissingMaudeForExplicitVariants);
        }
        None => Vec::new(),
    };
    let mut report = lemmas::check_if_lemmas_in_theory(thy);
    report.extend(rules::unbound_report(thy));
    report.extend(rules::fresh_names_report(thy));
    report.extend(rules::public_names_report(thy));
    report.extend(rules::rule_sorts_report(thy));
    report.extend(variants);
    report.extend(facts::fact_reports(thy));
    report.extend(formulas::formula_reports(thy));
    report.extend(lemmas::lemma_attribute_report(thy));
    report.extend(mult::mult_restricted_report(thy));
    report.extend(rules::nat_well_sorted_report(thy));
    report.extend(equations::subterm_convergence_report(&thy.signature));
    // HS appends `acCoherenceReport sig` after the list. It asks the
    // signature's algebra backend, so it is absent without a handle, like
    // `ruleVariantsReport`.
    if let Some(algebra) = algebra {
        report.extend(equations::ac_coherence_report(algebra));
    }
    Ok(report)
}

/// The ordered set of distinct topic strings present in `report`.
pub fn topics(report: &WfReport) -> BTreeSet<String> {
    report.iter().map(|e| e.topic.clone()).collect()
}

// =============================================================================
// Helpers — rules and report formatting
// =============================================================================

/// HS `thyProtoRules` (Wellformedness.hs): the macro-applied E-rule
/// of every rule item, in item order.
fn thy_proto_rules(thy: &Theory) -> impl Iterator<Item = &ProtoRuleE> {
    thy.rules().map(|opr| &opr.rule)
}

/// HS `showRuleCaseName` (Theory/Model/Rule.hs): `render
/// . ruleInfo prettyProtoRuleName prettyIntrRuleACInfo . ruleName`, whose
/// protocol-rule arm is all a [`ProtoRuleE`] reaches.
fn show_rule_case_name(ru: &ProtoRuleE) -> String {
    pretty_proto_rule_name(&ru.info.name).render()
}

/// HS `quote cs = '`' : cs ++ "'"` (Wellformedness.hs).
fn quote(s: &str) -> String {
    format!("`{}'", s)
}

/// HS `wrappedText = fsep . map text . words` (Wellformedness.hs).
fn wrapped_text(s: &str) -> Doc {
    hpj::fsep(s.split_whitespace().map(Doc::text).collect())
}

/// HS `prettyVarList = fsep . punctuate comma . map prettyLVar`
/// (TheoryObject.hs), whose `prettyLVar = text . show` (LTerm.hs) makes
/// each cell a leaf.
fn pretty_var_list(vars: &[LVar]) -> Doc {
    hpj::fsep(hpj::punctuate(
        Doc::char(','),
        vars.iter().map(|v| Doc::text(v.to_string())).collect(),
    ))
}

/// HS `prettyLNTermList = fsep . punctuate comma . map prettyLNTerm`
/// (Wellformedness.hs).
fn pretty_lnterm_list(ts: &[LNTerm]) -> Doc {
    hpj::fsep(hpj::punctuate(
        Doc::char(','),
        ts.iter().map(pretty_nterm).collect(),
    ))
}

/// Build an HS `underlineTopic` block: `"<title>\n<====>\n"` where the
/// underline matches the title length exactly (counting any trailing
/// space).  Mirrors `underlineTopic` in `Theory.Tools.Wellformedness`.
pub fn underline_topic(title: &str) -> String {
    let len = title.chars().count();
    let mut s = String::with_capacity(title.len() + len + 2);
    s.push_str(title);
    s.push('\n');
    for _ in 0..len {
        s.push('=');
    }
    s.push('\n');
    s
}

/// HS `numbered'` index width: `nWidth = length (show n)` where `n` is the
/// number of items (PrettyPrint/Class.hs).  Each index is rendered as
/// `flushRight nWidth (show i)` — i.e. left-padded with spaces to this width —
/// so a 1-of-10+ list prints ` 1.`…`10.`.
fn numbered_index_width(count: usize) -> usize {
    count.to_string().len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn block_heading_style_is_explicit() {
        let plain = WfError::block("Topic", Doc::text("body"));
        let underlined = WfError::underlined_block("Topic", Doc::text("body"));
        assert_eq!(plain.topic, underlined.topic);
        assert_eq!(plain.message, "Topic\n  body");
        assert_eq!(underlined.message, "Topic\n=====\n\n  body");
    }
}
