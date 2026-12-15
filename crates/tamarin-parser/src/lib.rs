// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Surface parser for Tamarin's `.spthy` security-protocol theory files.
//!
//! Port of `Theory.Text.Parser.*` from `lib/theory/src/Theory/Text/Parser/`.
//!
//! This is a *syntax-level* parser: it produces a loose AST that mirrors
//! the surface syntax. Variables carry the `tamarin_term::lterm::LSort`
//! the Haskell parser assigns them, but the rest of the semantic
//! enrichment the Haskell parser does inline (arity validation, rule `let`
//! substitution, `_restrict` expansion, macro expansion, scope analysis) is
//! deferred to a later elaboration pass. The goal is to recognise every well-formed
//! `.spthy` file that Tamarin's Haskell parser accepts, with one deliberate
//! preprocessor restriction: `#ifdef`, `#else`, and `#endif` occupy standalone
//! physical lines (indentation and trailing comments are allowed). Active code
//! parses comments and quoted contents normally. In inactive branches, every
//! conditional line is structural and all other text is opaque, including
//! malformed declarations and unmatched quotes/brackets.
//!
//! Diagnostics use Rust source spans and semantic error kinds. Exact Parsec
//! expectation lists and GHC exception call stacks are not a compatibility goal.

pub mod ast;
pub mod lexer;
pub mod parse_error;
pub mod parser;
pub mod proof_tree;

pub use ast::*;
pub use parse_error::{DiagnosticLabel, IllegalDiffReason, ParseContext, ParseErrorKind};
pub use parser::{
    parse_diff_theory, parse_diff_theory_with_base, parse_intruder_rules, parse_theory,
    parse_theory_with_base, parse_theory_with_includes, parse_theory_with_manifest,
    parse_theory_with_rule_check, IncludedFile, InputAlias, ParseError, RuleConflictCheck,
};
pub use proof_tree::parse_proof_tree;
