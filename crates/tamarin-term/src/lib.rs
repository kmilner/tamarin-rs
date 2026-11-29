// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Term language for the Tamarin prover (Rust port).
//!
//! Modules ported (mapping to Haskell):
//! - [`function_symbols`] ← `Term.Term.FunctionSymbols`
//! - [`term`] ← `Term.Term.Raw` (raw term type + AC-normalising smart constructors)
//! - [`vterm`] ← `Term.VTerm` (`Lit<C, V>` and helpers)
//! - [`lterm`] ← `Term.LTerm` (sorts, names, LVar, BVar, HasFrees, rename)
//! - [`bind`] ← `Control.Monad.Bind` over `LVar` keys, plus `Term.LTerm`'s
//!   `someInst` and `renamePrecise`
//! - [`pretty`] ← pretty-printing helpers (`prettyLNTerm`/`prettyTerm`)
//! - [`subst`] ← `Term.Substitution.SubstVFree` (generic free substitution)
//! - [`subst_vfresh`] ← `Term.Substitution.SubstVFresh` (fresh-range substitution)
//! - [`rewriting`] ← `Term.Rewriting.Definitions` (Equal, Match, RRule)
//! - [`builtin`] ← `Term.Builtin.{Signature, Convenience, Rules}`
//! - [`subterm_rule`] ← `Term.SubtermRule`
//! - [`positions`] ← `Term.Positions` (AC-aware position math)
//! - [`maude_sig`] ← `Term.Maude.Signature`
//! - [`maude_proc`] ← `Term.Maude.Process` (the algebra session: spawns and
//!   drives the Maude subprocess, or on native and proved-only answers
//!   through `lean_unification`; AC unification, matching, normalization
//!   and variants)
//! - [`maude_parse`] / [`maude_print`] / [`maude_types`] ←
//!   `Term.Maude.{Parser, ...}` (Maude reply parsing, term printing,
//!   and the LNTerm↔Maude conversion context)
//! - [`unification`] ← `Term.Unification` — **non-AC fragment only**
//!   (AC unification goes to the algebra backend via [`maude_proc`])
//! - [`macro_expand`] ← `Term.Macro`
//! - [`subsumption`] ← `Term.Subsumption`
//! - [`norm`] ← `Term.Rewriting.Norm` (normalizes through [`maude_proc`])
//! - [`intern`] ← (no HS analog) global write-once intern pools for
//!   symbol/variable names
//! - [`tags`] ← the lemma and fact tag enums of `Items/LemmaItem.hs` and
//!   `Theory/Model/Fact.hs`, kept here because `tamarin-parser` and
//!   `tamarin-theory` both carry them
//!
//! Without a Haskell counterpart (the backends of `--algebra-backend`, see
//! README.md, "Algebra backends"):
//! - [`algebra_backend`] — the choice of backend
//! - [`algebra_provenance`] — which component answered each algebra question
//! - `lean_unification` (with `lean-unification`) — requests to and replies
//!   from the proved Lean exports, and native's variant proposers
//! - `maude_ranks`, `unifier_presentation`, `lean_identity` (with
//!   `lean-unification`) — Maude's term order, witness names and identity
//!   tables for those requests
//!
//! Not ported:
//! - `Term.Narrowing.{Variants, Variants.Check, Variants.Compute, Narrow}`
//!   (variants come from Maude or from the Lean library)

pub mod algebra_backend;
pub mod algebra_provenance;
pub mod apply;
pub mod bind;
pub mod builtin;
pub mod function_symbols;
pub mod intern;
// The wire tests include the differential fuzzer of `examples/`, which names
// this crate as its users do.
#[cfg(all(test, feature = "lean-unification"))]
extern crate self as tamarin_term;
#[cfg(feature = "lean-unification")]
pub mod lean_unification;
pub mod lterm;
pub mod macro_expand;
pub mod maude_parse;
pub mod maude_print;
pub mod maude_proc;
#[cfg(feature = "lean-unification")]
pub(crate) mod maude_ranks;
pub mod maude_sig;
pub mod maude_types;
pub mod norm;
pub mod positions;
pub mod pretty;
pub mod rewriting;
pub mod subst;
pub mod subst_vfresh;
pub mod subsumption;
pub mod subterm_rule;
pub mod tags;
pub mod term;
pub mod unification;
#[cfg(feature = "lean-unification")]
mod unifier_presentation;
pub mod vterm;

#[cfg(feature = "lean-unification")]
mod lean_identity;
