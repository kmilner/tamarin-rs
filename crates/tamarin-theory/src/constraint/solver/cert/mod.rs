//! Record proof certificates for the checker. The solver emits events and the
//! writer assembles the selected tree with the evidence for each step. The
//! prover crate builds the Lean module in `crates/tamarin-prover/src/certify.rs`.
//!
//! # Flow
//!
//! 1. For `--cert`, the paired search and export sessions share the source
//!    plan. Recording requests source derivations on demand.
//! 2. When a full proof is expected, the solver logs methods during search
//!    and stored-proof checking. The checked node retains its evidence when
//!    its system is released. A trace uses only the solved system.
//! 3. For each complete proof, `prove::export_certificate_tree_in_session`
//!    walks the recorded steps in case-name order. For unrecorded proofs,
//!    the same walk executes the methods to log them.
//!    In both paths each attempt owns its dropped branches and applications.
//! 4. [`write_certificate`] (`write.rs`) writes the proof tree and logs for
//!    each lemma and adds the referenced rules and sources to a shared
//!    theory file.
//! 5. The prover crate assembles one Lean module from these scratch files.
//!
//! The log is `None` on every system unless an export is running, so
//! proving without an export option is unaffected: each hook is a no-op on
//! `None` and builds no event.  The log takes no part in the equality of
//! systems.  Events are in the names the system had when they were
//! recorded; the renaming at the end of a step is itself an event
//! (`rename`).
//!
//! # Submodules
//!
//! - `log`: `CertLog`, the event log of one system, and `CertSink`, which
//!   collects the dropped branches and the source applications of a replay.
//! - `events`: an event as interned JSON text with what is found in it when
//!   it is recorded, and `Events`, the shared block list of a log.
//! - `ev`: typed constructors of the graph, chain and exploit events (other
//!   events are still built at their hook).
//! - `encode`: the JSON of terms, facts, rules, formulas, goals,
//!   substitutions and positions.
//! - `witness`: the witnesses of contradictions and of derived formulas.
//! - `sources`: [`CertSession`], the session's table of precomputed sources
//!   and the theory file it last wrote, and what a source keeps for export.
//! - `export`: `export_proof`, the proof tree and its evidence.
//! - `fragment`: why a proof is outside the checker's fragment.
//! - `write`: the writer: numbering of sources, the log table, source and
//!   theory records, and [`write_certificate`].
//!
//! # Hooks in the solver
//!
//! Recording happens through hooks that do nothing without a log:
//!
//! - the `System` methods `cert_on`, `cert_emit` (takes a closure that
//!   builds the event), `cert_prune`, `cert_prune_with`,
//!   `cert_store_subst_applied` and `cert_sync_disj` (`constraint/system.rs`);
//! - functions and methods named `cert_*`, which build the events of a
//!   step, in `constraint/solver/` `reduction.rs`, `simplify.rs` and
//!   `sources.rs`;
//! - the `*_traced` variants of the equation store's simplification
//!   (`tools/equation_store.rs`) and of guard matching (`simplify.rs`),
//!   which fill in the trace that the events record;
//! - direct calls of these in `proof_method.rs` (cases of a proof method)
//!   and `rename_precise.rs` (the renaming at the end of a step).
//!
//! Searching for `cert` and `_traced` in `constraint/` and `tools/` finds
//! them.
//!
//! # Format
//!
//! Certificate format version [`CERT_FORMAT_VERSION`], specified in
//! `docs/certificate-format.md`, which cites for each item the writer here.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, OnceLock};
use tamarin_utils::FastMap;

use serde_json::{json, Value};
use tamarin_term::function_symbols::{AcSym, FunSym};
use tamarin_term::lterm::{BVar, LNTerm, LSort, LVar, Name, NameTag};
use tamarin_term::term::Term;
use tamarin_term::vterm::Lit;

use crate::atom::{Atom, ProtoAtom};
use crate::constraint::constraints::{Goal, NodeConc, NodeId, NodePrem, Reason};
use crate::fact::{fact_tag_name, Fact, LNFact};
use crate::formula::BLNTerm;
use crate::guarded::Guarded;
use crate::rule::{IntrRuleACInfo, ProtoRuleName, RuleACInst, RuleInfo};

/// The version of the certificate format this module writes.
pub const CERT_FORMAT_VERSION: u32 = 8;

mod encode;
pub(crate) mod ev;
mod events;
mod export;
mod fragment;
mod log;
mod sources;
#[cfg(test)]
mod tests;
mod witness;
mod write;

pub(crate) use encode::*;
pub(crate) use events::*;
pub use export::*;
use fragment::*;
pub(crate) use log::*;
pub use sources::*;
pub(crate) use witness::*;
pub use write::*;
