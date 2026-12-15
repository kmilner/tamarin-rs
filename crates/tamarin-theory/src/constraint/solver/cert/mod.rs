//! Proof certificates, the recording half.  A found proof is replayed with
//! recording on: the solver logs every rule application of each step as
//! events, and the writer turns the proof tree and its logs into
//! certificate files from which a checker rebuilds and justifies each step
//! without running Tamarin.  The other half, the assembly of a Lean module
//! from these files, is `crates/tamarin-prover/src/certify.rs`.
//!
//! # Flow
//!
//! 1. The ordinary proof search runs; nothing is recorded.
//! 2. For each complete proof of a lemma to certify, `run.rs` of the prover
//!    crate uses a replay session (`ProverSession::for_lean_replay` for
//!    `--cert`, `for_certificate_replay` for `--cert-dir`, in `prove.rs`),
//!    whose `ProofContext::cert` holds a [`CertSession`], and calls
//!    `prove::export_certificate_tree_in_session`.
//! 3. That calls `export_proof` (`export.rs`): the lemma's initial system
//!    gets a `CertLog`, and every method of the found proof is executed
//!    again, single-threaded.  The solver hooks append events to the log of
//!    the system they act on; a case split clones the log into each case.
//!    Sources precomputed in the replay session record their cases into the
//!    session's source table.
//! 4. [`write_certificate`] (`write.rs`) writes the lemma file (proof tree
//!    and logs) and adds the rule and source records it refers to to the
//!    theory file shared by the theory's lemma files.
//! 5. With `--cert-dir` these files are the output.  With `--cert` they go
//!    to a scratch directory, and the prover crate's `certify` module
//!    assembles one Lean module from them.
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
//! - `export`: `export_proof`, the replay into the proof tree.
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
pub const CERT_FORMAT_VERSION: u32 = 7;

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
