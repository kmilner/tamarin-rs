// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of `Term.Maude.Process` — an algebra session with optional Maude transport.
//!
//! Spawns `maude -interactive -no-tecla -no-banner -no-wrap -batch`,
//! feeds it a `fmod MSG ... endfm` module describing the term algebra,
//! and exposes `unify`, `match`, `variants`, and `reduce` operations.
//! Proved-only sessions create no process: they answer through the Lean
//! library and fail explicitly when a request is outside what it supports.
//! Native sessions create none either: they run the Maude backend's code and
//! hand each request that backend sends to Maude to the Lean library.
//!
//! The protocol is line-oriented: every command ends with `.\n` and
//! Maude's response ends with the prompt `Maude> `.

use std::io::{Read, Write};
use std::ops::Deref;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};

use crate::algebra_backend::AlgebraBackend;
#[cfg(feature = "lean-unification")]
use crate::algebra_provenance::VariantRoute;
use crate::algebra_provenance::{Command as Asked, Origin, Provenance};
use crate::lterm::LNTerm;
use crate::maude_parse;
use crate::maude_print::{pp_mterm_into, pp_mterm_list_into, pp_theory};
use crate::maude_sig::MaudeSig;
use crate::maude_types::{lterm_to_mterm_global, mterm_to_lnterm, ConvCtx, MSubst, MTerm};
use crate::rewriting::Equal;
use tamarin_utils::cancellation;
use tamarin_utils::fresh::MonadFresh;

const PROMPT: &[u8] = b"Maude> ";

/// A single open application result and the argument bindings used to obtain
/// it. Range variables are shared between the bindings and the result. A
/// branch is scoped to the query. Rename both together in any larger scope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ApplicationVariant {
    pub bindings: Vec<(crate::lterm::LVar, LNTerm)>,
    pub value: LNTerm,
}

/// Errors that can arise from the Maude bridge.
#[derive(Debug)]
pub enum MaudeError {
    Cancelled,
    /// The proved exports cannot complete this operation (proved-only or native).
    UnsupportedOperation(&'static str),
    /// A native runtime/packet error invalidated this session.
    NativeFailure(String),
    /// stdin/stdout I/O failure talking to the Maude subprocess.
    Io(std::io::Error),
    /// The `maude` binary could not be launched (e.g. not found on PATH).
    Spawn(String),
    /// Maude's reply could not be parsed.
    Parse(maude_parse::ParseError),
    /// Protocol or term back-conversion error not covered by the above.
    Other(String),
}

impl std::fmt::Display for MaudeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MaudeError::UnsupportedOperation(op) => {
                write!(f, "the proved algebra exports do not support {op}")
            }
            MaudeError::NativeFailure(reason) => {
                write!(f, "native algebra backend failed: {reason}")
            }
            MaudeError::Cancelled => f.write_str("request cancelled"),
            MaudeError::Io(e) => write!(f, "io error: {}", e),
            MaudeError::Spawn(s) => write!(f, "spawn error: {}", s),
            MaudeError::Parse(e) => write!(f, "parse error: {}", e),
            MaudeError::Other(s) => write!(f, "{}", s),
        }
    }
}
impl std::error::Error for MaudeError {}
impl From<cancellation::Cancelled> for MaudeError {
    fn from(_: cancellation::Cancelled) -> Self {
        Self::Cancelled
    }
}
impl From<std::io::Error> for MaudeError {
    fn from(e: std::io::Error) -> Self {
        MaudeError::Io(e)
    }
}
impl From<maude_parse::ParseError> for MaudeError {
    fn from(e: maude_parse::ParseError) -> Self {
        MaudeError::Parse(e)
    }
}

// An open natural sum can belong to Maude's kind without having a declared
// sort. The free factorer only looks at an application's result sort.
fn contains_kind_sum(t: &LNTerm) -> bool {
    use crate::function_symbols::{nat_one_sym, AcSym, FunSym};
    use crate::lterm::LSort;
    use crate::maude_types::sort_of_name;
    use crate::term::Term;
    use crate::vterm::Lit;
    let Term::App(f, args) = t else { return false };
    (*f == FunSym::Ac(AcSym::NatPlus)
        && (args.len() < 2
            || args.iter().any(|a| match a {
                Term::Lit(Lit::Var(v)) => v.sort != LSort::Nat,
                Term::Lit(Lit::Con(c)) => sort_of_name(c) != LSort::Nat,
                Term::App(FunSym::NoEq(g), xs) => *g != nat_one_sym() || !xs.is_empty(),
                Term::App(h, _) => *h != FunSym::Ac(AcSym::NatPlus),
            })))
        || args.iter().any(contains_kind_sum)
}

/// Whether `eqs` has an open natural sum that the free unifier cannot sort,
/// under a signature with natural numbers. A caller of the free unifier then
/// hands the whole request to the backend, as [`factor_unification`] does.
/// Such a sum has an operand that is not a natural number, which the
/// wellformedness check "Nat Sorts" reports, so a theory that passes it
/// never has one.
pub fn has_kind_sum(sig: &MaudeSig, eqs: &[Equal<LNTerm>]) -> bool {
    sig.enable_nat
        && eqs
            .iter()
            .any(|e| contains_kind_sum(&e.lhs) || contains_kind_sum(&e.rhs))
}

/// The Maude backend's split of a unification request: the unifier of its
/// free part, and the AC/C equations left for the engine with that unifier
/// applied. `None` when the free part alone has no unifier.
fn factor_unification(
    sig: &MaudeSig,
    eqs: &[Equal<LNTerm>],
) -> Option<(
    crate::subst::Subst<crate::lterm::Name, crate::lterm::LVar>,
    Vec<Equal<LNTerm>>,
)> {
    // The free factorer cannot sort an open natural sum: the engine gets the
    // whole request.
    if has_kind_sum(sig, eqs) {
        return Some((crate::subst::Subst::empty(), eqs.to_vec()));
    }
    // HS unifyLTermFactored retains the local bindings and delays AC/C
    // equations in a single traversal. Skolem constants use their wire sort.
    crate::unification::unify_lterm_factored(&crate::maude_types::sort_of_name, eqs.to_vec())
}

/// A unification request of the equation store split as the store keeps its
/// answer ([`MaudeHandle::certified_unify_split`]): the free unifier, the
/// equations it leaves (with it applied), and their unifiers, which are
/// composed with it. No unifiers are listed when no equation is left.
#[derive(Clone)]
pub struct UnifySplit {
    pub free: crate::subst::Subst<crate::lterm::Name, crate::lterm::LVar>,
    pub residual: Vec<Equal<LNTerm>>,
    pub unifiers: Vec<Vec<(crate::lterm::LVar, LNTerm)>>,
}

/// What the store's free unifier proposes for a request on proved-only
/// ([`MaudeHandle::free_split`]): its unifier, the equations it leaves, and
/// where it leaves some, the family native lists for them with that family's
/// compositions with the free unifier.
#[cfg(feature = "lean-unification")]
struct FreeSplit {
    free: crate::subst::Subst<crate::lterm::Name, crate::lterm::LVar>,
    residual: Vec<Equal<LNTerm>>,
    native: Option<(
        crate::lean_unification::Substitutions,
        crate::lean_unification::Substitutions,
    )>,
}

/// True if `t` contains any function symbol whose head matches one in
/// `reducible`.  Used as a fast-path predicate for `reduce`: if the
/// term contains no reducible symbols at all, `reduce` is the
/// identity, and we can skip the Maude IPC round-trip.
fn term_has_reducible_sym(t: &LNTerm, reducible: &crate::function_symbols::FunSig) -> bool {
    t.any_fun_sym(|f| reducible.contains(f))
}

/// Both structural reduction shortcuts read derived symbol sets. A caller can
/// edit the source theory after its last refresh. Validate the live rule heads
/// once when the immutable session is opened.
fn reduction_heads_indexed(sig: &MaudeSig) -> bool {
    use crate::function_symbols::{AcSym, FunSym};
    use crate::term::Term;
    sig.rrules().iter().all(|rule| {
        let Term::App(head, _) = &rule.lhs else {
            return false;
        };
        sig.reducible_fun_syms.contains(head)
            && !(matches!(head, FunSym::NoEq(_) | FunSym::Ac(AcSym::AcFct(_)))
                && sig.irreducible_fun_syms.contains(head))
    })
}

/// Whether the free unifier of the Maude backend ([`factor_unification`])
/// solves `eqs` alone, leaving no AC or C equation for the engine, by a test
/// that unifies nothing. It may say `false` of a request the free unifier
/// solves alone, never `true` of one it does not.
///
/// The free unifier compares two AC or C terms only where the request puts
/// them face to face, or where a variable bound to one meets another. So the
/// test walks the two sides of each equation together through the free
/// operators they share, and asks that it find no two applications of one AC
/// or C operator face to face, no natural-number sum, and no term with an AC
/// or C operator facing anything but a variable that occurs nowhere else in
/// the request. Such a variable is bound once, to that term, and its binding
/// never enters another comparison; every other binding is free of AC and C
/// operators. Two other applications face to face are a clash: the request
/// has no unifier at all, here as modulo AC and C, and the walk need not look
/// inside them.
#[cfg(feature = "lean-unification")]
pub(crate) fn solved_by_free_unifier(eqs: &[Equal<LNTerm>]) -> bool {
    use crate::function_symbols::{AcSym, FunSym};
    use crate::lterm::{HasFrees, LVar};
    use crate::term::Term;
    use crate::vterm::Lit;
    let sum = FunSym::Ac(AcSym::NatPlus);
    // The variables that face a term with an AC or C operator.
    let mut binders: Vec<LVar> = Vec::new();
    let mut pairs: Vec<(&LNTerm, &LNTerm)> = Vec::with_capacity(2 * eqs.len());
    pairs.extend(eqs.iter().map(|e| (&e.lhs, &e.rhs)));
    while let Some(pair) = pairs.pop() {
        match pair {
            (Term::Lit(Lit::Var(_)), Term::Lit(Lit::Var(_))) => {}
            (Term::Lit(Lit::Var(v)), t) | (t, Term::Lit(Lit::Var(v))) => {
                let mut plain = true;
                if t.any_fun_sym(|f| match f {
                    FunSym::Ac(_) | FunSym::C(_) => {
                        plain = false;
                        *f == sum
                    }
                    _ => false,
                }) {
                    return false;
                }
                if !plain {
                    binders.push(*v);
                }
            }
            (Term::App(f, ls), Term::App(g, rs)) => match f {
                _ if *f == sum || *g == sum => return false,
                FunSym::NoEq(_) | FunSym::List if f == g && ls.len() == rs.len() => {
                    pairs.extend(ls.iter().zip(rs.iter()));
                }
                FunSym::Ac(_) | FunSym::C(_) if f == g => return false,
                // A clash.
                _ => {}
            },
            // A constant: equal, or a clash.
            _ => {}
        }
    }
    if binders.is_empty() {
        return true;
    }
    // Each of them occurs once: where it faces that term.
    let mut seen = vec![0usize; binders.len()];
    for e in eqs {
        for side in [&e.lhs, &e.rhs] {
            side.for_each_free(&mut |v| {
                if let Some(at) = binders.iter().position(|b| b == v) {
                    seen[at] += 1;
                }
            });
        }
    }
    seen.iter().all(|&n| n == 1)
}

/// True if `t` contains NO Ac- or C-headed application anywhere.  Backs
/// the per-rule LHS flags `maude_sig::StRules` carries — behind
/// `MaudeHandle::reduce_by_structure` and `norm::go_nf`'s per-rule
/// dispatch: `nf_via_haskell`'s pure st-rule arm matches with the no-AC
/// matcher (`solve_match_lterm_no_ac`), whose `match_raw` raises
/// `NeedsAC` only at Ac-vs-Ac / C-vs-C positions — so the matcher is
/// complete (never misses a match Maude would find) exactly when the
/// PATTERN (the rule LHS) is Ac/C-free.  Rules failing this predicate
/// need the Maude-backed path (`norm::rule_applies_ac`).
pub(crate) fn term_ac_c_free(t: &LNTerm) -> bool {
    use crate::function_symbols::FunSym;
    t.all_fun_syms(|f| !matches!(f, FunSym::Ac(_) | FunSym::C(_)))
}

/// Statistics on Maude operations performed via this handle.
#[derive(Debug, Default, Clone, Copy)]
pub struct MaudeStats {
    pub unify_count: u64,
    /// Unification requests the proved Lean export answered afresh. Always
    /// zero on the Maude backend.
    pub lean_unify_count: u64,
    /// Existence questions for unification the proved Lean existence export
    /// decided afresh, without listing a family. Always zero on the Maude
    /// backend.
    pub lean_unify_exists_count: u64,
    pub match_count: u64,
    pub norm_count: u64,
    pub var_count: u64,
}

/// Hit/miss tallies, per session, against the session's shared
/// memo caches (`SharedMaudeCaches`: `reduce`, `unifiable`, `reply`).  A
/// hit is counted when the cache `get` succeeds; a miss when a job
/// computed the value and inserted it.  The bumps are always
/// maintained (negligible cost); only the one-line-per-session summary is
/// gated, printed to STDERR (never stdout) from `SharedMaudeCaches`'s
/// `Drop` when `TAM_MAUDE_CACHE_STATS` is set.  Diagnostic only — reaches
/// no `--prove` output path.
#[derive(Default)]
struct MaudeCacheStats {
    reduce_hits: AtomicU64,
    reduce_misses: AtomicU64,
    unifiable_hits: AtomicU64,
    unifiable_misses: AtomicU64,
    reply_hits: AtomicU64,
    reply_misses: AtomicU64,
    /// The session's totals of the `lean_*` counters of [`MaudeStats`].
    lean_unify: AtomicU64,
    lean_unify_unspelled: AtomicU64,
    /// Requests the free unifier solves alone ([`solved_by_free_unifier`])
    /// read under the names the algebra library proposed itself, and those
    /// for which it proposed none that the naming export took.
    lean_unify_self_named: AtomicU64,
    lean_unify_self_declined: AtomicU64,
    /// Requests named with the names [`spelling_as_maude`] proposes: all
    /// others, and those it declined.
    lean_unify_spelled: AtomicU64,
    lean_unify_exists: AtomicU64,
    /// On native, the delayed equations of a request answered by the port of
    /// Maude's unification algorithm, and those it gave up on or could not
    /// take, which the proved total unifier answered instead.
    maude_port: AtomicU64,
    maude_port_gave_up: AtomicU64,
    maude_port_declined: AtomicU64,
    /// On native and proved-only, the families of variants the contract
    /// export of Maude's listings answered without the checker (on
    /// proved-only, on a table the certifier did not accept, once the
    /// checker accepted them), and the
    /// requests on which it gave up, which then went, on native, to the
    /// generator below unless its search had run out, and on proved-only to
    /// its own route; and those give-ups by the export's reason: its search
    /// ran out of fuel or work, the equations are not AC-coherent (or an
    /// observation has a kind-level product), the equations are not the
    /// table's rules, a check failed, anything else.
    maude_variants_proved: AtomicU64,
    maude_variants_proved_gave_up: AtomicU64,
    maude_variants_proved_gave_up_exhausted: AtomicU64,
    maude_variants_proved_gave_up_incoherent: AtomicU64,
    maude_variants_proved_gave_up_rules: AtomicU64,
    maude_variants_proved_gave_up_check: AtomicU64,
    maude_variants_proved_gave_up_other: AtomicU64,
    /// On native, among the requests the contract export did not answer, the
    /// families of variants the generator of Maude's listings proposed and
    /// the checker accepted, and the requests on which native's own route
    /// answered instead: the generator gave up, the checker refused its
    /// family, or a term was outside the theory. Proved-only asks no
    /// generator: it counts under `maude_variants_refused` the export's
    /// families the checker refused, and under `maude_variants_declined` the
    /// requests the export did not take (a term outside the theory, a table
    /// with a name).
    maude_variants: AtomicU64,
    maude_variants_gave_up: AtomicU64,
    maude_variants_refused: AtomicU64,
    maude_variants_declined: AtomicU64,
    /// On proved-only, what became of native's families of unifiers.
    #[cfg(feature = "lean-unification")]
    unify_check: UnifyCheckStats,
    /// On native and proved-only, the time spent in the proved matcher and
    /// existence export, memo lookups included, and the part of it spent on
    /// requests the memo did not answer (encoding, export, decoding).
    #[cfg(feature = "lean-unification")]
    match_nanos: AtomicU64,
    #[cfg(feature = "lean-unification")]
    match_fresh_nanos: AtomicU64,
    /// On proved-only, the solver's normal-form questions
    /// [`MaudeHandle::is_normal_form`] was asked, those it answered from its
    /// memo, those of its other answers that were "not normal", and the time
    /// its other answers took. (What `norm::go_nf` decides on the other
    /// backends is counted among the solver's answers of the provenance
    /// tally.)
    normal_asked: AtomicU64,
    normal_memo_hits: AtomicU64,
    normal_refuted: AtomicU64,
    normal_nanos: AtomicU64,
    /// The unifications of the equation store ([`StoreSplitStats`]).
    store_split: StoreSplitStats,
}

/// Adds the time from its creation to its drop to a counter of nanoseconds.
#[cfg(feature = "lean-unification")]
/// It reads the clock only where `TAM_MAUDE_CACHE_STATS` asks for the
/// counters, which nothing else reads.
struct Timed<'a>(&'a AtomicU64, Option<std::time::Instant>);

#[cfg(feature = "lean-unification")]
impl<'a> Timed<'a> {
    fn new(counter: &'a AtomicU64) -> Self {
        let start = tamarin_utils::env_gate!("TAM_MAUDE_CACHE_STATS").then(std::time::Instant::now);
        Self(counter, start)
    }
}

#[cfg(feature = "lean-unification")]
impl Drop for Timed<'_> {
    fn drop(&mut self) {
        if let Some(start) = self.1 {
            let nanos = u64::try_from(start.elapsed().as_nanos()).unwrap_or(u64::MAX);
            self.0.fetch_add(nanos, Ordering::Relaxed);
        }
    }
}

/// The unifications of the equation store (`EquationStore::add_eqs`) on
/// proved-only ([`MaudeHandle::certified_unify_split`]): those with no
/// unifier, those whose split lists the proved unifier's family as it
/// stands (`equal`) or once the unify check accepted it (`checked`), and
/// those the store took as the proved family whole (`whole`), all afresh,
/// and those answered from the memo of these answers (`memo`), with the time
/// spent on the proved family (with the unify check of native's
/// compositions where it runs with the unifier), on the split and in the
/// memo. Of `whole`,
/// `failed` are those whose split failed with an error after the proved
/// family was in hand.
#[derive(Default)]
struct StoreSplitStats {
    memo: AtomicU64,
    none: AtomicU64,
    equal: AtomicU64,
    checked: AtomicU64,
    whole: AtomicU64,
    failed: AtomicU64,
    /// Of `equal` and `checked`, the splits whose unifiers of the equations
    /// left are the family native lists for them, proposed without the
    /// handle's own answer to those equations.
    proposed: AtomicU64,
    nanos_whole: AtomicU64,
    nanos_split: AtomicU64,
    nanos_memo: AtomicU64,
}

/// On proved-only, the unification requests answered afresh (not from the
/// memo of answers) and what became of the family native lists for each
/// ([`MaudeHandle::certified_unifiers`]): it was the proved unifier's family
/// (`equal`), it could not be listed (`unavailable`) or written for the check
/// (`unencodable`: a member binds a variable outside the request, or has a
/// term outside the theory), it has more rows than the check takes
/// (`too_large`), the check ran out of its work bound (`over_budget`), or the
/// check ran (`checked`, of which `reused` took the
/// verdict from the store of verdicts) and accepted it, refused it for one of
/// four reasons, found the rows malformed or gave up. Also the time spent
/// listing native's families and in the check, and whether a refusal was
/// reported yet.
#[cfg(feature = "lean-unification")]
#[derive(Default)]
struct UnifyCheckStats {
    requests: AtomicU64,
    equal: AtomicU64,
    unavailable: AtomicU64,
    unencodable: AtomicU64,
    too_large: AtomicU64,
    over_budget: AtomicU64,
    checked: AtomicU64,
    reused: AtomicU64,
    accepted: AtomicU64,
    /// By the reason of the refusal: 1 the rows of a member name the
    /// variables otherwise, 2 a term of the wrong sort, 3 not a unifier, 4 a
    /// member of the total unifier's family not covered.
    refused: [AtomicU64; 4],
    malformed: AtomicU64,
    gave_up: AtomicU64,
    nanos_proposal: AtomicU64,
    nanos_check: AtomicU64,
    warned: std::sync::atomic::AtomicBool,
}

/// The memo caches for one theory session, shared (`Arc`) by the
/// session's sequential `file_maude` handle AND every `MaudePool` member
/// (run.rs wires one instance into both).  Under `--processors=N`,
/// parallel tasks draw different pool members; sharing lets a value
/// computed by ANY subprocess satisfy the identical query from every
/// other member of the session.
///
/// BYTE-PARITY: each cache relies on the memo invariant "identical
/// term/command bytes ⇒ identical result", which a single process already
/// depends on across an entire session.  Every sharing subprocess is
/// initialised with the IDENTICAL signature module (`MaudePool` clones
/// one `MaudeSig` per spawn; run.rs passes the same value to
/// `file_maude`), the module is immutable after `start_with_caches()`
/// and variable sorts and names are registered in a consistent order (see
/// `initialize` and `ensure_variable_names`). Maude's name interning
/// is history-dependent even for pure queries, so the identical module
/// alone would NOT suffice. With both invariants the value any member computes is
/// byte-identical to what the querying member would have computed itself
/// — sharing changes only which process performed the first computation,
/// exactly the member-interchangeability the pool already guarantees.
///
/// LOCK ORDER: each cache mutex here is held only for one `get` or one
/// `insert`, never across a Maude IPC wait, and acquires nothing itself.
/// No cycle is possible.  A hit needs no subprocess, so it does not wait
/// for one that another job is using.
///
/// CONCURRENT MISSES: two members that miss the same key simultaneously
/// both perform the IPC and both insert — last write wins with an
/// identical value (see BYTE-PARITY).  That bounded first-wave
/// duplication is harmless, so there is no single-flight machinery.
#[derive(Default)]
pub struct SharedMaudeCaches {
    /// Latch failures across workers: legacy callers sometimes recover from errors.
    /// Every consumer must check this before publishing any result. It holds the
    /// first runtime failure of native or proved-only and the first backend error that a
    /// caller without an error channel had to absorb, among those of work
    /// whose result is used: a parallel job holds its own failure until
    /// then (see [`SharedMaudeCaches::fail`]).
    native_failure: std::sync::OnceLock<NativeFailure>,
    /// The backend of the handles that share these caches (they all have
    /// the same), for the label of the solver's tally at teardown.
    backend: std::sync::OnceLock<AlgebraBackend>,
    /// Memo for the complete answers of the proved unifier, keyed by the
    /// equations as the caller sent them, with the origin each answer counts
    /// under. The export names its witnesses from the query alone and the
    /// spelling of an answer is a function of the query alone, so the stored
    /// family is the one a repeat of the call would compute. It is emptied
    /// when it outgrows [`UNIFY_MEMO_NODES`]; `unify_replies` then answers.
    #[cfg(feature = "lean-unification")]
    proved_unify: Mutex<UnifyMemo>,
    /// The replies of the total unification export by the words of the
    /// request, which do not depend on how the request names its variables.
    #[cfg(feature = "lean-unification")]
    unify_replies: crate::lean_unification::UnifyReplies,
    /// Memo for completed total-match answers, keyed by the oriented
    /// equations and the bindable variables among them. A match binds
    /// pattern variables to subterms of the subject and introduces no
    /// witness, so the answer is a pure function of this key.
    #[cfg(feature = "lean-unification")]
    total_match: Mutex<HashedMemo<MatchKey, Vec<Vec<(crate::lterm::LVar, LNTerm)>>>>,
    /// Memo for the proved existence decision, under the key of `total_match`.
    #[cfg(feature = "lean-unification")]
    has_match: Mutex<HashedMemo<MatchKey, bool>>,
    /// Memo for `reduce(...)` queries.  Maude `reduce` is a pure
    /// function of the input term modulo the (fixed-per-session) theory
    /// signature, so successful reductions can be cached across calls.
    /// `has_non_normal_terms` (contradictions.rs) calls `reduce` on
    /// every candidate subterm of every node, and `is_finished` runs
    /// every search step — so the same subterm gets reduced repeatedly
    /// during a single proof.  Caching cuts those repeat round-trips.
    reduce: Mutex<tamarin_utils::FastMap<LNTerm, (LNTerm, Origin)>>,
    /// Proved-only's normal-form verdicts by term
    /// ([`MaudeHandle::is_normal_form`]): each is the proved normalizer's
    /// reply on that term compared with it, a function of the term and the
    /// session's table.
    normal_forms: Mutex<tamarin_utils::FastMap<LNTerm, bool>>,
    /// The session's rewrite table in wire form with the certifier's verdict,
    /// built on the first normalization that needs it. `Some(None)` records
    /// that the module's rules cannot be encoded.
    #[cfg(feature = "lean-unification")]
    reduction_table: Mutex<Option<Option<Arc<crate::lean_unification::ReductionTable>>>>,
    /// The theory description of the signature that the proved exports take,
    /// with the fixed id of every operator, built on first use. Every call
    /// of the session uses it. `None` records that the description cannot
    /// express the signature.
    #[cfg(feature = "lean-unification")]
    native_theory: std::sync::OnceLock<Option<Arc<crate::lean_unification::Theory>>>,
    /// Maude's ranks of the operators and variable symbols of the session's
    /// module, for the port of Maude's unification algorithm, built on first
    /// use.
    #[cfg(feature = "lean-unification")]
    maude_ranks: std::sync::OnceLock<crate::maude_ranks::MaudeRanks>,
    /// The equations of the session's module as its text writes them, for
    /// the generator of Maude's variant listings, built on first use.
    #[cfg(feature = "lean-unification")]
    maude_equations: std::sync::OnceLock<Vec<(MTerm, MTerm)>>,
    /// What native and proved-only made of each `get variants` command they
    /// sent the contract export and (native) the generator of Maude's
    /// listings, keyed by the command's bytes: the reply read, or why the
    /// backend's own route answered instead.
    /// Both replies are functions of the command, the module and the table,
    /// and the checker's verdict of the family the generator's reply parses
    /// to, up to the names of the query's variables.
    #[cfg(feature = "lean-unification")]
    maude_variants: Mutex<tamarin_utils::FastMap<Vec<u8>, MaudeVariantsMemo>>,
    /// Memo for the families of variants the certificate checker accepted,
    /// keyed by the query and the very family that was submitted, with the
    /// origin the answer counts under. Any other verdict fails the session.
    #[cfg(feature = "lean-unification")]
    variant_checks:
        Mutex<tamarin_utils::FastMap<(LNTerm, crate::lean_unification::Substitutions), Origin>>,
    /// Which component produced each answer of this session.
    provenance: Provenance,
    /// Memo for `unifiable(...)` queries — see `MaudeHandle::unifiable`.
    /// Caches the *boolean* outcome (true = at least one unifier exists).
    /// Proved-only stores here what the proved existence export decided; it
    /// reads a family in `proved_unify` first, and never reads an entry of
    /// this memo as a family.
    unifiable: Mutex<HashedMemo<EqsKey, (bool, Origin)>>,
    /// Memo for the RAW REPLY BYTES of the witness-producing Maude commands
    /// (`unify in MSG`, `get variants in MSG`, and the
    /// two `match in MSG` matchers), keyed by the *exact command
    /// byte-string*. The theory module is fixed for the life of the session (`sig` is
    /// immutable after `start_with_caches()`, every sharer loads the
    /// identical module, and `with_swapped_maude` hands out a different
    /// pool handle rather than mutating any module). `initialize` establishes
    /// variable-sort order; `ensure_variable_names` establishes input-name order.
    /// These must also be independent of the worker's previous queries for
    /// identical command bytes to imply identical replies.
    ///
    /// This caches ONLY the raw bytes: the per-call back-conversion (per-arm
    /// `ConvCtx` clone, `input_max` seeded from the caller's own bindings) still
    /// runs on every hit, so witness numbering, fresh-counter neutrality, and
    /// arm ordering are bit-for-bit what a real round-trip produces — only the
    /// subprocess round-trip is elided.  The reply embeds fresh-variable names
    /// that the caller renames, but the renaming is a pure function of
    /// `(reply bytes, this call's ctx)` and touches NO global fresh state, so a
    /// hit and a miss consume the reply identically.
    ///
    /// SCOPE / MEMORY: bounded to this `SharedMaudeCaches` — i.e. to one
    /// theory session.  It is freed when the session's last
    /// `Arc<SharedMaudeCaches>` drops at session end; it is NOT a
    /// process-global cache and does not accumulate across sessions.  The
    /// distinct-command population per session is small (a theory issues only a
    /// handful of distinct `get variants` / `unify` queries, and fixpoint
    /// passes re-issue the same `match` commands; the win is from heavy
    /// DUPLICATION of those few), so peak residency stays bounded even
    /// though — like `reduce` — no per-entry eviction is performed.
    reply: Mutex<tamarin_utils::FastMap<Vec<u8>, Vec<u8>>>,
    /// Memo for `EquationStore::remove_permutations` (tamarin-theory). What
    /// it keeps is a function of [`PermutationKey`] and of this session's
    /// theory, because it decides each pair from the substitutions and
    /// the existence of AC matchers alone. Emptied when it outgrows
    /// [`PERMUTATION_MEMO_NODES`].
    permutations: Mutex<PermutationMemo>,
    /// Memo for [`MaudeHandle::certified_unify_split`], by the equations as
    /// the equation store sent them. Its answer is a function of the request
    /// alone, as the answers of [`MaudeHandle::unify`] it is built from are.
    #[cfg(feature = "lean-unification")]
    store_splits: Mutex<SplitMemo>,
    stats: MaudeCacheStats,
}

impl SharedMaudeCaches {
    /// Record `failure` against the work that ran into it, and return the
    /// failure that work now holds, which is its first.
    ///
    /// Inside a parallel job whose result the caller may still discard
    /// (`CancellationScope::job`) the failure belongs to that job: every
    /// later backend call of the job fails with it, the job can publish
    /// nothing ([`MaudeHandle::check_backend_status`]), and the failure
    /// reaches the session only when a result of the job is used
    /// (`CancellationToken::inherit`). So a branch that a sequential search
    /// never visits cannot fail the run. Anywhere else the failure is
    /// latched for the session at once.
    ///
    /// A job whose request is already cancelled records nothing and gets a
    /// cancellation: its result is discarded at the job boundary.
    fn fail(self: &Arc<Self>, failure: impl FnOnce() -> NativeFailure) -> MaudeError {
        if cancellation::check().is_err() {
            return MaudeError::Cancelled;
        }
        if let Some(latched) = self.native_failure.get() {
            return latched.error();
        }
        let mut failure = Some(failure);
        let held = cancellation::fail_job(|| {
            let failure = failure.take().expect("one failure to record")();
            Arc::new(JobFailure {
                session: Arc::downgrade(self),
                failure,
            })
        });
        match (held, failure) {
            (Some(held), _) => job_failure_error(&held),
            (None, Some(failure)) => self.native_failure.get_or_init(failure).error(),
            (None, None) => unreachable!("a failure is only taken for a job that holds it"),
        }
    }
}

/// What native or proved-only made of a `get variants` command
/// ([`MaudeHandle::variants_as_maude`]): the verdict, and why the contract
/// export gave up on it, if it did.
#[cfg(feature = "lean-unification")]
#[derive(Clone)]
struct MaudeVariantsMemo {
    proved_gave_up: Option<crate::lean_unification::GaveUp>,
    verdict: MaudeVariants,
}

/// What native or proved-only made of a `get variants` command it sent the
/// contract export and, on native where that gave up, the generator of
/// Maude's listings.
#[cfg(feature = "lean-unification")]
#[derive(Clone)]
enum MaudeVariants {
    /// The contract export's reply, used without the checker, with the
    /// origin it counts under.
    Proved(Arc<Vec<MSubst>>, Origin),
    /// The generator's reply, which the checker accepted or has yet to see.
    Proposed(Arc<Vec<MSubst>>),
    /// The generator gave up.
    GaveUp,
    /// The contract export's search ran out of fuel or work. The generator
    /// was not asked: it would run the same search with the same bounds.
    Exhausted,
    /// On proved-only, the contract export gave up for another reason. The
    /// generator, a proposer, is not asked there.
    Unproposed,
    /// The checker did not accept the family: the generator's, or, on
    /// proved-only, the contract export's on a table the certifier did not
    /// accept.
    Refused,
    /// A term was outside the theory, or, on proved-only, the contract
    /// export did not take the request (the table has a name).
    Declined,
}

#[cfg(feature = "lean-unification")]
impl MaudeVariants {
    /// Count a request that the backend's own route answers.
    fn count(&self, stats: &MaudeCacheStats) {
        let counter = match self {
            // Counted among the export's give-ups.
            Self::Proved(..) | Self::Proposed(_) | Self::Exhausted | Self::Unproposed => return,
            Self::GaveUp => &stats.maude_variants_gave_up,
            Self::Refused => &stats.maude_variants_refused,
            Self::Declined => &stats.maude_variants_declined,
        };
        counter.fetch_add(1, Ordering::Relaxed);
    }
}

/// A backend failure held by the parallel job that ran into it.
struct JobFailure {
    session: std::sync::Weak<SharedMaudeCaches>,
    failure: NativeFailure,
}

impl cancellation::JobFailure for JobFailure {
    /// A result of the failed job reached a caller outside every job: the
    /// failure is the session's.
    fn escalate(&self) {
        if let Some(session) = self.session.upgrade() {
            session.native_failure.get_or_init(|| self.failure.clone());
        }
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }
}

fn job_failure_error(failure: &cancellation::Failure) -> MaudeError {
    match failure.as_any().downcast_ref::<JobFailure>() {
        Some(held) => held.failure.error(),
        None => MaudeError::Other("a parallel job failed".into()),
    }
}

/// Fails when the parallel job running on this thread, or a job around it,
/// has run into a backend failure. Such a job may have continued with a
/// placeholder, so its result is the failure and nothing else. A job ends
/// with this check where it cannot reach [`MaudeHandle::check_backend_status`].
pub fn job_status() -> Result<(), MaudeError> {
    match cancellation::job_failure() {
        Some(failure) => Err(job_failure_error(&failure)),
        None => Ok(()),
    }
}

impl Drop for SharedMaudeCaches {
    /// When `TAM_MAUDE_CACHE_STATS` is set, emit one summary line for the
    /// session to STDERR, and which component answered each command.
    /// Nothing reaches stdout.
    fn drop(&mut self) {
        if tamarin_utils::env_gate!("TAM_MAUDE_CACHE_STATS") {
            let count = |n: &AtomicU64| n.load(Ordering::Relaxed);
            let s = &self.stats;
            eprintln!(
                "[MAUDE_CACHE_STATS] reduce={}/{} unifiable={}/{} reply={}/{} spelled={} unspelled={} self_named={} self_declined={} maude_port={} maude_port_gave_up={} maude_port_declined={} maude_variants_proved={} maude_variants_proved_gave_up={} maude_variants_proved_gave_up_exhausted={} maude_variants_proved_gave_up_incoherent={} maude_variants_proved_gave_up_rules={} maude_variants_proved_gave_up_check={} maude_variants_proved_gave_up_other={} maude_variants={} maude_variants_gave_up={} maude_variants_refused={} maude_variants_declined={} lean_exists={} lean_unify={}",
                count(&s.reduce_hits),
                count(&s.reduce_misses),
                count(&s.unifiable_hits),
                count(&s.unifiable_misses),
                count(&s.reply_hits),
                count(&s.reply_misses),
                count(&s.lean_unify_spelled),
                count(&s.lean_unify_unspelled),
                count(&s.lean_unify_self_named),
                count(&s.lean_unify_self_declined),
                count(&s.maude_port),
                count(&s.maude_port_gave_up),
                count(&s.maude_port_declined),
                count(&s.maude_variants_proved),
                count(&s.maude_variants_proved_gave_up),
                count(&s.maude_variants_proved_gave_up_exhausted),
                count(&s.maude_variants_proved_gave_up_incoherent),
                count(&s.maude_variants_proved_gave_up_rules),
                count(&s.maude_variants_proved_gave_up_check),
                count(&s.maude_variants_proved_gave_up_other),
                count(&s.maude_variants),
                count(&s.maude_variants_gave_up),
                count(&s.maude_variants_refused),
                count(&s.maude_variants_declined),
                count(&s.lean_unify_exists),
                count(&s.lean_unify),
            );
            #[cfg(feature = "lean-unification")]
            {
                let u = &s.unify_check;
                if count(&u.requests) != 0 {
                    let ms = |n: &AtomicU64| count(n) as f64 / 1e6;
                    eprintln!(
                        "[UNIFY_CHECK] requests={} equal={} unavailable={} unencodable={} too_large={} over_budget={} checked={} reused={} accepted={} refused_shape={} refused_sort={} refused_unsound={} refused_uncovered={} malformed={} gave_up={} ms_proposal={:.1} ms_check={:.1}",
                        count(&u.requests),
                        count(&u.equal),
                        count(&u.unavailable),
                        count(&u.unencodable),
                        count(&u.too_large),
                        count(&u.over_budget),
                        count(&u.checked),
                        count(&u.reused),
                        count(&u.accepted),
                        count(&u.refused[0]),
                        count(&u.refused[1]),
                        count(&u.refused[2]),
                        count(&u.refused[3]),
                        count(&u.malformed),
                        count(&u.gave_up),
                        ms(&u.nanos_proposal),
                        ms(&u.nanos_check),
                    );
                }
                if count(&s.match_nanos) != 0 {
                    eprintln!(
                        "[MATCH_COST] ms={:.1} ms_fresh={:.1}",
                        count(&s.match_nanos) as f64 / 1e6,
                        count(&s.match_fresh_nanos) as f64 / 1e6,
                    );
                }
            }
            let t = &s.store_split;
            if [&t.memo, &t.none, &t.equal, &t.checked, &t.whole]
                .iter()
                .any(|n| count(n) != 0)
            {
                let ms = |n: &AtomicU64| count(n) as f64 / 1e6;
                eprintln!(
                    "[STORE_UNIFY] memo={} none={} equal={} proposed={} checked={} whole={} failed={} ms_whole={:.1} ms_split={:.1} ms_memo={:.1}",
                    count(&t.memo),
                    count(&t.none),
                    count(&t.equal),
                    count(&t.proposed),
                    count(&t.checked),
                    count(&t.whole),
                    count(&t.failed),
                    ms(&t.nanos_whole),
                    ms(&t.nanos_split),
                    ms(&t.nanos_memo),
                );
            }
            let backend = self.backend.get().copied().unwrap_or_default();
            for line in self.provenance.report(backend) {
                eprintln!("{line}");
            }
            #[cfg(feature = "lean-unification")]
            if let Some(table) = self.reduction_table.lock().unwrap().as_ref() {
                let verdict = match table {
                    Some(table) if table.certified() => "certified",
                    Some(_) => "uncertified",
                    None => "unencodable",
                };
                eprintln!("[ALGEBRA_PROVENANCE] rewrite table: {verdict}");
            }
            let asked = count(&s.normal_asked);
            if asked != 0 {
                let hits = count(&s.normal_memo_hits);
                eprintln!(
                    "[NORMAL_FORMS] proved_asked={asked} memo_hits={hits} decided={} refuted={} ms_decided={:.1}",
                    asked - hits,
                    count(&s.normal_refuted),
                    count(&s.normal_nanos) as f64 / 1e6,
                );
            }
            #[cfg(feature = "lean-unification")]
            if let Some(Some(table)) = &*self.reduction_table.lock().unwrap()
                && let Some(line) = table.timing_report()
            {
                eprintln!("{line}");
            }
            #[cfg(feature = "lean-unification")]
            {
                let memo = self.proved_unify.lock().unwrap();
                let (replies, words) = self.unify_replies.size();
                let exists = self.unify_replies.existence_replies();
                if replies != 0 || exists != 0 {
                    eprintln!(
                        "[UNIFY_MEMO] answers={} nodes={} replies={replies} words={words} exists={exists}",
                        memo.answers.len(),
                        memo.nodes,
                    );
                }
                let hits = count(&self.unify_replies.match_hits);
                let misses = count(&self.unify_replies.match_misses);
                if hits != 0 || misses != 0 {
                    eprintln!("[MATCH_WORDS] hits={hits} misses={misses}");
                }
                let hits = count(&self.unify_replies.port_hits);
                let misses = count(&self.unify_replies.port_misses);
                if hits != 0 || misses != 0 {
                    eprintln!("[PORT_WORDS] hits={hits} misses={misses}");
                }
            }
        }
    }
}

/// The key of a memo of unification requests: the equations as sent, with
/// their hash, computed once per request. A request looks up two memos under
/// one key, and a memo that grows rehashes its keys by the stored hash
/// instead of walking their terms again.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct EqsKey {
    hash: u64,
    eqs: Vec<(LNTerm, LNTerm)>,
}

impl EqsKey {
    #[cfg(feature = "lean-unification")]
    fn new(eqs: &[Equal<LNTerm>]) -> Self {
        Self::with_hash(Self::hash_of(eqs, false), eqs, false)
    }

    /// The hash of the key of `eqs`, or of `eqs` with the sides of every
    /// equation swapped where `swapped`, computed without building the key.
    fn hash_of(eqs: &[Equal<LNTerm>], swapped: bool) -> u64 {
        let mut hash = TermHash::default();
        hash.add(eqs.len() as u64);
        for e in eqs {
            let (l, r) = sides(e, swapped);
            hash.term(l);
            hash.term(r);
        }
        hash.0
    }

    /// The key of `eqs` (sides swapped where `swapped`), whose hash is `hash`
    /// ([`Self::hash_of`]).
    fn with_hash(hash: u64, eqs: &[Equal<LNTerm>], swapped: bool) -> Self {
        Self {
            hash,
            eqs: eqs
                .iter()
                .map(|e| {
                    let (l, r) = sides(e, swapped);
                    (l.clone(), r.clone())
                })
                .collect(),
        }
    }

    /// Whether this is the key of `eqs` (sides swapped where `swapped`).
    fn is(&self, eqs: &[Equal<LNTerm>], swapped: bool) -> bool {
        self.eqs.len() == eqs.len()
            && self.eqs.iter().zip(eqs).all(|((kl, kr), e)| {
                let (l, r) = sides(e, swapped);
                kl == l && kr == r
            })
    }
}

/// `eqs`, with the sides of every equation swapped where `swapped`.
#[cfg(feature = "lean-unification")]
fn oriented(eqs: &[Equal<LNTerm>], swapped: bool) -> std::borrow::Cow<'_, [Equal<LNTerm>]> {
    if swapped {
        let swapped = eqs
            .iter()
            .map(|eq| Equal::new(eq.rhs.clone(), eq.lhs.clone()));
        std::borrow::Cow::Owned(swapped.collect())
    } else {
        std::borrow::Cow::Borrowed(eqs)
    }
}

/// The sides of `e`, swapped where `swapped`.
fn sides(e: &Equal<LNTerm>, swapped: bool) -> (&LNTerm, &LNTerm) {
    if swapped {
        (&e.rhs, &e.lhs)
    } else {
        (&e.lhs, &e.rhs)
    }
}

/// A memo filed by the content hash of its keys ([`TermHash`]). A lookup
/// compares the request with the keys of one bucket in place, so a hit builds
/// no key: only an insertion does.
pub(crate) struct HashedMemo<K, V> {
    buckets: tamarin_utils::FastMap<u64, Vec<(K, V)>>,
    len: usize,
}

impl<K, V> Default for HashedMemo<K, V> {
    fn default() -> Self {
        Self {
            buckets: Default::default(),
            len: 0,
        }
    }
}

impl<K: PartialEq, V> HashedMemo<K, V> {
    /// The value kept for the key with hash `hash` that `is` accepts.
    fn get(&self, hash: u64, is: impl Fn(&K) -> bool) -> Option<&V> {
        let bucket = self.buckets.get(&hash)?;
        bucket.iter().find(|(k, _)| is(k)).map(|(_, v)| v)
    }

    /// Keep `value` for `key`, whose hash is `hash`.
    fn insert(&mut self, hash: u64, key: K, value: V) {
        let bucket = self.buckets.entry(hash).or_default();
        match bucket.iter_mut().find(|(k, _)| *k == key) {
            Some(slot) => slot.1 = value,
            None => {
                bucket.push((key, value));
                self.len += 1;
            }
        }
    }

    #[cfg(any(test, feature = "lean-unification"))]
    fn len(&self) -> usize {
        self.len
    }

    #[cfg(all(test, feature = "lean-unification"))]
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[cfg(feature = "lean-unification")]
    fn clear(&mut self) {
        self.buckets.clear();
        self.len = 0;
    }
}

/// A hash of terms for memo keys, read from their content alone, so equal
/// terms hash alike; a key is still compared in full. A name contributes its
/// length and at most its first and last eight bytes, and an operator its
/// name and arity or its kind, which is what tells the terms of a session
/// apart.
#[derive(Default)]
struct TermHash(u64);

impl TermHash {
    #[inline]
    fn add(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline]
    fn bytes(&mut self, bytes: &[u8]) {
        fn word(part: &[u8]) -> u64 {
            part.iter()
                .enumerate()
                .fold(0, |w, (i, b)| w | (u64::from(*b) << (8 * i)))
        }
        let n = bytes.len();
        self.add(n as u64);
        self.add(word(&bytes[..n.min(8)]));
        if n > 8 {
            self.add(word(&bytes[n - 8..]));
        }
    }

    fn term(&mut self, t: &LNTerm) {
        use crate::function_symbols::{AcSym, FunSym};
        use crate::term::Term;
        use crate::vterm::Lit;
        match t {
            Term::Lit(Lit::Var(v)) => {
                self.add(v.idx);
                self.add(v.sort as u64);
                self.bytes(v.name.as_bytes());
            }
            Term::Lit(Lit::Con(n)) => {
                self.add(0x100 | n.tag as u64);
                self.bytes(n.id.0.as_bytes());
            }
            Term::App(f, args) => {
                match f {
                    FunSym::NoEq(s) => {
                        self.add(0x200 | s.arity as u64);
                        self.bytes(s.name);
                    }
                    FunSym::Ac(AcSym::AcFct(s)) => {
                        self.add(0x300);
                        self.bytes(s.name);
                    }
                    FunSym::Ac(AcSym::Union) => self.add(0x301),
                    FunSym::Ac(AcSym::Mult) => self.add(0x302),
                    FunSym::Ac(AcSym::Xor) => self.add(0x303),
                    FunSym::Ac(AcSym::NatPlus) => self.add(0x304),
                    FunSym::C(_) => self.add(0x400),
                    FunSym::List => self.add(0x500),
                }
                self.add(args.len() as u64);
                for a in args.iter() {
                    self.term(a);
                }
            }
        }
    }
}

impl std::hash::Hash for EqsKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash);
    }
}

/// The key of the match memos: the oriented equations and the names and
/// indices of the variables that may be bound, `None` for all of them.
#[cfg(feature = "lean-unification")]
#[derive(Clone, PartialEq, Eq, Hash)]
struct MatchKey {
    eqs: EqsKey,
    bindable: Option<Box<[(&'static str, u64)]>>,
}

/// Which variables of a match request may be bound.
#[cfg(feature = "lean-unification")]
#[derive(Clone, Copy)]
enum Bindable<'a> {
    /// Every variable.
    All,
    /// The variables with these names and indices.
    Pattern(&'a std::collections::BTreeSet<(&'static str, u64)>),
}

#[cfg(feature = "lean-unification")]
impl Bindable<'_> {
    fn contains(&self, v: &crate::lterm::LVar) -> bool {
        match self {
            Self::All => true,
            Self::Pattern(vars) => vars.contains(&(v.name, v.idx)),
        }
    }

    /// The hash of the memo key of a request whose equations hash to
    /// `eqs` ([`EqsKey::hash_of`]) under this scope.
    fn hash_with(&self, eqs: u64) -> u64 {
        let mut hash = TermHash(eqs);
        match self {
            Self::All => hash.add(u64::MAX),
            Self::Pattern(vars) => {
                hash.add(vars.len() as u64);
                for (name, idx) in vars.iter() {
                    hash.bytes(name.as_bytes());
                    hash.add(*idx);
                }
            }
        }
        hash.0
    }

    /// The memo key of `eqs` (sides swapped where `swapped`) under this
    /// scope: the scope as it is given, of which the matcher reads the
    /// variables of the request. `eqs_hash` is [`EqsKey::hash_of`] of the
    /// same.
    fn key(&self, eqs: &[Equal<LNTerm>], swapped: bool, eqs_hash: u64) -> MatchKey {
        let bindable = match self {
            Self::All => None,
            Self::Pattern(vars) => Some(vars.iter().copied().collect()),
        };
        MatchKey {
            eqs: EqsKey::with_hash(eqs_hash, eqs, swapped),
            bindable,
        }
    }

    /// Whether `key` is the memo key of `eqs` (sides swapped where
    /// `swapped`) under this scope.
    fn is_key(&self, key: &MatchKey, eqs: &[Equal<LNTerm>], swapped: bool) -> bool {
        let same_scope = match (self, &key.bindable) {
            (Self::All, None) => true,
            (Self::Pattern(vars), Some(kept)) => {
                vars.len() == kept.len() && vars.iter().zip(kept.iter()).all(|(a, b)| a == b)
            }
            _ => false,
        };
        same_scope && key.eqs.is(eqs, swapped)
    }
}

/// The spelled answers of the proved unifier by the equations as sent.
#[cfg(feature = "lean-unification")]
#[derive(Default)]
struct UnifyMemo {
    answers: HashedMemo<EqsKey, (crate::lean_unification::Substitutions, Origin)>,
    /// The term nodes the keys and answers hold.
    nodes: usize,
}

/// The term nodes [`UnifyMemo`] may hold. A request renamed apart from an
/// earlier one misses this memo and keeps its own copy of the answer, so a
/// long search would otherwise hold one copy for each renaming.
#[cfg(feature = "lean-unification")]
const UNIFY_MEMO_NODES: usize = 1 << 22;

#[cfg(feature = "lean-unification")]
impl UnifyMemo {
    fn insert(
        &mut self,
        key: EqsKey,
        answers: &crate::lean_unification::Substitutions,
        origin: Origin,
    ) {
        use crate::term::TermSize;
        let nodes = key
            .eqs
            .iter()
            .map(|(l, r)| l.size() + r.size())
            .sum::<usize>()
            + answers
                .iter()
                .flatten()
                .map(|(_, image)| image.size())
                .sum::<usize>();
        if self.nodes.saturating_add(nodes) > UNIFY_MEMO_NODES {
            self.answers.clear();
            self.nodes = 0;
        }
        self.nodes += nodes;
        self.answers
            .insert(key.hash, key, (answers.clone(), origin));
    }
}

/// The answers of [`MaudeHandle::certified_unify_split`] by the equations as
/// sent: `None` where the request has no unifier.
#[cfg(feature = "lean-unification")]
#[derive(Default)]
struct SplitMemo {
    splits: tamarin_utils::FastMap<EqsKey, Option<Arc<UnifySplit>>>,
    /// The term nodes the keys and answers hold.
    nodes: usize,
}

#[cfg(feature = "lean-unification")]
impl SplitMemo {
    /// Keep `split` for `key`, emptying the memo first where it would
    /// outgrow [`UNIFY_MEMO_NODES`].
    fn insert(&mut self, key: EqsKey, split: Option<Arc<UnifySplit>>) {
        use crate::term::TermSize;
        let pairs = |eqs: &mut dyn Iterator<Item = (&LNTerm, &LNTerm)>| {
            eqs.map(|(l, r)| l.size() + r.size()).sum::<usize>()
        };
        let mut nodes = pairs(&mut key.eqs.iter().map(|(l, r)| (l, r)));
        if let Some(split) = &split {
            nodes += split.free.range().map(|t| t.size()).sum::<usize>();
            nodes += pairs(&mut split.residual.iter().map(|e| (&e.lhs, &e.rhs)));
            nodes += split
                .unifiers
                .iter()
                .flatten()
                .map(|(_, image)| image.size())
                .sum::<usize>();
        }
        if self.nodes.saturating_add(nodes) > UNIFY_MEMO_NODES {
            self.splits.clear();
            self.nodes = 0;
        }
        self.nodes += nodes;
        self.splits.insert(key, split);
    }
}

/// The key of the session's memo for `EquationStore::remove_permutations`
/// (tamarin-theory): the two interchangeable premise variables and the
/// sorted, deduplicated substitutions of the disjunction.
pub type PermutationKey = (
    crate::lterm::LVar,
    crate::lterm::LVar,
    Vec<crate::subst_vfresh::LNSubstVFresh>,
);

/// The substitutions `remove_permutations` kept, by [`PermutationKey`].
#[derive(Default)]
struct PermutationMemo {
    kept: tamarin_utils::FastMap<PermutationKey, Vec<crate::subst_vfresh::LNSubstVFresh>>,
    /// The term nodes of the images the keys and answers hold.
    nodes: usize,
}

/// The term nodes [`PermutationMemo`] may hold before it is emptied.
const PERMUTATION_MEMO_NODES: usize = 1 << 22;

impl PermutationMemo {
    fn insert(&mut self, key: PermutationKey, kept: Vec<crate::subst_vfresh::LNSubstVFresh>) {
        use crate::term::TermSize;
        let nodes = key
            .2
            .iter()
            .chain(&kept)
            .flat_map(|subst| subst.range())
            .map(|image| image.size())
            .sum::<usize>();
        if self.nodes.saturating_add(nodes) > PERMUTATION_MEMO_NODES {
            self.kept.clear();
            self.nodes = 0;
        }
        self.nodes += nodes;
        self.kept.insert(key, kept);
    }
}

/// The operation a raw proved-only session reports when the certifier did not
/// accept its rewrite table.
pub const UNCERTIFIED_TABLE: &str =
    "normalization over a rewrite table the certifier did not accept";

/// `TAM_RS_NATIVE_REFERENCE` selects the operations that native and
/// proved-only answer from the whole-command exports alone, where they
/// otherwise do more: `1` for all three, `0` for none, or a comma separated
/// list of `reduce`, `variants` and `unify`.
///
/// `reduce` skips the normal-form shortcuts and the memo, and accepts the
/// convergence premise for an uncertified table. `variants` skips the export
/// of Maude's listings and takes the general export
/// (`tamarin_general_variants`) as the only proposer in place of the Rust
/// solvers; its family goes through the certificate checker like one a Rust
/// solver proposes. `unify`, on proved-only, answers a unification with the
/// total unifier's family alone, without proposing native's family to the
/// check of [`MaudeHandle::certified_unifiers`]. The rest of the struct holds
/// the bounds that the other `TAM_RS_*` variables below set.
#[cfg(feature = "lean-unification")]
#[derive(Debug, Clone, Copy)]
struct Reference {
    reduce: bool,
    variants: bool,
    unify: bool,
    /// The work bound of the variant certificate checker. See
    /// [`VARIANT_CHECK_WORK`].
    variant_check_work: u64,
    /// The search steps one call of the variant certificate checker may
    /// take. See [`VARIANT_CHECK_SEARCH`].
    variant_check_search: u64,
    /// The work bound of one interruptible search. See [`SEARCH_WORK`].
    search_work: u64,
    /// The work bound of one call of the generator of Maude's variant
    /// listings, past which native answers by its own route. See
    /// [`MAUDE_VARIANTS_WORK`].
    maude_variants_work: u64,
    /// The fuel of one call of the generator of Maude's variant listings.
    /// See [`MAUDE_VARIANTS_FUEL`].
    maude_variants_fuel: u64,
    /// The narrowing sites native's own variant search may visit on a table
    /// the certifier did not accept. See [`NATIVE_VARIANTS_WORK`].
    native_variants_work: u64,
    /// Replaces the family a solver proposed before it is checked.
    #[cfg(test)]
    tamper_variants: Option<fn(&mut crate::lean_unification::Substitutions)>,
    /// Replaces the family the generator of Maude's listings proposed
    /// before it is checked.
    #[cfg(test)]
    tamper_maude_variants: Option<fn(&mut crate::lean_unification::Substitutions)>,
    /// Whether the contract export of Maude's listings is asked first.
    #[cfg(test)]
    proved_maude_variants: bool,
    /// Replaces the family of unifiers native lists before proved-only
    /// proposes it to the check.
    #[cfg(test)]
    tamper_unifiers: Option<fn(&mut crate::lean_unification::Substitutions)>,
    /// An error of the equation store's split on proved-only.
    #[cfg(test)]
    split_fault: Option<SplitFault>,
}

/// Where [`Reference::split_fault`] makes the equation store's split on
/// proved-only fail, and with which error of the Lean exports.
#[cfg(all(test, feature = "lean-unification"))]
#[derive(Debug, Clone, Copy)]
pub(crate) enum SplitFault {
    /// The handle's unification of the equations the free unifier leaves.
    Residual(crate::lean_unification::Error),
    /// The unify check of the split's compositions.
    Check(crate::lean_unification::Error),
}

#[cfg(feature = "lean-unification")]
impl Default for Reference {
    fn default() -> Self {
        Self {
            reduce: false,
            variants: false,
            unify: false,
            variant_check_work: VARIANT_CHECK_WORK_DEFAULT,
            variant_check_search: VARIANT_CHECK_SEARCH_DEFAULT,
            search_work: SEARCH_WORK_DEFAULT,
            maude_variants_work: MAUDE_VARIANTS_WORK_DEFAULT,
            maude_variants_fuel: MAUDE_VARIANTS_FUEL_DEFAULT,
            native_variants_work: NATIVE_VARIANTS_WORK_DEFAULT,
            #[cfg(test)]
            tamper_variants: None,
            #[cfg(test)]
            tamper_maude_variants: None,
            #[cfg(test)]
            proved_maude_variants: true,
            #[cfg(test)]
            tamper_unifiers: None,
            #[cfg(test)]
            split_fault: None,
        }
    }
}

/// Rewrite depth granted to the variant certificate checker.
#[cfg(feature = "lean-unification")]
const VARIANT_CHECK_DEPTH: u64 = 1 << 16;

/// `TAM_RS_VARIANT_CHECK_WORK=<n>` sets the work bound of the variant
/// certificate checker, for experiments; `0` removes the bound.
///
/// Native and proved-only use a family of variants that a Rust solver or an
/// unproved Lean proposer listed only after the Lean certificate checker has
/// accepted it. The work bound limits the number of positions that are not
/// variables at which the checker looks for narrowing steps, added up over
/// the members of the family in their listed order: the members within the
/// bound are checked, and the check then stops with an out-of-budget reply
/// unless the whole family fits. That reply is never an answer. The checker
/// is complete for a canonical table only without a bound, so a larger bound
/// can turn a refusal into an acceptance and nothing else. Its search steps
/// have a bound of their own ([`VARIANT_CHECK_SEARCH`]).
pub const VARIANT_CHECK_WORK: &str = "TAM_RS_VARIANT_CHECK_WORK";

/// The work bound without [`VARIANT_CHECK_WORK`]. See TESTING.md,
/// "Variant check budget", for the measurements behind the value.
#[cfg(feature = "lean-unification")]
const VARIANT_CHECK_WORK_DEFAULT: u64 = 1 << 16;

/// `TAM_RS_VARIANT_CHECK_SEARCH=<n>` sets the number of search steps one call
/// of the variant certificate checker may take; `0` removes the bound.
///
/// The checker asks before every member, before every narrowing successor
/// and inside every unification, matching and reduction it runs whether to go
/// on. One call is stopped when it has asked more than this number of times,
/// or as soon as its request is cancelled, and then decides nothing: the
/// session fails with "out of budget", never with an answer. The count is a
/// function of the request alone, so the bound is deterministic. This is the
/// bound that stops a family whose cost is inside the unifier, which the
/// position count of [`VARIANT_CHECK_WORK`] does not see.
pub const VARIANT_CHECK_SEARCH: &str = "TAM_RS_VARIANT_CHECK_SEARCH";

/// The bound without [`VARIANT_CHECK_SEARCH`]. See TESTING.md, "Variant
/// check budget", for the measurements behind the value.
#[cfg(feature = "lean-unification")]
const VARIANT_CHECK_SEARCH_DEFAULT: u64 = 1 << 26;

/// `TAM_RS_ALGEBRA_SEARCH_WORK=<n>` sets the work bound of one call of an
/// interruptible Lean export; `0` removes the bound.
///
/// The total unifier, its existence decision and the single-path reducers
/// can take time, and the unifier memory, exponential in the width of an AC
/// product. Each of them asks before every step of its search whether to go
/// on, and one call is stopped when it has asked more than this number of
/// times, or as soon as its request is cancelled. The count is a function
/// of the request alone, so the bound is deterministic. A call stopped by
/// the bound fails the session with "out of budget"; it is never an answer,
/// and a larger bound can only turn that failure into an answer.
pub const SEARCH_WORK: &str = "TAM_RS_ALGEBRA_SEARCH_WORK";

/// The work bound without [`SEARCH_WORK`]. See TESTING.md, "Search budget",
/// for the measurements behind the value.
#[cfg(feature = "lean-unification")]
const SEARCH_WORK_DEFAULT: u64 = 1 << 24;

/// `TAM_RS_MAUDE_VARIANTS_WORK=<n>` sets the work bound of one call of the
/// contract export of Maude's variant listings and of one call of the
/// generator behind it on native; `0` removes the bound.
///
/// Both ask before every narrowing step, every unification, every unifier
/// and inside their matcher and their reductions whether to go on. A call
/// that asks more than this number of times gives up, as one that runs out
/// of fuel ([`MAUDE_VARIANTS_FUEL`]) does: the generator is then not asked,
/// since it would run the same search, and the backend answers the request
/// by its own route.
/// The count is a function of the request alone, so the bound is
/// deterministic. The questions do not bound the time of a call: on a
/// theory without the finite variant property each one takes longer than
/// the one before, and the fuel stops such a call first.
pub const MAUDE_VARIANTS_WORK: &str = "TAM_RS_MAUDE_VARIANTS_WORK";

/// The bound without [`MAUDE_VARIANTS_WORK`].
#[cfg(feature = "lean-unification")]
const MAUDE_VARIANTS_WORK_DEFAULT: u64 = 1 << 24;

/// `TAM_RS_MAUDE_VARIANTS_FUEL=<n>` sets the fuel of one call of the
/// contract export of Maude's variant listings and of one call of the
/// generator behind it on native: a bound on its number of narrowing layers
/// and on the depth of every recursion in it (its reductions, unifications
/// and matches). `0` lifts it to the fuel of the
/// port of Maude's unification ([`MAUDE_PORT_FUEL`], 2^20), so that only
/// [`MAUDE_VARIANTS_WORK`] stops the call.
///
/// A call that runs out of fuel gives up and says so. The generator, which
/// would run the same search with the same fuel, is then not asked, and the
/// backend answers the request by its own route; after a give-up of the
/// export for another reason native asks the generator, and where that runs
/// out of fuel too its own route answers. Without the finite variant
/// property the layers do not end, and each costs more than the one before,
/// so it is the fuel that bounds the time such a call takes. The bound is a
/// function of the request alone, so it is deterministic.
pub const MAUDE_VARIANTS_FUEL: &str = "TAM_RS_MAUDE_VARIANTS_FUEL";

/// The fuel without [`MAUDE_VARIANTS_FUEL`]. On `f(s(x)) = s(f(x))`, which
/// lacks the finite variant property, the export and then the generator each
/// give up after 17 s (534,000 questions); fuel 512 takes 2 s and 2048 takes 122 s. The
/// heaviest requests of the corpus (idbased/BP_IBS_2, sp14/group_joux) need
/// more than 32 and at most 48, sp14/TAK1 at most 32 and sp14/Joux at most
/// 16.
#[cfg(feature = "lean-unification")]
const MAUDE_VARIANTS_FUEL_DEFAULT: u64 = 1 << 10;

/// `TAM_RS_NATIVE_VARIANTS_WORK=<n>` sets the work bound of native's own
/// variant search on a table the certifier did not accept, in narrowing
/// sites, on native and proved-only; `0` removes the bound.
///
/// Where no specialised solver lists the variants of a request and the
/// certifier did not accept the session's rewrite table, folding variant
/// narrowing searches for a complete family under the theory author's
/// premise that the equations are convergent and have the finite variant
/// property. Without that property the search does not end. It is run with
/// a bound on the narrowing sites it visits that starts at 8192 and grows
/// fourfold up to this bound; a search that has not finished within it stops
/// the session with an error that names the term and points at the
/// equations. No partial family is used, and the Maude backend is never
/// asked. Each call also stops on cancellation and at
/// [`VARIANT_CHECK_SEARCH`] search steps. The count is a function of the
/// request alone, so the bound is deterministic.
pub const NATIVE_VARIANTS_WORK: &str = "TAM_RS_NATIVE_VARIANTS_WORK";

/// The bound without [`NATIVE_VARIANTS_WORK`]. On `f(s(x)) = s(f(x))`, which
/// lacks the finite variant property, the search gives up after 12 s.
#[cfg(feature = "lean-unification")]
const NATIVE_VARIANTS_WORK_DEFAULT: u64 = 1 << 16;

/// The start of the error that fails a native or proved-only session whose
/// own variant search did not finish within its bounds.
pub const VARIANTS_UNFINISHED: &str = "variant computation did not finish for";

/// The start of the error that fails a native or proved-only session whose
/// checker rejected the family listed on the theory author's premise that the
/// equations are convergent and have the finite variant property.
pub const VARIANTS_FAILED: &str = "variant computation failed for";

/// Whether `message` reports one of the two failures above, whose text
/// points at the Subterm Convergence and AC Coherence warnings.
pub fn is_variant_failure(message: &str) -> bool {
    message.contains(VARIANTS_UNFINISHED) || message.contains(VARIANTS_FAILED)
}

/// The work bound of one call of the unify check on proved-only
/// ([`MaudeHandle::certified_unifiers`]), in questions asked. The check
/// lists the proved family again and matches every member of it against the
/// family proposed, which can cost far more than listing it: on two stress
/// tests of wide AC products it asked more than 2^24 questions where the
/// total unifier asked a fraction. Past this bound the proved family, which
/// is in hand, is the answer. The largest check of the corpus asks 91246
/// questions (`features/xor/CH07` and its copies). The count is a function
/// of the request, so the bound is deterministic.
#[cfg(feature = "lean-unification")]
const UNIFY_CHECK_WORK: u64 = 1 << 20;

/// The fuel of the port of Maude's unification algorithm: a bound on the
/// depth of its recursion, far above what a protocol's unification needs.
/// The work bound of the call ([`SEARCH_WORK`]) bounds its time.
#[cfg(feature = "lean-unification")]
const MAUDE_PORT_FUEL: u64 = 1 << 20;

#[cfg(feature = "lean-unification")]
impl Reference {
    fn from_env() -> Result<Self, MaudeError> {
        let mut selected = Self::default();
        if let Some(value) = std::env::var_os("TAM_RS_NATIVE_REFERENCE") {
            let value = value.to_string_lossy();
            if value == "1" {
                selected = Self {
                    reduce: true,
                    variants: true,
                    unify: true,
                    ..Self::default()
                };
            } else {
                let named = value
                    .split(',')
                    .filter(|name| !name.is_empty() && *name != "0");
                for operation in named {
                    match operation {
                        "reduce" => selected.reduce = true,
                        "variants" => selected.variants = true,
                        "unify" => selected.unify = true,
                        _ => {
                            return Err(MaudeError::Other(format!(
                                "TAM_RS_NATIVE_REFERENCE: unknown operation {operation:?}"
                            )));
                        }
                    }
                }
            }
        }
        if let Some(value) = std::env::var_os(VARIANT_CHECK_WORK) {
            let value = value.to_string_lossy();
            selected.variant_check_work = value.parse().map_err(|_| {
                MaudeError::Other(format!(
                    "{VARIANT_CHECK_WORK}: expected a number of positions, got {value:?}"
                ))
            })?;
        }
        if let Some(value) = std::env::var_os(VARIANT_CHECK_SEARCH) {
            let value = value.to_string_lossy();
            selected.variant_check_search = value.parse().map_err(|_| {
                MaudeError::Other(format!(
                    "{VARIANT_CHECK_SEARCH}: expected a number of search steps, got {value:?}"
                ))
            })?;
        }
        if let Some(value) = std::env::var_os(MAUDE_VARIANTS_WORK) {
            let value = value.to_string_lossy();
            selected.maude_variants_work = value.parse().map_err(|_| {
                MaudeError::Other(format!(
                    "{MAUDE_VARIANTS_WORK}: expected a number of search steps, got {value:?}"
                ))
            })?;
        }
        if let Some(value) = std::env::var_os(MAUDE_VARIANTS_FUEL) {
            let value = value.to_string_lossy();
            selected.maude_variants_fuel = match value.parse() {
                Ok(0) => MAUDE_PORT_FUEL,
                Ok(fuel) => fuel,
                Err(_) => {
                    return Err(MaudeError::Other(format!(
                        "{MAUDE_VARIANTS_FUEL}: expected a number of layers, got {value:?}"
                    )))
                }
            };
        }
        if let Some(value) = std::env::var_os(NATIVE_VARIANTS_WORK) {
            let value = value.to_string_lossy();
            selected.native_variants_work = value.parse().map_err(|_| {
                MaudeError::Other(format!(
                    "{NATIVE_VARIANTS_WORK}: expected a number of narrowing sites, got {value:?}"
                ))
            })?;
        }
        if let Some(value) = std::env::var_os(SEARCH_WORK) {
            let value = value.to_string_lossy();
            selected.search_work = value.parse().map_err(|_| {
                MaudeError::Other(format!(
                    "{SEARCH_WORK}: expected a number of search steps, got {value:?}"
                ))
            })?;
        }
        Ok(selected)
    }
}

#[derive(Debug, Clone)]
enum NativeFailure {
    Unsupported(&'static str),
    #[cfg(feature = "lean-unification")]
    Runtime(String),
    /// A backend error absorbed by a caller that cannot return one.
    Absorbed(String),
}

/// Map a native runtime error. Cancellation stays a clean cancellation and
/// is never latched. Any other error invalidates the session: a caller that
/// recovers from the returned error still cannot publish a result, see
/// [`MaudeHandle::check_backend_status`]. Only native and proved-only reach
/// Lean.
///
/// Inside [`proposing`] an error is returned without being latched: the
/// work there only proposes, and its caller falls back to an answer it
/// already holds.
#[cfg(feature = "lean-unification")]
fn native_runtime_error(
    caches: &Arc<SharedMaudeCaches>,
    error: crate::lean_unification::Error,
) -> MaudeError {
    if error == crate::lean_unification::Error::Cancelled || cancellation::check().is_err() {
        MaudeError::Cancelled
    } else if PROPOSING.get() != 0 {
        MaudeError::NativeFailure(error.to_string())
    } else {
        caches.fail(|| NativeFailure::Runtime(error.to_string()))
    }
}

#[cfg(feature = "lean-unification")]
thread_local! {
    /// How many [`proposing`] scopes are open on this thread.
    static PROPOSING: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// Run `work`, whose result only proposes an answer that a proved check
/// decides, with the runtime errors of the Lean exports returned instead of
/// latched for the session ([`native_runtime_error`]). Its caller already
/// holds a proved answer and falls back to it on an error, so the error
/// must not fail the session. Nothing is lost by not latching: an error is
/// returned along the whole path to the caller, so no part of `work` goes on
/// with a placeholder, and a memo keeps only what was computed without one.
/// A placeholder of a caller with no error channel
/// ([`MaudeHandle::record_failure`]) is still latched.
#[cfg(feature = "lean-unification")]
fn proposing<T>(work: impl FnOnce() -> T) -> T {
    struct Scope;
    impl Drop for Scope {
        fn drop(&mut self) {
            PROPOSING.set(PROPOSING.get() - 1);
        }
    }
    PROPOSING.set(PROPOSING.get() + 1);
    let _scope = Scope;
    work()
}

impl NativeFailure {
    fn error(&self) -> MaudeError {
        match self {
            Self::Unsupported(operation) => MaudeError::UnsupportedOperation(operation),
            #[cfg(feature = "lean-unification")]
            Self::Runtime(reason) => MaudeError::NativeFailure(reason.clone()),
            Self::Absorbed(reason) => {
                MaudeError::Other(format!("algebra backend failed: {reason}"))
            }
        }
    }
}

struct MaudeProcessInner {
    backend: AlgebraBackend,
    maude_path: String,
    child: Arc<Mutex<MaudeChildReaper>>,
    turn: Arc<Turn>,
    initialized: bool,
    /// All x0 .. x{ordered_variables - 1} have been read in a consistent
    /// order. This belongs to the subprocess, not the shared reply cache.
    ordered_variables: u64,
    stdin: Option<ChildStdin>,
    stdout: Option<ChildStdout>,
    stats: MaudeStats,
    /// The theory signature — immutable after `start()`.  Shared (`Arc`) with
    /// the owning `MaudeHandle` so reads via `MaudeHandle::maude_sig()` are a
    /// refcount bump rather than a deep clone taken under this IPC mutex.
    sig: Arc<MaudeSig>,
    /// The session's caches, for the failure latch alone: a native or
    /// proved-only session asked for a Maude exchange records that here.
    caches: Arc<SharedMaudeCaches>,
}

/// Cached `TAM_DBG_MAUDE_IO` / `TAM_DBG_MAUDE_IO_FILTER` configuration.
/// Both env vars are constant for the process; `execute()` is the single
/// chokepoint for every Maude IPC round-trip, so read them once instead
/// of per call.  Returns `(trace_enabled, trace_full, filter)` preserving
/// the exact 3-way `TAM_DBG_MAUDE_IO` semantics (`""` / `"full"` / other)
/// and the substring `filter` value.
fn maude_io_trace_config() -> &'static (bool, bool, String) {
    static CFG: std::sync::OnceLock<(bool, bool, String)> = std::sync::OnceLock::new();
    CFG.get_or_init(|| {
        let trace_mode = std::env::var("TAM_DBG_MAUDE_IO").unwrap_or_default();
        let trace_enabled = !trace_mode.is_empty();
        let trace_full = trace_mode == "full";
        let filter = std::env::var("TAM_DBG_MAUDE_IO_FILTER").unwrap_or_default();
        (trace_enabled, trace_full, filter)
    })
}

impl MaudeProcessInner {
    fn unsupported_native_operation(&self, operation: &'static str) -> MaudeError {
        self.caches.fail(|| NativeFailure::Unsupported(operation))
    }

    fn require_maude(&self, operation: &'static str) -> Result<(), MaudeError> {
        if !self.backend.uses_maude() {
            return Err(self.unsupported_native_operation(operation));
        }
        Ok(())
    }

    fn with_cancellation<T>(
        &mut self,
        work: impl FnOnce(&mut Self) -> Result<T, MaudeError>,
    ) -> Result<T, MaudeError> {
        cancellation::check()?;
        let child = self.child.clone();
        let _registration = cancellation::current().map(|token| {
            token.on_cancel(move || {
                child.lock().unwrap().invalidate();
            })
        });
        // The timed I/O mutex does not poison on panic. Fail closed if an
        // exchange unwinds, so its unread reply can never reach another job.
        let result = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(self))) {
            Ok(result) => result,
            Err(panic) => {
                self.initialized = false;
                self.child.lock().unwrap().invalidate();
                std::panic::resume_unwind(panic);
            }
        };
        // Any interrupted or failed exchange invalidates this connection.
        // Keep complete memo entries, but discard its pipes before reuse.
        if result.is_err() {
            self.initialized = false;
            self.child.lock().unwrap().invalidate();
        }
        cancellation::check()?;
        result
    }

    fn initialize(&mut self) -> Result<(), MaudeError> {
        self.require_maude("Maude initialization")?;
        {
            let mut reaper = self.child.lock().unwrap();
            cancellation::check()?;
            if reaper.child.is_none() {
                if !reaper.restart {
                    return Err(MaudeError::Other("Maude exited unexpectedly".into()));
                }
                let (stdin, stdout, child) = spawn_maude(&self.maude_path)?;
                self.stdin = Some(stdin);
                self.stdout = Some(stdout);
                reaper.child = Some(child);
                reaper.restart = false;
                self.initialized = false;
            }
        }
        if !self.initialized {
            self.ordered_variables = 0;
            let started = std::time::Instant::now();
            self.read_until_prompt()?;
            for cmd in [
                "set show command off .\n",
                "set show timing off .\n",
                "set show stats off .\n",
            ] {
                self.execute_raw(cmd.as_bytes())?;
            }
            self.execute_raw(pp_theory(&self.sig).as_bytes())?;
            // VariableSymbol's order also depends on when the sort is first
            // used. Register every wire sort, plus the kind used for internal
            // unification variables, before queries can choose that order.
            // Reuse one name: this initializes the theory's finite sort set,
            // not an arbitrary bound on the number of input variables.
            let sorts = ["Msg", "Fresh", "Pub", "Node", "TOP", "[TOP]"];
            let mut cmd = String::from("parse in MSG : ");
            for sort in sorts
                .into_iter()
                .chain(self.sig.enable_nat.then_some("TamNat"))
            {
                cmd.push_str("cons(x0:");
                cmd.push_str(sort);
                cmd.push(',');
            }
            cmd.push_str("nil");
            cmd.extend(std::iter::repeat_n(
                ')',
                sorts.len() + usize::from(self.sig.enable_nat),
            ));
            cmd.push_str(" .\n");
            let reply = self.execute_raw(cmd.as_bytes())?;
            check_name_registration(&reply)?;
            self.ordered_variables = 1;
            #[cfg(test)]
            {
                let preamble = self.turn.preamble.lock().unwrap().clone();
                if !preamble.is_empty() {
                    self.execute_raw(&preamble)?;
                }
            }
            self.initialized = true;
            self.turn
                .startup_micros
                .store(started.elapsed().as_micros() as u64, Ordering::Relaxed);
        }
        Ok(())
    }

    /// Complete an optional worker's admission while it owns the transport.
    fn prepare_worker(&mut self) -> Result<(), MaudeError> {
        let running = self.child.lock().unwrap().is_running();
        let replace = match running {
            Ok(running) => !running,
            // Some kernels cannot observe exit without reaping. A real
            // round trip checks the existing connection under the startup
            // cancellation scope. initialize() checks an uninitialized one.
            Err(_) if self.initialized => self.execute_raw(b"set show timing off .\n").is_err(),
            Err(_) => false,
        };
        if replace {
            self.child.lock().unwrap().invalidate();
        }
        self.initialize()
    }

    fn execute(&mut self, cmd: &[u8], variable_bound: u64) -> Result<Vec<u8>, MaudeError> {
        self.require_maude("Maude execution")?;
        self.with_cancellation(|inner| {
            inner.initialize()?;
            inner.ensure_variable_names(variable_bound)?;
            inner.execute_raw(cmd)
        })
    }

    /// Maude compares variable names by their process-local intern ids. The
    /// identical theory establishes the same initial order in every worker;
    /// introduce all remaining input names in increasing numeric order before
    /// a query can introduce them in term traversal order. Grow geometrically
    /// so there are only O(log N) extra exchanges over a process's lifetime,
    /// with no fixed bound on the size of a query.
    ///
    /// Maude's own #/% names are separate families: unification's intermediate
    /// fresh variables have kind sorts, and completed substitutions / variants
    /// rename their variables into one fresh family. The generators used by
    /// these commands allocate each family from index zero in increasing order.
    /// Equation variable names are already interned by module loading, before
    /// any fresh names. Positions relative to subsequently introduced input
    /// names need not be fixed; the order within each family does.
    fn ensure_variable_names(&mut self, required: u64) -> Result<(), MaudeError> {
        if required <= self.ordered_variables {
            return Ok(());
        }
        let end = required.checked_next_power_of_two().unwrap_or(required);
        let cmd = name_order_command(self.ordered_variables, end);
        let reply = self.execute_raw(cmd.as_bytes())?;
        check_name_registration(&reply)?;
        self.ordered_variables = end;
        Ok(())
    }

    fn write_line(&mut self, line: &[u8]) -> Result<(), MaudeError> {
        let stdin = self
            .stdin
            .as_mut()
            .ok_or_else(|| MaudeError::Other("missing Maude stdin".into()))?;
        stdin.write_all(line)?;
        stdin.flush()?;
        Ok(())
    }

    fn read_until_prompt(&mut self) -> Result<Vec<u8>, MaudeError> {
        let mut buf = Vec::new();
        let mut tmp = [0u8; 4096];
        loop {
            // The prompt can only straddle the boundary between bytes read
            // before this iteration and the newly-appended chunk, so scan
            // only `buf[start..]` (keeping `PROMPT.len()-1` bytes of overlap)
            // instead of re-scanning the whole accumulated buffer each read
            // — O(N) total rather than O(N^2).  Result is identical because
            // `find_subseq` returns the first match and earlier prefixes
            // were already scanned (and rejected) on prior iterations.
            let start = buf.len().saturating_sub(PROMPT.len() - 1);
            let n = self
                .stdout
                .as_mut()
                .ok_or_else(|| MaudeError::Other("missing Maude stdout".into()))?
                .read(&mut tmp)?;
            if n == 0 {
                return Err(MaudeError::Other("Maude exited unexpectedly".into()));
            }
            buf.extend_from_slice(&tmp[..n]);
            if let Some(rel) = find_subseq(&buf[start..], PROMPT) {
                // Drop the prompt and everything after it in place; `buf` is
                // local, so truncating it beats copying the reply out.
                buf.truncate(start + rel);
                return Ok(buf);
            }
        }
    }

    fn execute_raw(&mut self, cmd: &[u8]) -> Result<Vec<u8>, MaudeError> {
        // `TAM_DBG_MAUDE_IO=1` — truncated trace (200 chars).
        // `TAM_DBG_MAUDE_IO=full` — full command + response.
        // `TAM_DBG_MAUDE_IO_FILTER=unify` — only dump unify calls
        //   (suppresses set/show/reduce noise).
        let &(trace_enabled, trace_full, ref filter) = maude_io_trace_config();
        // Only materialise the full command string when something will
        // actually read it — i.e. tracing is on, or a non-empty filter
        // needs the `contains` check.  In the common untraced path this
        // skips a heap allocation + byte-for-byte copy of the command.
        let cmd_keep = if trace_enabled || !filter.is_empty() {
            let cmd_str_full: String = cmd.iter().map(|&b| b as char).collect();
            let keep = filter.is_empty() || cmd_str_full.contains(filter.as_str());
            if trace_enabled && keep {
                let cmd_str = if trace_full {
                    cmd_str_full
                } else {
                    cmd_str_full.chars().take(200).collect()
                };
                eprintln!("[maude>] {}", cmd_str.replace('\n', "\\n"));
            }
            keep
        } else {
            true
        };
        self.write_line(cmd)?;
        let result = self.read_until_prompt();
        if trace_enabled && cmd_keep {
            match &result {
                Ok(reply) => {
                    let reply_str_full: String = reply.iter().map(|&b| b as char).collect();
                    let reply_str = if trace_full {
                        reply_str_full
                    } else {
                        reply.iter().take(200).map(|&b| b as char).collect()
                    };
                    eprintln!(
                        "[maude<] {} bytes: {}",
                        reply.len(),
                        reply_str.replace('\n', "\\n")
                    );
                }
                Err(e) => eprintln!("[maude<] ERR: {:?}", e),
            }
        }
        result
    }
}

/// The least time an exchange may keep a job that a sequential run would
/// visit earlier waiting before that job interrupts it.
const INTERRUPT_FLOOR: std::time::Duration = std::time::Duration::from_millis(250);
/// An interrupt costs a new process. Only pay that for an exchange that has
/// already run this many times as long as a process takes to start.
const INTERRUPT_STARTUPS: u32 = 4;
/// The longest an interrupted job stays away before it tries again, unless
/// an exchange may run for longer than this before it is interrupted.
const BACKOFF_CEILING: std::time::Duration = std::time::Duration::from_secs(4);

/// The exchange in flight on a process, visible to jobs waiting for it.
///
/// Jobs of one parallel map share a process when they have none of their
/// own. Some of them are speculative: a sequential run might never reach
/// them. A speculative exchange must not hold up a job that run would reach
/// first, so such a job may kill the process under it. The interrupted job
/// gives the process up, stays away for a while, and then repeats its
/// command on a new process.
#[derive(Default)]
struct Turn {
    state: parking_lot::Mutex<TurnState>,
    changed: parking_lot::Condvar,
    /// The waiter the process is held for after an interruption, or 0.
    /// Only that waiter may lock the process.
    reserved: AtomicU64,
    /// How long the last process took to start and load the theory.
    startup_micros: AtomicU64,
    /// Interrupted jobs staying away, and how often the process was locked
    /// or unlocked while any of them was.
    away: AtomicU64,
    uses: AtomicU64,
    /// Commands a test has every new process run after loading the theory.
    #[cfg(test)]
    preamble: Mutex<Vec<u8>>,
}

#[derive(Default)]
struct TurnState {
    exchange: Option<Exchange>,
    waiters: u64,
}

struct Exchange {
    rank: Option<tamarin_utils::parallel::Rank>,
    since: std::time::Instant,
    interrupted: bool,
}

/// Marks an exchange as in flight until it is finished or dropped.
struct InFlight<'a>(&'a Turn);

impl InFlight<'_> {
    /// End the exchange and report whether a waiter interrupted it.
    fn finish(self) -> bool {
        let exchange = self.0.state.lock().exchange.take();
        std::mem::forget(self);
        exchange.is_some_and(|exchange| exchange.interrupted)
    }
}

impl Drop for InFlight<'_> {
    fn drop(&mut self) {
        self.0.state.lock().exchange = None;
    }
}

impl Turn {
    fn begin(&self) -> InFlight<'_> {
        let rank = tamarin_utils::parallel::Rank::current();
        self.state.lock().exchange = Some(Exchange {
            rank,
            since: std::time::Instant::now(),
            interrupted: false,
        });
        InFlight(self)
    }

    /// How long an exchange may run before an earlier job may interrupt it.
    fn interrupt_after(&self) -> std::time::Duration {
        let startup = std::time::Duration::from_micros(self.startup_micros.load(Ordering::Relaxed));
        INTERRUPT_FLOOR.max(startup * INTERRUPT_STARTUPS)
    }

    /// How long until a job of this rank may interrupt the exchange in
    /// flight. `None` if it may not: there is none, it was interrupted
    /// already, or a sequential run would not reach the job first.
    fn patience(
        &self,
        state: &TurnState,
        rank: Option<&tamarin_utils::parallel::Rank>,
    ) -> Option<std::time::Duration> {
        let exchange = state.exchange.as_ref()?;
        let holder = exchange.rank.as_ref()?;
        (!exchange.interrupted && rank?.precedes(holder)).then(|| {
            self.interrupt_after()
                .saturating_sub(exchange.since.elapsed())
        })
    }

    fn release(&self, waiter: u64) {
        if waiter != 0
            && self
                .reserved
                .compare_exchange(waiter, 0, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
        {
            let _state = self.state.lock();
            self.changed.notify_all();
        }
    }

    /// Wait until the process is no longer held for `other`.
    fn wait_for_release(&self, other: u64) {
        let mut state = self.state.lock();
        if self.reserved.load(Ordering::Acquire) == other {
            self.changed
                .wait_for(&mut state, std::time::Duration::from_millis(50));
        }
    }

    /// Tell jobs that are staying away that the process is in use.
    #[inline]
    fn note_use(&self) {
        if self.away.load(Ordering::Relaxed) != 0 {
            self.uses.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// Stay away after an interruption: for `backoff`, or until nobody has
    /// used the process for as long as an exchange may run undisturbed.
    fn stay_away(&self, backoff: std::time::Duration) {
        const POLL: std::time::Duration = std::time::Duration::from_millis(20);
        self.away.fetch_add(1, Ordering::Relaxed);
        let away = std::time::Instant::now();
        let mut quiet = away;
        let mut uses = self.uses.load(Ordering::Relaxed);
        while cancellation::check().is_ok() {
            let other = self.reserved.load(Ordering::Acquire);
            if other != 0 {
                self.wait_for_release(other);
                quiet = std::time::Instant::now();
                continue;
            }
            let seen = self.uses.load(Ordering::Relaxed);
            if seen != uses {
                uses = seen;
                quiet = std::time::Instant::now();
            }
            if away.elapsed() >= backoff || quiet.elapsed() >= self.interrupt_after() {
                break;
            }
            std::thread::sleep(POLL);
        }
        self.away.fetch_sub(1, Ordering::Relaxed);
    }
}

/// The reservation a waiter holds after interrupting an exchange.
struct Waiter<'a> {
    turn: &'a Turn,
    id: u64,
}

impl Drop for Waiter<'_> {
    fn drop(&mut self) {
        self.turn.release(self.id);
    }
}

/// Exclusive use of a process's transport and counters. The lock is given
/// up only while an interrupted command waits to be repeated.
struct InnerGuard<'a> {
    guard: Option<parking_lot::MutexGuard<'a, MaudeProcessInner>>,
    handle: &'a MaudeHandle,
}

impl Deref for InnerGuard<'_> {
    type Target = MaudeProcessInner;
    fn deref(&self) -> &MaudeProcessInner {
        self.guard.as_ref().expect("the process is locked")
    }
}

impl std::ops::DerefMut for InnerGuard<'_> {
    fn deref_mut(&mut self) -> &mut MaudeProcessInner {
        self.guard.as_mut().expect("the process is locked")
    }
}

impl Drop for InnerGuard<'_> {
    fn drop(&mut self) {
        self.guard = None;
        self.handle.turn.note_use();
    }
}

impl InnerGuard<'_> {
    /// Run one command. If a job that needs the process sooner interrupts
    /// it, give the process up and run the command again later.
    fn execute(&mut self, cmd: &[u8], variable_bound: u64) -> Result<Vec<u8>, MaudeError> {
        let turn = &self.handle.turn;
        let mut backoff = turn.interrupt_after();
        loop {
            let exchange = turn.begin();
            let result = MaudeProcessInner::execute(self, cmd, variable_bound);
            if !exchange.finish() || result.is_ok() {
                return result;
            }
            // A job that interrupts once will usually be back. Stay away
            // for longer each time, so that repeating this command does not
            // keep holding it up.
            self.guard = None;
            turn.stay_away(backoff);
            self.guard = Some(self.handle.lock_process()?);
            backoff = (backoff * 2).min(BACKOFF_CEILING.max(turn.interrupt_after()));
        }
    }
}

fn spawn_maude(maude_path: &str) -> Result<(ChildStdin, ChildStdout, Child), MaudeError> {
    let mut command = Command::new(maude_path);
    tamarin_utils::process::isolate_process_group(&mut command);
    let mut child = command
        .args([
            "-interactive",
            "-no-tecla",
            "-no-banner",
            "-no-wrap",
            "-batch",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| MaudeError::Spawn(format!("{maude_path}: {e}")))?;
    Ok((
        child.stdin.take().expect("piped stdin"),
        child.stdout.take().expect("piped stdout"),
        child,
    ))
}

/// Reaper for the Maude `Child` handle.  Lives in its own `Arc<Mutex<...>>`
/// separate from the I/O mutex so that a watchdog can kill the
/// subprocess WITHOUT contending with a reader thread that's blocked
/// inside `read_until_prompt` while holding the I/O lock.
struct MaudeChildReaper {
    child: Option<Child>,
    // Failed exchanges permit a fresh process on the next request. An explicit
    // watchdog kill keeps this handle offline until returned to the pool.
    restart: bool,
}

impl MaudeChildReaper {
    fn is_running(&mut self) -> std::io::Result<bool> {
        self.child
            .as_mut()
            .map_or(Ok(false), tamarin_utils::process::child_is_running)
    }

    fn invalidate(&mut self) {
        if self.child.is_some() {
            self.restart = true;
            self.kill_and_wait();
        }
    }

    fn kill_and_wait(&mut self) {
        if let Some(mut c) = self.child.take() {
            tamarin_utils::process::kill_process_group(&mut c);
            let _ = c.wait();
        }
    }
}

impl Drop for MaudeChildReaper {
    fn drop(&mut self) {
        // Reap the Maude subprocess on handle drop.  `Child::drop`
        // alone DETACHES the process (the rust stdlib's std::process
        // does not kill on drop), leaking zombies.
        self.kill_and_wait();
    }
}

fn find_subseq(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || haystack.len() < needle.len() {
        return None;
    }
    haystack.windows(needle.len()).position(|w| w == needle)
}

/// A balanced term keeps Maude's parser stack logarithmic in the number of
/// names being registered. Every MSG module declares cons : TOP TOP -> TOP.
fn name_order_command(start: u64, end: u64) -> String {
    use std::fmt::Write;
    fn tree(start: u64, end: u64, out: &mut String) {
        if end - start == 1 {
            write!(out, "x{start}:Msg").unwrap();
        } else {
            let mid = start + (end - start) / 2;
            out.push_str("cons(");
            tree(start, mid, out);
            out.push(',');
            tree(mid, end, out);
            out.push(')');
        }
    }
    debug_assert!(start < end);
    let mut cmd = String::from("parse in MSG : ");
    tree(start, end, &mut cmd);
    cmd.push_str(" .\n");
    cmd
}

fn check_name_registration(reply: &[u8]) -> Result<(), MaudeError> {
    // Maude reports rejected commands without failing the pipe exchange.
    // Never publish a watermark unless it actually parsed the term.
    if reply.starts_with(b"TOP: cons(")
        || reply.starts_with(b"[TOP]: cons(")
        || reply.starts_with(b"Msg: x")
    {
        Ok(())
    } else {
        Err(MaudeError::Other(format!(
            "Maude rejected variable name registration: {}",
            String::from_utf8_lossy(reply)
        )))
    }
}

/// Handle to an algebra session (no subprocess on native or proved-only).
/// Cloneable; uses an `Arc<Mutex<...>>`
/// internally to serialize exchanges with the Maude subprocess.
///
/// Parallel jobs may share one handle. On the Maude backend they take turns
/// on the process (see [`Turn`]). A native or proved-only session has no transport to
/// take turns on: every answer is computed on the calling thread from the
/// request and the immutable signature, the session memos and the failure
/// latch are behind their own short locks, and `inner` is locked only to
/// bump a counter. No call into the Lean library is made with a lock held,
/// so jobs that share such a handle run their searches concurrently
/// and one that is cancelled inside a search holds nothing up.
/// The `Child` reaper sits in its OWN mutex so a watchdog can
/// `kill_subprocess()` even while a reader thread is blocked on Maude
/// IPC inside `inner` — without this split, the watchdog deadlocks
/// trying to acquire the same mutex the blocked reader holds.
#[derive(Clone)]
pub struct MaudeHandle {
    backend: AlgebraBackend,
    /// The caller supplied Tamarin's canonical, finite-variant theory premises.
    #[cfg(feature = "lean-unification")]
    theory_fallback: bool,
    inner: Arc<parking_lot::Mutex<MaudeProcessInner>>,
    child: Arc<Mutex<MaudeChildReaper>>,
    turn: Arc<Turn>,
    /// The session's memo caches, provenance tally and failure latch, read
    /// without the I/O mutex.
    caches: Arc<SharedMaudeCaches>,
    /// Monotonically-increasing counter for fresh-variable allocation.
    ///
    /// Mirrors Haskell's `MonadFresh` (`FreshT m` in lib/utils): a SINGLE
    /// global counter shared across the entire proof session so that
    /// every `freshLVar` call gets a unique idx.  Without this, two
    /// independent Maude calls can both compute `avoid_max + 1` as the
    /// next witness idx and produce colliding `(name, idx)` LVars at
    /// different sorts (e.g. `~mw:Pub:17` from one call and
    /// `~mw:Msg:17` from another).  Those collisions break our
    /// `(name, sort, idx)` LVar identity, leading to sort-conflated
    /// saved source cases.
    ///
    /// Used by:
    /// - `msubst_to_lnsubst_with_avoid` for Maude witness allocation.
    /// - `freshen_witness_range` (eq_store) for post-unification renames.
    /// - `freshen_rule` (reduction) for rule shift.
    ///
    /// Every consumer first calls `ensure_above(local_avoid_max)` to
    /// guarantee the counter is at least as high as the current system
    /// bounds, then calls `fresh_idx()` to allocate.  The counter NEVER
    /// goes backward, so once a witness/rule idx is allocated it can
    /// never be reused.
    fresh_counter: Arc<AtomicU64>,
    /// The theory signature, shared (`Arc`) with `inner` and across every
    /// `with_fresh_counter_from` clone.  Immutable after `start()`, so
    /// `maude_sig()` hands out a cheap refcount-bumped clone WITHOUT taking the
    /// IPC mutex or deep-cloning the `BTreeSet`s.
    sig: Arc<MaudeSig>,
    /// The live rule heads permit the symbol-only or structural normal-form
    /// shortcut, respectively. The latter also requires every `sig.st_rules`
    /// LHS to be Ac/C-free (`term_ac_c_free`), so that `nf_via_haskell`'s
    /// no-AC st-rule matcher is complete for this signature. Computed once
    /// at `start_with_caches` (the signature is immutable afterwards).
    reduce_by_symbol: bool,
    reduce_by_structure: bool,
    /// Operators printed by this native or proved-only session, derived from
    /// source declarations.
    native_declarations: Option<Arc<crate::function_symbols::FunSig>>,
    /// Where native or proved-only answers through the whole-command exports
    /// alone (`TAM_RS_NATIVE_REFERENCE`), and the bounds of its Lean calls.
    #[cfg(feature = "lean-unification")]
    reference: Reference,
    /// Immutable signature data used by native workers without the IPC mutex.
    #[cfg(feature = "lean-unification")]
    native_rules: Arc<std::sync::OnceLock<Option<crate::lean_unification::RuleTable>>>,
}

impl std::fmt::Debug for MaudeHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "MaudeHandle({:?})", self.backend)
    }
}

impl MaudeHandle {
    #[cfg(feature = "lean-unification")]
    fn native_rules(&self) -> Option<&crate::lean_unification::RuleTable> {
        self.native_rules
            .get_or_init(|| crate::lean_unification::RuleTable::new(&self.sig))
            .as_ref()
    }

    /// The session's theory description, built once for all the handles
    /// that share the session's caches, which all have this signature.
    /// `None` when it cannot express the signature.
    #[cfg(feature = "lean-unification")]
    fn native_theory(&self) -> Option<&Arc<crate::lean_unification::Theory>> {
        self.caches
            .native_theory
            .get_or_init(|| crate::lean_unification::Theory::new(&self.sig).map(Arc::new))
            .as_ref()
    }

    /// Maude's ranks of the session's module ([`crate::maude_ranks`]),
    /// built once for all the handles that share the session's caches.
    #[cfg(feature = "lean-unification")]
    fn maude_ranks(&self) -> &crate::maude_ranks::MaudeRanks {
        self.caches
            .maude_ranks
            .get_or_init(|| crate::maude_ranks::MaudeRanks::new(&self.sig))
    }

    /// Narrow one free application on distinct message variables and retain
    /// its normal result. Unsupported inputs use the caller's ordinary path.
    ///
    /// Proved-only uses the proposed bindings only after the Lean
    /// certificate checker accepted them as a complete set of variants of
    /// the application, and takes each value from the proved reducer.
    pub fn observed_application_variants(
        &self,
        application: &LNTerm,
    ) -> Result<Option<Vec<ApplicationVariant>>, MaudeError> {
        self.check_backend_status()?;
        cancellation::check()?;
        // The Maude backend lists these variants with `get variants`, which
        // native hands to the same checked route as proved-only.
        #[cfg(feature = "lean-unification")]
        if !self.backend.uses_maude()
            && let Some(table) = self.native_rules()
        {
            let arms = table
                .observed_application_variants(application)
                .map_err(|e| self.lean_error(e))?;
            return arms
                .map(|arms| self.checked_application_variants(application, arms))
                .transpose();
        }
        let _ = application;
        Ok(None)
    }

    #[cfg(feature = "lean-unification")]
    fn checked_application_variants(
        &self,
        application: &LNTerm,
        mut arms: Vec<ApplicationVariant>,
    ) -> Result<Vec<ApplicationVariant>, MaudeError> {
        let certified = {
            let family: Vec<_> = arms.iter().map(|arm| arm.bindings.clone()).collect();
            let (origin, cached) = self.checked_family(application, &family)?;
            if cached {
                let tally = &self.caches.provenance;
                tally.record_cached(Asked::Variants, origin);
            } else {
                self.caches.provenance.record(Asked::Variants, origin);
            }
            origin == Origin::Proved
        };
        for arm in &mut arms {
            let bindings = crate::subst::Subst::from_list(arm.bindings.clone());
            let value = self.reduce(&crate::subst::apply_vterm(&bindings, application.clone()))?;
            // A certified table has one normal form, so the proposal must
            // have named it. On any other table the reducer's reduct is used.
            if certified && value != arm.value {
                return Err(self.caches.fail(|| {
                    NativeFailure::Runtime(format!(
                        "variants not certified: the proposed value {} of {application} \
                         is not its normal form {value}",
                        arm.value
                    ))
                }));
            }
            arm.value = value;
        }
        Ok(arms)
    }

    /// Start a new Maude process and load the theory module for `sig`,
    /// with a fresh private cache set (see [`Self::start_with_caches`]).
    /// The entry point for standalone handles — one-shot commands, tests,
    /// per-request server handles — that share memo results with nobody.
    pub fn start(maude_path: &str, sig: MaudeSig) -> Result<Self, MaudeError> {
        Self::start_with_caches(maude_path, sig, Arc::new(SharedMaudeCaches::default()))
    }

    /// Start a new Maude process and load the theory module for `sig`,
    /// consulting `caches` for the memo lookups.  Handles that share one
    /// `SharedMaudeCaches` MUST be started with the identical `sig` — see
    /// the struct doc's byte-parity argument.  The per-theory session
    /// (run.rs: `file_maude` plus its `MaudePool` members) is the one
    /// sharing site.
    pub fn start_with_caches(
        maude_path: &str,
        sig: MaudeSig,
        caches: Arc<SharedMaudeCaches>,
    ) -> Result<Self, MaudeError> {
        Self::start_with_backend_and_caches(maude_path, sig, AlgebraBackend::default(), caches)
    }

    pub fn start_with_backend(
        maude_path: &str,
        sig: MaudeSig,
        backend: AlgebraBackend,
    ) -> Result<Self, MaudeError> {
        Self::start_with_backend_and_caches(
            maude_path,
            sig,
            backend,
            Arc::new(SharedMaudeCaches::default()),
        )
    }

    /// Open a protocol theory under Tamarin's equational-theory contract.
    /// The full active presentation must be range-restricted, sort-preserving,
    /// terminating and confluent modulo C/AC, with the finite variant property.
    /// These semantic conditions are supplied by the theory author. Raw sessions
    /// can use `start_with_backend` for certificate-only fallback.
    pub fn start_for_tamarin_theory(
        maude_path: &str,
        sig: MaudeSig,
        backend: AlgebraBackend,
        caches: Arc<SharedMaudeCaches>,
    ) -> Result<Self, MaudeError> {
        #[cfg_attr(not(feature = "lean-unification"), allow(unused_mut))]
        let mut session = Self::start_with_backend_and_caches(maude_path, sig, backend, caches)?;
        #[cfg(feature = "lean-unification")]
        {
            session.theory_fallback = !backend.uses_maude();
        }
        Ok(session)
    }

    /// Start a backend session. Native and proved-only create no subprocess
    /// or pipes.
    /// All handles sharing caches must use the same signature, backend and theory assumptions.
    pub fn start_with_backend_and_caches(
        maude_path: &str,
        sig: MaudeSig,
        backend: AlgebraBackend,
        caches: Arc<SharedMaudeCaches>,
    ) -> Result<Self, MaudeError> {
        backend.validate().map_err(MaudeError::Other)?;
        caches.backend.get_or_init(|| backend);
        // Wrap once: `inner`, the handle, and every `with_fresh_counter_from`
        // clone share this single immutable signature.
        let sig = Arc::new(sig);
        // stderr: INHERIT, not pipe.  HS uses `runInteractiveCommand`
        // (System.Process) at Maude/Process.hs, which opens a PIPE for
        // stderr too — the returned `herr` (captured into the `MP` record
        // at Maude/Process.hs) is a real stderr pipe handle.  HS simply
        // never reads/drains that pipe.  We deliberately INHERIT stderr
        // instead, because an undrained stderr pipe would deadlock us:
        // if we pipe stderr but never drain it,
        // Maude eventually fills the ~64KB stderr pipe buffer (e.g.
        // bilinear-pairing examples like `ake/bilinear/Scott.spthy`
        // trigger Maude diagnostic chatter), then blocks in `write(2)`
        // on stderr.  Our reader thread is meanwhile blocked in
        // `read(2)` on stdout waiting for the prompt that Maude will
        // never reach.  Classic pipe-buffer deadlock — verified on
        // Scott.spthy::key_secrecy where the RS process sat at 0% CPU
        // for 55s of a 60s timeout while Maude's wchan was
        // `anon_pipe_write` and the RS reader was `anon_pipe_read`.
        cancellation::check()?;
        let (stdin, stdout, child) = if backend.uses_maude() {
            let (stdin, stdout, child) = spawn_maude(maude_path)?;
            (Some(stdin), Some(stdout), Some(child))
        } else {
            (None, None, None)
        };
        let reaper = Arc::new(Mutex::new(MaudeChildReaper {
            child,
            restart: false,
        }));
        let indexed = reduction_heads_indexed(&sig);
        let turn = Arc::<Turn>::default();
        let mut inner = MaudeProcessInner {
            backend,
            maude_path: maude_path.to_owned(),
            child: reaper.clone(),
            turn: turn.clone(),
            initialized: false,
            ordered_variables: 0,
            stdin,
            stdout,
            stats: MaudeStats::default(),
            sig: Arc::clone(&sig),
            caches: Arc::clone(&caches),
        };
        if backend.uses_maude() {
            inner.with_cancellation(MaudeProcessInner::initialize)?;
        }
        Ok(MaudeHandle {
            backend,
            #[cfg(feature = "lean-unification")]
            theory_fallback: false,
            inner: Arc::new(parking_lot::Mutex::new(inner)),
            child: reaper,
            turn,
            caches,
            // The global fresh counter starts at 0 (HS-faithful: HS's
            // `MonadFresh` global counter starts at 0).
            fresh_counter: Arc::new(AtomicU64::new(0)),
            native_declarations: (!backend.uses_maude()).then(|| Arc::new(sig.declared_fun_syms())),
            // The two normal-form shortcuts of `reduce` save a round trip to
            // Maude. Proved-only has none to save: every reduction is the
            // proved export's, at no measurable cost. Native keeps them, as
            // it keeps every front end of the Maude backend.
            reduce_by_symbol: backend != AlgebraBackend::ProvedOnly
                && indexed
                && sig.has_no_ac_operators(),
            reduce_by_structure: backend != AlgebraBackend::ProvedOnly
                && indexed
                && sig.st_lhs_all_ac_c_free(),
            sig,
            #[cfg(feature = "lean-unification")]
            native_rules: Default::default(),
            #[cfg(feature = "lean-unification")]
            reference: if !backend.uses_maude() {
                Reference::from_env()?
            } else {
                Reference::default()
            },
        })
    }

    pub fn backend(&self) -> AlgebraBackend {
        self.backend
    }

    /// This session with the default settings of its Lean calls, whatever
    /// `TAM_RS_NATIVE_REFERENCE` and the bound variables say: the check of the
    /// precomputed intruder rules on proved-only answers the same way in
    /// every run. The Maude backend has no such settings.
    pub fn with_default_settings(self) -> Self {
        #[cfg(feature = "lean-unification")]
        {
            let mut session = self;
            session.reference = Reference::default();
            session
        }
        #[cfg(not(feature = "lean-unification"))]
        {
            self
        }
    }

    /// Normalize, list variants and unify through the whole-command exports
    /// alone, or not.
    #[cfg(all(test, feature = "lean-unification"))]
    pub(crate) fn set_reference(&mut self, all: bool) {
        self.reference = Reference {
            reduce: all,
            variants: all,
            unify: all,
            ..Reference::default()
        };
    }

    /// Answer unifications with the total unifier's family alone (`true`),
    /// as `TAM_RS_NATIVE_REFERENCE=unify` does, or propose native's family
    /// to the check first, after `tamper` has replaced it.
    #[cfg(all(test, feature = "lean-unification"))]
    pub(crate) fn set_unify_reference(
        &mut self,
        alone: bool,
        tamper: Option<fn(&mut crate::lean_unification::Substitutions)>,
    ) {
        self.reference.unify = alone;
        self.reference.tamper_unifiers = tamper;
    }

    /// Make the equation store's split on proved-only fail at `fault`.
    #[cfg(all(test, feature = "lean-unification"))]
    pub(crate) fn set_split_fault(&mut self, fault: Option<SplitFault>) {
        self.reference.split_fault = fault;
    }

    /// Check proposed families with the work bound `work` (zero for none),
    /// after `tamper` has replaced them.
    #[cfg(all(test, feature = "lean-unification"))]
    pub(crate) fn set_variant_check(
        &mut self,
        work: u64,
        tamper: Option<fn(&mut crate::lean_unification::Substitutions)>,
    ) {
        self.reference.variant_check_work = work;
        self.reference.tamper_variants = tamper;
    }

    /// Let one call of the contract export of Maude's variant listings, and
    /// of the generator behind it, take `work` search steps (zero for no
    /// bound) before it gives up, as [`MAUDE_VARIANTS_WORK`] does for a whole
    /// process.
    #[cfg(feature = "lean-unification")]
    pub fn set_maude_variants_work(&mut self, work: u64) {
        self.reference.maude_variants_work = work;
    }

    /// Replace the family the generator of Maude's listings proposes before
    /// it is checked.
    #[cfg(all(test, feature = "lean-unification"))]
    pub(crate) fn set_maude_variants_tamper(
        &mut self,
        tamper: Option<fn(&mut crate::lean_unification::Substitutions)>,
    ) {
        self.reference.tamper_maude_variants = tamper;
    }

    /// Whether native asks the contract export of Maude's listings before
    /// the generator; without it every request goes to the generator.
    #[cfg(all(test, feature = "lean-unification"))]
    pub(crate) fn set_proved_maude_variants(&mut self, ask: bool) {
        self.reference.proved_maude_variants = ask;
    }

    /// Stop one interruptible Lean search after `work` steps (zero for no
    /// bound), as [`SEARCH_WORK`] does for a whole process.
    #[cfg(feature = "lean-unification")]
    pub fn set_search_work(&mut self, work: u64) {
        self.reference.search_work = work;
    }

    /// Stop one call of the variant certificate checker after `work` search
    /// steps (zero for no bound), as [`VARIANT_CHECK_SEARCH`] does for a
    /// whole process.
    #[cfg(feature = "lean-unification")]
    pub fn set_variant_check_search(&mut self, work: u64) {
        self.reference.variant_check_search = work;
    }

    /// What `EquationStore::remove_permutations` kept for `key` earlier in
    /// this session.
    pub fn remembered_permutations(
        &self,
        key: &PermutationKey,
    ) -> Option<Vec<crate::subst_vfresh::LNSubstVFresh>> {
        self.caches
            .permutations
            .lock()
            .unwrap()
            .kept
            .get(key)
            .cloned()
    }

    /// Remember what `EquationStore::remove_permutations` kept for `key`,
    /// unless this work may not write to stores other jobs read.
    pub fn remember_permutations(
        &self,
        key: PermutationKey,
        kept: Vec<crate::subst_vfresh::LNSubstVFresh>,
    ) {
        if self.intact() {
            self.caches.permutations.lock().unwrap().insert(key, kept);
        }
    }

    /// Which component has answered each command of this session so far.
    pub fn provenance(&self) -> crate::algebra_provenance::ProvenanceSnapshot {
        self.caches.provenance.snapshot()
    }

    /// The families of variants this session obtained by `route` so far.
    pub fn variant_route_count(&self, route: crate::algebra_provenance::VariantRoute) -> u64 {
        self.caches.provenance.route(route)
    }

    /// Count an algebra question the constraint solver settled in trusted
    /// Rust, or passed on to this handle, in this session's tally
    /// (`TAM_MAUDE_CACHE_STATS`). Counting changes no answer.
    pub fn record_solver(&self, answer: crate::algebra_provenance::SolverAnswer) {
        self.caches.provenance.record_solver(answer);
    }

    /// What [`Self::record_solver`] counted as `answer` in this session.
    pub fn solver_count(&self, answer: crate::algebra_provenance::SolverAnswer) -> u64 {
        self.caches.provenance.solver(answer)
    }

    /// Whether this native or proved-only session rests on the theory author's premise
    /// that the equations are convergent: its rewrite table has been built
    /// and the Lean certifier did not accept it, or an answer was already
    /// counted as [`Origin::Assumed`]. The table is built by the first
    /// normalization or variant check, so this is `false` before then, and it
    /// never turns back to `false`. Always `false` on Maude, which makes the
    /// same assumption for every theory without a certifier to consult.
    /// Reads the session state only: it builds nothing and changes no answer.
    pub fn convergence_assumed(&self) -> bool {
        if self.backend.uses_maude() {
            return false;
        }
        #[cfg(feature = "lean-unification")]
        if let Some(Some(table)) = self.caches.reduction_table.lock().unwrap().as_ref()
            && !table.certified()
        {
            return true;
        }
        let seen = self.provenance();
        [Asked::Unify, Asked::Match, Asked::Reduce, Asked::Variants]
            .into_iter()
            .any(|command| {
                seen.fresh(command, Origin::Assumed) + seen.cached(command, Origin::Assumed) != 0
            })
    }

    /// Must succeed before any consumer publishes a result, even if a helper
    /// recovered from a backend error. Applies to every backend: it fails
    /// for a failure latched for the session, and for a failure of the
    /// parallel job this thread is running or of a job around it. Both hold
    /// native runtime failures and errors recorded by
    /// [`Self::record_failure`].
    pub fn check_backend_status(&self) -> Result<(), MaudeError> {
        match self.caches.native_failure.get() {
            Some(failure) => Err(failure.error()),
            None => job_status(),
        }
    }

    /// Whether this work may write to a store other jobs read. A failed job
    /// keeps what it computes to itself.
    fn intact(&self) -> bool {
        self.check_backend_status().is_ok()
    }

    /// The session's store of unifier replies, for work that may write to it.
    #[cfg(feature = "lean-unification")]
    fn shared_replies(&self) -> Option<&crate::lean_unification::UnifyReplies> {
        self.intact().then_some(&self.caches.unify_replies)
    }

    /// Record a backend error that the caller cannot return.
    ///
    /// Some algebra queries sit behind interfaces without an error channel
    /// (normal-form predicates, simplifier closures). Such a caller continues
    /// with a placeholder, and the record guarantees the placeholder never
    /// becomes a verdict: [`Self::check_backend_status`] fails from now on
    /// for the work that ran into the error. That is the parallel job
    /// running here and whatever uses its result, or, outside such a job,
    /// every handle of the session.
    ///
    /// Cancellation is not a failure and is not recorded. The cancelled
    /// request's token stays cancelled, so the job boundary discards whatever
    /// was computed from the placeholder.
    pub fn record_failure(&self, error: &MaudeError) {
        if matches!(error, MaudeError::Cancelled) {
            return;
        }
        self.caches
            .fail(|| NativeFailure::Absorbed(error.to_string()));
    }

    /// The value of `result`, or `placeholder` after latching its error with
    /// [`Self::record_failure`]. Only for callers without an error channel.
    pub fn absorb<T>(&self, result: Result<T, MaudeError>, placeholder: impl FnOnce() -> T) -> T {
        match result {
            Ok(value) => value,
            Err(error) => {
                self.record_failure(&error);
                placeholder()
            }
        }
    }

    /// Return the next unique idx and increment the counter.
    /// Mirrors Haskell's `freshIdent` / `freshLVar` — every call returns
    /// a globally-unique integer across the entire proof session.
    pub fn fresh_idx(&self) -> u64 {
        self.fresh_counter.fetch_add(1, Ordering::SeqCst)
    }

    /// Atomically reserve `n` consecutive idxs from the global counter,
    /// returning the FIRST one.  Used by `freshen_rule` to shift a rule's
    /// vars into a globally unique range without per-call collisions.
    /// Haskell's MonadFresh equivalent: `freshIdents n` (replicates
    /// `freshIdent` n times).
    pub fn reserve_idxs(&self, n: u64) -> u64 {
        if n == 0 {
            return self.fresh_counter.load(Ordering::SeqCst);
        }
        self.fresh_counter.fetch_add(n, Ordering::SeqCst)
    }

    /// Bump the counter so the next allocation is strictly greater than `n`.
    /// No-op if the counter is already > `n`.  Callers use this before
    /// `fresh_idx()` to guarantee new allocations don't collide with
    /// any system var below `n`.  The counter never goes backward.
    pub fn ensure_above(&self, n: u64) {
        let target = n.saturating_add(1);
        let mut cur = self.fresh_counter.load(Ordering::SeqCst);
        while cur < target {
            match self.fresh_counter.compare_exchange(
                cur,
                target,
                Ordering::SeqCst,
                Ordering::SeqCst,
            ) {
                Ok(_) => return,
                Err(actual) => cur = actual,
            }
        }
    }

    /// Current counter value (for diagnostics / probe output).
    pub fn fresh_counter_peek(&self) -> u64 {
        self.fresh_counter.load(Ordering::SeqCst)
    }

    /// Force-set the counter to `n` (overwriting the current value
    /// even if `n` is BELOW current).  Used by `apply_eq_store` to
    /// reset the counter between per-variant Maude calls so each
    /// variant's witness allocation starts from the same baseline —
    /// HS-faithful `evalFreshAvoiding` semantics where each
    /// per-variant `applyBound` call has its own fresh state.
    ///
    /// IMPORTANT: callers MUST advance the counter back to the high
    /// water mark after the per-variant loop or subsequent
    /// allocations could collide with the per-variant outputs.
    pub fn reset_counter_to(&self, n: u64) {
        self.fresh_counter.store(n, Ordering::SeqCst);
    }

    /// Clone this handle but with a FRESH fresh_counter initialised to
    /// `avoid_max + 1`.  Mirrors Haskell's `runReduction _ _ _ (avoid sys)`
    /// — every Reduction starts with a counter that's local to that
    /// Reduction call, computed from the system's current free-var max.
    /// Within the Reduction the counter advances (so sequential calls
    /// don't collide), but the next Reduction starts fresh.
    ///
    /// The Maude PROCESS state (the `inner`/`child` Arcs) is shared —
    /// only the counter is per-handle. Logical variable indices are scoped by
    /// each call's conversion context; the shared process serializes queries
    /// and registers wire names in a consistent order before executing them.
    pub fn with_fresh_counter_from(&self, avoid_max: u64) -> MaudeHandle {
        MaudeHandle {
            backend: self.backend,
            #[cfg(feature = "lean-unification")]
            theory_fallback: self.theory_fallback,
            inner: self.inner.clone(),
            child: self.child.clone(),
            turn: self.turn.clone(),
            caches: self.caches.clone(),
            fresh_counter: Arc::new(AtomicU64::new(avoid_max.saturating_add(1))),
            reduce_by_symbol: self.reduce_by_symbol,
            reduce_by_structure: self.reduce_by_structure,
            sig: Arc::clone(&self.sig),
            native_declarations: self.native_declarations.clone(),
            #[cfg(feature = "lean-unification")]
            native_rules: Arc::clone(&self.native_rules),
            #[cfg(feature = "lean-unification")]
            reference: self.reference,
        }
    }

    /// Like [`with_fresh_counter_from`] but takes the NEXT-draw value
    /// directly (HS `FreshState` units).  HS `avoid sys` (LTerm.hs,
    /// `maybe 0 (succ . snd) . boundsVarIdx`) is legitimately 0 for a
    /// system with NO free variables (e.g. a lemma's root system: closed
    /// formula, no nodes), which the `avoid_max + 1` form cannot express.
    pub fn with_fresh_counter_next(&self, next: u64) -> MaudeHandle {
        MaudeHandle {
            backend: self.backend,
            #[cfg(feature = "lean-unification")]
            theory_fallback: self.theory_fallback,
            inner: self.inner.clone(),
            child: self.child.clone(),
            turn: self.turn.clone(),
            caches: self.caches.clone(),
            fresh_counter: Arc::new(AtomicU64::new(next)),
            reduce_by_symbol: self.reduce_by_symbol,
            reduce_by_structure: self.reduce_by_structure,
            sig: Arc::clone(&self.sig),
            native_declarations: self.native_declarations.clone(),
            #[cfg(feature = "lean-unification")]
            native_rules: Arc::clone(&self.native_rules),
            #[cfg(feature = "lean-unification")]
            reference: self.reference,
        }
    }

    /// The theory signature.  Cheap: a refcount bump on the shared immutable
    /// `Arc<MaudeSig>` — NO IPC-mutex lock and NO deep clone of the signature's
    /// `BTreeSet`s.  Hot proof-search predicates probe `reducible_fun_syms_fast`
    /// etc. through this; returning the `Arc` keeps those reads allocation-free
    /// and lock-free.
    pub fn maude_sig(&self) -> Arc<MaudeSig> {
        Arc::clone(&self.sig)
    }

    /// Kill the underlying Maude subprocess.  Use as a watchdog when a
    /// prove_lemma call is blocked inside a synchronous Maude IPC read
    /// (no internal deadline can catch that — the read just sits there
    /// waiting for stdout bytes).  After kill, any pending read returns
    /// EOF and the worker thread unwinds with an error. The owned process
    /// group is killed before reaping its leader, including wrapper children
    /// holding the pipes open. Repeated calls are harmless.
    ///
    /// Locks ONLY `self.child` (the dedicated reaper mutex), NOT
    /// `self.inner`, so it can fire while a reader thread holds the
    /// I/O mutex inside `read_until_prompt`.  Without this split the
    /// watchdog deadlocks with the very thread it's trying to unblock.
    pub fn kill_subprocess(&self) {
        if let Ok(mut reaper) = self.child.lock() {
            reaper.restart = false;
            reaper.kill_and_wait();
        }
    }

    /// Latch that this native or proved-only session was asked for something
    /// it cannot answer, and return the session's failure.
    fn unsupported_native_operation(&self, operation: &'static str) -> MaudeError {
        self.caches.fail(|| NativeFailure::Unsupported(operation))
    }

    /// Fail a native or proved-only session that reaches a Maude exchange.
    fn require_maude(&self, operation: &'static str) -> Result<(), MaudeError> {
        if !self.backend.uses_maude() {
            return Err(self.unsupported_native_operation(operation));
        }
        Ok(())
    }

    /// Bump a per-handle counter of a Lean answer. Nothing holds the lock of
    /// a native or proved-only session for longer than such a bump.
    #[cfg(feature = "lean-unification")]
    fn bump_stats(&self, bump: impl FnOnce(&mut MaudeStats)) {
        bump(&mut self.inner.lock().stats);
    }

    /// Lock the process for this job. A cancelled waiter leaves without it.
    #[inline]
    fn lock_inner(&self) -> Result<InnerGuard<'_>, cancellation::Cancelled> {
        Ok(InnerGuard {
            guard: Some(self.lock_process()?),
            handle: self,
        })
    }

    #[inline]
    fn lock_process(
        &self,
    ) -> Result<parking_lot::MutexGuard<'_, MaudeProcessInner>, cancellation::Cancelled> {
        // Cached operations frequently take an uncontended lock.
        if self.turn.reserved.load(Ordering::Relaxed) == 0
            && let Some(guard) = self.inner.try_lock()
            // An interrupting job may have reserved the process meanwhile.
            && self.turn.reserved.load(Ordering::Acquire) == 0
        {
            self.turn.note_use();
            cancellation::check()?;
            return Ok(guard);
        }
        self.lock_process_contended()
    }

    #[cold]
    fn lock_process_contended(
        &self,
    ) -> Result<parking_lot::MutexGuard<'_, MaudeProcessInner>, cancellation::Cancelled> {
        const POLL: std::time::Duration = std::time::Duration::from_secs(1);
        let turn = &*self.turn;
        let mut waiter = Waiter { turn, id: 0 };
        loop {
            cancellation::check()?;
            // A job waiting for a value this one is building can lend it an
            // earlier rank at any time.
            let rank = tamarin_utils::parallel::Rank::current();
            let reserved = turn.reserved.load(Ordering::Acquire);
            if reserved != 0 && reserved != waiter.id {
                turn.wait_for_release(reserved);
                continue;
            }
            // Wake on unlock, like an ordinary mutex. The timeout bounds
            // cancellation latency and the wait behind a speculative exchange.
            let wait = turn
                .patience(&turn.state.lock(), rank.as_ref())
                .map_or(POLL, |wait| {
                    wait.clamp(std::time::Duration::from_millis(1), POLL)
                });
            if let Some(guard) = self.inner.try_lock_for(wait) {
                let reserved = turn.reserved.load(Ordering::Acquire);
                if reserved != 0 && reserved != waiter.id {
                    continue;
                }
                turn.note_use();
                cancellation::check()?;
                return Ok(guard);
            }
            waiter.id = self.interrupt_exchange(rank.as_ref(), waiter.id);
        }
    }

    /// Kill the exchange in flight if a sequential run would reach `rank`
    /// first and the exchange has had its time, and hold the process for
    /// this waiter. Returns the waiter's reservation: `held`, or a new one.
    fn interrupt_exchange(&self, rank: Option<&tamarin_utils::parallel::Rank>, held: u64) -> u64 {
        let turn = &*self.turn;
        let mut state = turn.state.lock();
        if turn.reserved.load(Ordering::Acquire) != held
            || !turn
                .patience(&state, rank)
                .is_some_and(|left| left.is_zero())
        {
            return held;
        }
        let exchange = state.exchange.as_mut().expect("an exchange is in flight");
        if tamarin_utils::env_gate!("TAM_DBG_MAUDE_INTERRUPT") {
            eprintln!("[maude-interrupt] after {:?}", exchange.since.elapsed());
        }
        exchange.interrupted = true;
        let id = if held == 0 {
            state.waiters += 1;
            turn.reserved.store(state.waiters, Ordering::Release);
            state.waiters
        } else {
            held
        };
        self.child
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .invalidate();
        id
    }

    /// Run a command whose reply depends on the command alone, or return
    /// the reply an identical command got earlier in the session.  The
    /// per-call back-conversion still runs on every hit, so a hit is
    /// consumed exactly like a round-trip.  `bump` records the per-command
    /// stat on a real round-trip only; `MaudeStats` reaches no `--prove`
    /// output.
    ///
    /// The answer is tallied as Maude's, afresh or from the memo. A
    /// unification is tallied once by its entry point, which answers without
    /// Maude when the free unifier settles it; the other commands end here.
    fn execute_memo(
        &self,
        cmd: &[u8],
        variable_bound: u64,
        asked: Asked,
        bump: impl FnOnce(&mut MaudeStats),
    ) -> Result<Vec<u8>, MaudeError> {
        self.require_maude("Maude execution")?;
        cancellation::check()?;
        let cached = || self.caches.reply.lock().unwrap().get(cmd).cloned();
        let hit = match cached() {
            Some(reply) => Some(reply),
            None => {
                let mut inner = self.lock_inner()?;
                // Another job may have run the same command meanwhile.
                match cached() {
                    Some(reply) => Some(reply),
                    None => {
                        let reply = inner.execute(cmd, variable_bound)?;
                        bump(&mut inner.stats);
                        drop(inner);
                        self.caches
                            .stats
                            .reply_misses
                            .fetch_add(1, Ordering::Relaxed);
                        if asked == Asked::Unify {
                            trace_unify(TRACE_MAUDE);
                        } else {
                            self.caches.provenance.record(asked, Origin::Maude);
                        }
                        if self.intact() {
                            self.caches
                                .reply
                                .lock()
                                .unwrap()
                                .insert(cmd.to_vec(), reply.clone());
                        }
                        return Ok(reply);
                    }
                }
            }
        };
        self.caches.stats.reply_hits.fetch_add(1, Ordering::Relaxed);
        if asked == Asked::Unify {
            trace_unify(TRACE_MAUDE_CACHED);
        } else {
            self.caches.provenance.record_cached(asked, Origin::Maude);
        }
        Ok(hit.expect("a cached reply"))
    }

    /// Snapshot of the per-operation Maude call counters for this handle.
    pub fn stats(&self) -> MaudeStats {
        self.inner.lock().stats
    }

    /// Reduce a term to normal form modulo the theory.  Memoized via
    /// `SharedMaudeCaches::reduce`: `reduce` is a pure function of the
    /// input modulo the fixed-per-session Maude signature, and
    /// `has_non_normal_terms` (called on every search step) calls it
    /// repeatedly for the same subterms.  Cache locks are scoped to the
    /// single `get` / `insert` statement and never held across the IPC
    /// wait (lock-order invariant on `SharedMaudeCaches`).
    pub fn reduce(&self, t: &LNTerm) -> Result<LNTerm, MaudeError> {
        self.check_backend_status()?;
        cancellation::check()?;
        #[cfg(feature = "lean-unification")]
        if self.reference.reduce {
            let (result, origin) = self.proved_reduce(t)?;
            self.caches.provenance.record(Asked::Reduce, origin);
            return Ok(result);
        }
        // An identity fast path can only return a well-formed term in this
        // module. Native runs the Maude backend's front end on the term as
        // sent, and checks it where it would go to Maude.
        let canonical;
        let t = if self.backend == AlgebraBackend::ProvedOnly {
            match self.canonical_command_term(t, "normalization")? {
                Some(rebuilt) => {
                    canonical = rebuilt;
                    &canonical
                }
                None => t,
            }
        } else {
            t
        };
        let mut ctx = ConvCtx::new();
        let hit = self.caches.reduce.lock().unwrap().get(t).cloned();
        if let Some((cached, origin)) = hit {
            self.caches
                .stats
                .reduce_hits
                .fetch_add(1, Ordering::Relaxed);
            self.caches.provenance.record_cached(Asked::Reduce, origin);
            return Ok(cached);
        }
        let reply = {
            // Fast path: if the term contains NO reducible function
            // symbols anywhere, and the signature passes this path's
            // no-AC/C gate, `reduce` is the identity. Reduction applies
            // rewrite equations by matching; it does not narrow query
            // variables. Avoids the ~0.7ms Maude IPC round-trip on the
            // overwhelming majority of fact-term normalisations we
            // perform during subst_system.
            if self.reduce_by_symbol && !term_has_reducible_sym(t, &self.sig.reducible_fun_syms) {
                self.caches
                    .provenance
                    .record(Asked::Reduce, Origin::SharedRust);
                return Ok(t.clone());
            }
            // Native normal-form fast path for the cases the cheap check
            // above rejects (AC signatures, or terms containing reducible
            // symbols).  `nf_via_haskell` (norm.rs) ports HS `nf'`
            // (Norm.hs `nfViaHaskell`), which upstream asserts coincides
            // with `nfViaMaude t = (t ==) <$> norm t` (`_nfCompare'`,
            // Norm.hs) — `true` means no rewrite rule of this
            // signature fires anywhere in `t`, so Maude's `reduce` is the
            // identity on it.  Its st-rule arm uses the no-AC matcher,
            // complete only for Ac/C-free rule LHSes — hence the
            // structural gate (see `term_ac_c_free`).
            //
            // Returning `t.clone()` is byte-identical to the round-trip
            // because both sides of the comparison are f_app-canonical:
            // reduce inputs are rebuilt through the smart constructors (the
            // `Apply` instance for `VTerm` routes `FunSym::Ac`/`C` through
            // `f_app_ac`/`f_app_c`), and Maude replies are reparsed
            // through the SAME constructors (maude_parse.rs `build_app` →
            // `f_app_ac`/`f_app_c`; maude_types.rs `mterm_to_lnterm` →
            // `f_app`), so for a rewrite fixpoint the reparsed reply can
            // only be `t` itself — Maude's transient AC print order cannot
            // reach the result.  Mirrors the cheap fast path's
            // conventions: no reduce-cache insert, no `norm_count` /
            // cache-stat bump.
            if self.reduce_by_structure && crate::norm::nf_via_haskell(&self.sig, t) {
                // `TAM_RS_VERIFY_REDUCE_NF` oracle: ALSO run the real
                // Maude round-trip this fast path elides and panic if
                // Maude's answer differs from `t`.  Dead-cheap when
                // unset; nothing reaches stdout.
                if tamarin_utils::env_gate!("TAM_RS_VERIFY_REDUCE_NF") {
                    let mt = lterm_to_mterm_global(t, &mut ctx);
                    let mut cmd = b"reduce ".to_vec();
                    pp_mterm_into(&mt, &mut cmd);
                    cmd.extend_from_slice(b" .\n");
                    let reply = self.lock_inner()?.execute(&cmd, ctx.variable_bound())?;
                    let mt_back = maude_parse::parse_reduce_reply_with_sig(&reply, &self.sig)?;
                    let mut next = 0;
                    let maude_result = mterm_to_lnterm(&mt_back, &mut ctx, "z", &mut next);
                    if maude_result != *t {
                        panic!(
                            "TAM_RS_VERIFY_REDUCE_NF: nf_via_haskell certified \
                             a non-fixpoint as normal form — input {:?} but \
                             Maude reduced it to {:?}",
                            t, maude_result,
                        );
                    }
                }
                self.caches
                    .provenance
                    .record(Asked::Reduce, Origin::SharedRust);
                return Ok(t.clone());
            }
            // Proved-only normalizes through the proved exports alone: the two
            // shortcuts above are off for it. Native hands the term the Maude
            // backend would send to Maude to the same export.
            #[cfg(feature = "lean-unification")]
            if !self.backend.uses_maude() {
                // Maude rebuilds the term it is sent in its own canonical
                // form; the export is sent that form.
                let rebuilt;
                let sent = match self.backend {
                    AlgebraBackend::Native => {
                        match self.canonical_command_term(t, "normalization")? {
                            Some(canonical) => {
                                rebuilt = canonical;
                                &rebuilt
                            }
                            None => t,
                        }
                    }
                    _ => t,
                };
                // No lock is held across the search: a failed or cancelled
                // one returns here, before the memo.
                let (result, origin) = self.proved_reduce(sent)?;
                self.caches
                    .stats
                    .reduce_misses
                    .fetch_add(1, Ordering::Relaxed);
                if self.intact() {
                    self.caches
                        .reduce
                        .lock()
                        .unwrap()
                        .insert(t.clone(), (result.clone(), origin));
                }
                self.caches.provenance.record(Asked::Reduce, origin);
                return Ok(result);
            }
            self.require_maude("normalization")?;
            let mt = lterm_to_mterm_global(t, &mut ctx);
            let mut cmd = b"reduce ".to_vec();
            pp_mterm_into(&mt, &mut cmd);
            cmd.extend_from_slice(b" .\n");
            let mut inner = self.lock_inner()?;
            let reply = inner.execute(&cmd, ctx.variable_bound())?;
            inner.stats.norm_count += 1;
            reply
        };
        let mt_back = maude_parse::parse_reduce_reply_with_sig(&reply, &self.sig)?;
        let mut next = 0;
        let result = mterm_to_lnterm(&mt_back, &mut ctx, "z", &mut next);
        self.caches
            .stats
            .reduce_misses
            .fetch_add(1, Ordering::Relaxed);
        if self.intact() {
            self.caches
                .reduce
                .lock()
                .unwrap()
                .insert(t.clone(), (result.clone(), Origin::Maude));
        }
        self.caches.provenance.record(Asked::Reduce, Origin::Maude);
        Ok(result)
    }

    /// Whether `t` is in normal form, decided by the proved normalizer alone:
    /// `t` is normal exactly when the reply on its canonical form is that
    /// form, which is the equality of the two modulo AC and C.
    ///
    /// On a table the certifier accepted the reply is the unique normal form
    /// (`theoryReduce_certified`), so a different reply refutes normality
    /// and an equal one proves it. On any other table the reply is an
    /// irreducible reduct of `t` along one rewrite path
    /// (`theoryPathReduce_correct`): an equal reply still proves `t` normal;
    /// a different one is a rewrite of `t`, which refutes normality as long
    /// as rewriting a normal term only rearranges it modulo AC and C, and
    /// under the author's premise that the equations are convergent. A
    /// refusal of either export is an error, never a verdict.
    ///
    /// No Rust shortcut answers first, not even for a variable. Verdicts are
    /// memoised per term for the session.
    pub fn is_normal_form(&self, t: &LNTerm) -> Result<bool, MaudeError> {
        self.check_backend_status()?;
        cancellation::check()?;
        let stats = &self.caches.stats;
        stats.normal_asked.fetch_add(1, Ordering::Relaxed);
        if let Some(&hit) = self.caches.normal_forms.lock().unwrap().get(t) {
            stats.normal_memo_hits.fetch_add(1, Ordering::Relaxed);
            return Ok(hit);
        }
        let start = std::time::Instant::now();
        let normal = self.proved_normal_form(t)?;
        if !normal {
            stats.normal_refuted.fetch_add(1, Ordering::Relaxed);
        }
        stats
            .normal_nanos
            .fetch_add(start.elapsed().as_nanos() as u64, Ordering::Relaxed);
        if self.intact() {
            self.caches
                .normal_forms
                .lock()
                .unwrap()
                .insert(t.clone(), normal);
        }
        Ok(normal)
    }

    /// [`Self::is_normal_form`] without the memo.
    #[cfg(feature = "lean-unification")]
    fn proved_normal_form(&self, t: &LNTerm) -> Result<bool, MaudeError> {
        use crate::lean_unification::Normality;
        let canonical = self.canonical_command_term(t, "normalization")?;
        let sent = canonical.as_ref().unwrap_or(t);
        let Some(table) = self.reduction_table()? else {
            return Err(self.unsupported_native_operation("normalization"));
        };
        let follow_path = self.theory_fallback || self.reference.reduce;
        let (verdict, cached) = table
            .normal(sent, follow_path, self.reference.search_work)
            .map_err(|error| self.lean_error(error))?;
        let (normal, origin) = match verdict {
            Normality::Certified(normal) => (normal, Origin::Proved),
            Normality::Path(normal) => (normal, Origin::Assumed),
            Normality::Unsupported => {
                return Err(self.unsupported_native_operation("normalization"))
            }
            Normality::Undecided => {
                return Err(self.unsupported_native_operation(UNCERTIFIED_TABLE))
            }
        };
        if cached {
            self.caches.provenance.record_cached(Asked::Reduce, origin);
        } else {
            self.caches.provenance.record(Asked::Reduce, origin);
        }
        Ok(normal)
    }

    #[cfg(not(feature = "lean-unification"))]
    fn proved_normal_form(&self, _: &LNTerm) -> Result<bool, MaudeError> {
        Err(self.unsupported_native_operation("normalization"))
    }

    /// The session's rewrite table in wire form with the certifier's verdict,
    /// built on first use. `None` when the module's rules cannot be encoded.
    #[cfg(feature = "lean-unification")]
    fn reduction_table(
        &self,
    ) -> Result<Option<Arc<crate::lean_unification::ReductionTable>>, MaudeError> {
        let mut slot = self.caches.reduction_table.lock().unwrap();
        match &*slot {
            Some(table) => Ok(table.clone()),
            None => {
                // A cancelled or failed build is not stored.
                let built = match self.native_theory() {
                    Some(theory) => crate::lean_unification::ReductionTable::new(theory, &self.sig)
                        .map_err(|error| self.lean_error(error))?
                        .map(Arc::new),
                    None => None,
                };
                if self.intact() {
                    *slot = Some(built.clone());
                }
                Ok(built)
            }
        }
    }

    /// Normalize through one proved export.
    ///
    /// A table the certifier accepted is terminating and confluent, so the
    /// single rewrite path of the certified export ends in the unique normal
    /// form. For any other table a session started for a Tamarin theory
    /// follows one rewrite path: the export proves that its answer is an
    /// irreducible reduct of the term with the sorts of the term, and that
    /// this reduct is the normal form is the author's premise that the
    /// equations are convergent, as it is for Maude. Such an answer is
    /// recorded as assumed; a raw session reports the uncertified table
    /// instead.
    #[cfg(feature = "lean-unification")]
    fn proved_reduce(&self, t: &LNTerm) -> Result<(LNTerm, Origin), MaudeError> {
        use crate::lean_unification::Reduced;
        let Some(table) = self.reduction_table()? else {
            return Err(self.unsupported_native_operation("normalization"));
        };
        let follow_path = self.theory_fallback || self.reference.reduce;
        match table
            .reduce(t, follow_path, self.reference.search_work)
            .map_err(|error| self.lean_error(error))?
        {
            Reduced::Certified(result) => Ok((result, Origin::Proved)),
            Reduced::Path(result) => Ok((result, Origin::Assumed)),
            Reduced::Unsupported => Err(self.unsupported_native_operation("normalization")),
            Reduced::Undecided => Err(self.unsupported_native_operation(UNCERTIFIED_TABLE)),
        }
    }

    /// Submit a family proposed for `query`, by a Rust solver or by the
    /// folding export, to the Lean certificate checker, and return the
    /// origin the answer counts under and whether the verdict came from the
    /// session memo.
    ///
    /// An accepted family is a complete set of variants of the query on a
    /// canonical table (`theoryVariantCheck_certified`). The
    /// certifier establishes that premise for a table it accepted, and the
    /// answer is then proved; for any other table the premise is the theory
    /// author's, and the answer is assumed. No other family is used: the
    /// error names the checker's reason and member for a rejected family, or
    /// reports that the checker ran out of budget or did not decide, and
    /// fails the session.
    #[cfg(feature = "lean-unification")]
    fn checked_family(
        &self,
        query: &LNTerm,
        family: &[Vec<(crate::lterm::LVar, LNTerm)>],
    ) -> Result<(Origin, bool), MaudeError> {
        match self.check_family(query, family)? {
            Ok(accepted) => Ok(accepted),
            Err(refused) => Err(self.caches.fail(|| {
                NativeFailure::Runtime(format!(
                    "{refused}; query {query}, family of {} members",
                    family.len()
                ))
            })),
        }
    }

    /// The checker's verdict on a family proposed for `query`
    /// ([`Self::checked_family`]): the origin of an accepted family and
    /// whether the verdict came from the session memo, or why the family was
    /// not accepted. Only a failure to run the checker is an error here.
    #[cfg(feature = "lean-unification")]
    fn check_family(
        &self,
        query: &LNTerm,
        family: &[Vec<(crate::lterm::LVar, LNTerm)>],
    ) -> Result<Result<(Origin, bool), crate::lean_unification::Error>, MaudeError> {
        use crate::lean_unification::{Error, FamilyCheck};
        let work = self.reference.variant_check_work;
        let key = (query.clone(), family.to_vec());
        if let Some(origin) = self.caches.variant_checks.lock().unwrap().get(&key) {
            return Ok(Ok((*origin, true)));
        }
        let Some(table) = self.reduction_table()? else {
            return Err(self.unsupported_native_operation("variant generation"));
        };
        let trace = tamarin_utils::env_gate!("TAM_DBG_VARIANT_CHECK");
        if trace {
            // What the check would spend without a bound.
            let charge = table
                .variant_check_charge(query, family)
                .map_err(|error| self.lean_error(error))?;
            eprintln!(
                "[variant check] {} members, charge {}, work bound {work}, query {query}",
                family.len(),
                charge.map_or("unknown".to_owned(), |charge| charge.to_string()),
            );
        }
        let start = std::time::Instant::now();
        let verdict = table
            .check_variants(
                query,
                family,
                VARIANT_CHECK_DEPTH,
                work,
                self.reference.variant_check_search,
            )
            .map_err(|error| self.lean_error(error))?;
        if trace {
            eprintln!(
                "[variant check] {verdict:?} after {} ms",
                start.elapsed().as_millis()
            );
        }
        let refused = match verdict {
            FamilyCheck::Accepted => {
                let origin = if table.certified() {
                    Origin::Proved
                } else {
                    Origin::Assumed
                };
                if self.intact() {
                    self.caches
                        .variant_checks
                        .lock()
                        .unwrap()
                        .insert(key, origin);
                }
                return Ok(Ok((origin, false)));
            }
            FamilyCheck::Rejected { reason, member } => Error::RejectedVariants { reason, member },
            FamilyCheck::OutOfBudget => Error::VariantCheckBudget {
                depth: VARIANT_CHECK_DEPTH,
                work,
            },
            FamilyCheck::Undecided => Error::UncertifiedVariants,
        };
        Ok(Err(refused))
    }

    /// Whether *any* unifier of `eqs` exists modulo the signature's AC/C
    /// attributes. Ordinary `unify` ignores the signature's rewrite equations.
    ///
    /// Proved-only answers from the proved existence export and the memos
    /// ([`Self::proved_unifiable`]); it lists no family. The Maude
    /// backend first tries the syntactic checks and, on a module without
    /// AC/C operators, the local free unifier; any other query goes to Maude
    /// and is memoised via `SharedMaudeCaches::unifiable`, which is safe
    /// because the result is a context-free boolean (no witness LVars leak
    /// across calls).
    pub fn unifiable(&self, eqs: &[Equal<LNTerm>]) -> Result<bool, MaudeError> {
        self.check_backend_status()?;
        #[cfg(feature = "lean-unification")]
        if self.backend == AlgebraBackend::ProvedOnly {
            return self.proved_unifiable(eqs);
        }
        let tally = |origin| self.caches.provenance.record(Asked::Unify, origin);
        if eqs.is_empty() || eqs.iter().all(|eq| eq.lhs == eq.rhs) {
            tally(Origin::SharedRust);
            return Ok(true);
        }
        if self.is_ac_free() {
            let local = crate::unification::unify_lnterm_no_ac(eqs.to_vec());
            tally(Origin::SharedRust);
            return Ok(local.is_ok());
        }
        let hash = EqsKey::hash_of(eqs, false);
        // Cache locks below are scoped to the single `get` / `insert`
        // statement and released before any Maude IPC (lock-order
        // invariant on `SharedMaudeCaches`).
        cancellation::check()?;
        let hit = (self.caches.unifiable.lock().unwrap())
            .get(hash, |k| k.is(eqs, false))
            .copied();
        if let Some((hit, origin)) = hit {
            self.caches
                .stats
                .unifiable_hits
                .fetch_add(1, Ordering::Relaxed);
            self.caches.provenance.record_cached(Asked::Unify, origin);
            return Ok(hit);
        }
        // `unify` tallies its own answer.
        let answer = !self.unify(eqs)?.is_empty();
        let origin = last_unify_origin();
        self.caches
            .stats
            .unifiable_misses
            .fetch_add(1, Ordering::Relaxed);
        if self.intact() {
            self.caches.unifiable.lock().unwrap().insert(
                hash,
                EqsKey::with_hash(hash, eqs, false),
                (answer, origin),
            );
        }
        Ok(answer)
    }

    /// Conservative gate for the local Robinson unifiability fast path:
    /// no AC/C operators and an empty `st_rules` set. The latter is an
    /// existing routing restriction, not a requirement of ordinary Maude
    /// unification. `unify in MSG` ignores equations, including those marked
    /// `[variant]`; `variant unify` is the distinct command that uses them
    /// (Maude manual §13.3 and §14.9). This bridge emits ordinary `unify`.
    /// Reconsidering the extra gate requires separate compatibility checks.
    fn is_ac_free(&self) -> bool {
        self.sig.has_no_ac_operators() && self.sig.st_rules.is_empty()
    }

    /// Unify a list of equations modulo the signature's AC/C attributes,
    /// returning one substitution per unifier. This does not perform
    /// unification modulo rewrite equations or variant narrowing.
    ///
    /// Witness numbering is HS-faithful and COUNTER-NEUTRAL: HS's
    /// `unifyViaMaude` (Term/Maude/Process.hs) numbers each reply's
    /// fresh witnesses in a pure per-call scope seeded at
    /// `avoid (M.elems bindings)` — the query's own exported vars — via
    /// `evalFreshAvoiding` (Term/Maude/Types.hs), reading and
    /// writing NO global fresh state.  This method therefore takes NO
    /// `avoid` parameter (there is no HS analogue): the session counter is
    /// never touched by a unify call, and the returned `SubstVFresh`
    /// witnesses are α-scoped per subst.  Collision safety at the eq-store
    /// call sites comes structurally from HS `applyBound`'s
    /// `renameAvoiding` pre-step (EquationStore.hs), mirrored in
    /// `apply_eq_store`'s rhs uniform-shift rename — NOT from inflating the
    /// witness idxs.
    pub fn unify(
        &self,
        eqs: &[Equal<LNTerm>],
    ) -> Result<Vec<Vec<(crate::lterm::LVar, LNTerm)>>, MaudeError> {
        #[cfg(feature = "lean-unification")]
        if self.backend == AlgebraBackend::ProvedOnly {
            let answers = self.proved_unify(eqs)?;
            trace_unifiers(eqs, &answers);
            return Ok(answers);
        }
        // Native keeps every answer under the request as sent, as
        // proved-only does: the answer of the Maude backend's code is a
        // function of the request alone.
        #[cfg(feature = "lean-unification")]
        let hash = (self.backend == AlgebraBackend::Native).then(|| EqsKey::hash_of(eqs, false));
        #[cfg(feature = "lean-unification")]
        if let Some(hash) = hash {
            cancellation::check()?;
            let memo = self.caches.proved_unify.lock().unwrap();
            if let Some((answers, origin)) = memo.answers.get(hash, |k| k.is(eqs, false)).cloned() {
                drop(memo);
                self.caches.provenance.record_cached(Asked::Unify, origin);
                LAST_UNIFY_ORIGIN.set(match origin {
                    Origin::NativeRust => TRACE_NATIVE_CACHED,
                    _ => 0,
                });
                trace_unifiers(eqs, &answers);
                return Ok(answers);
            }
        }
        UNIFY_TRACE.set(0);
        let answers = self.unify_with_maude(eqs)?;
        trace_unifiers(eqs, &answers);
        // Maude settled the request if it was consulted, else the free
        // unifier that precedes it. On native the proved unifier answered
        // the delayed equations in Maude's place, and Rust composed its
        // answer with the free unifier's.
        let trace = UNIFY_TRACE.get();
        let provenance = &self.caches.provenance;
        if trace & TRACE_MAUDE_CACHED != 0 {
            provenance.record_cached(Asked::Unify, Origin::Maude);
        } else if trace & TRACE_MAUDE != 0 {
            provenance.record(Asked::Unify, Origin::Maude);
        } else if trace & TRACE_NATIVE_CACHED != 0 {
            provenance.record_cached(Asked::Unify, Origin::NativeRust);
        } else if trace & TRACE_NATIVE != 0 {
            provenance.record(Asked::Unify, Origin::NativeRust);
        } else {
            provenance.record(Asked::Unify, Origin::SharedRust);
        }
        LAST_UNIFY_ORIGIN.set(trace);
        #[cfg(feature = "lean-unification")]
        if let Some(hash) = hash
            && self.intact()
        {
            let origin = last_unify_origin();
            let mut memo = self.caches.proved_unify.lock().unwrap();
            memo.insert(EqsKey::with_hash(hash, eqs, false), &answers, origin);
        }
        Ok(answers)
    }

    /// Proved-only's answer to the equation store's unification request
    /// `eqs`, in the form in which the store keeps an answer: `None` where
    /// `eqs` has no unifier, else a free unifier, the equations it leaves and
    /// their unifiers, whose compositions with the free unifier (as the Maude
    /// backend composes them, `composeVFresh`) are the answer.
    ///
    /// The answer rests on the proved total unifier's family for the whole
    /// request. The store's free unifier (`unify_lnterm_factored`) only
    /// proposes the split, and the handle answers the equations it leaves
    /// ([`Self::unify`]). The split is used where its compositions are the
    /// proved family member for member, or where the unify check accepts
    /// them as a family of unifiers of `eqs` (as [`Self::certified_unifiers`]
    /// accepts native's family, which is these compositions wherever the
    /// two free unifiers agree); with it the store keeps what it keeps on
    /// the Maude backend. Otherwise, and under
    /// `TAM_RS_NATIVE_REFERENCE=unify`, the split has an empty free unifier
    /// and the proved family as the unifiers of all of `eqs`. So the free
    /// unifier decides nothing: not that there is no unifier, not the most
    /// general unifier, not the split. The answers are kept by the equations
    /// as sent.
    pub fn certified_unify_split(
        &self,
        eqs: &[Equal<LNTerm>],
    ) -> Result<Option<UnifySplit>, MaudeError> {
        #[cfg(feature = "lean-unification")]
        {
            self.proved_unify_split(eqs)
        }
        #[cfg(not(feature = "lean-unification"))]
        {
            let _ = eqs;
            Err(self.unsupported_native_operation("AC/C unification"))
        }
    }

    /// [`Self::certified_unify_split`] in a build with the proved exports.
    #[cfg(feature = "lean-unification")]
    fn proved_unify_split(&self, eqs: &[Equal<LNTerm>]) -> Result<Option<UnifySplit>, MaudeError> {
        self.check_backend_status()?;
        cancellation::check()?;
        let stats = &self.caches.stats.store_split;
        let started = std::time::Instant::now();
        let key = EqsKey::new(eqs);
        let hit = self
            .caches
            .store_splits
            .lock()
            .unwrap()
            .splits
            .get(&key)
            .cloned();
        if let Some(split) = hit {
            // The answer of the whole request, from a memo.
            let origin = if crate::lean_unification::is_single_export(eqs) {
                Origin::Proved
            } else {
                Origin::NativeRust
            };
            self.caches.provenance.record_cached(Asked::Unify, origin);
            let split = split.map(|split| UnifySplit::clone(&split));
            stats.memo.fetch_add(1, Ordering::Relaxed);
            stats
                .nanos_memo
                .fetch_add(started.elapsed().as_nanos() as u64, Ordering::Relaxed);
            return Ok(split);
        }
        let split = self.fresh_unify_split(eqs)?;
        if self.intact() {
            let kept = split.clone().map(Arc::new);
            self.caches.store_splits.lock().unwrap().insert(key, kept);
        }
        Ok(split)
    }

    /// [`Self::certified_unify_split`] on a miss of its memo.
    ///
    /// The split is proposed first ([`Self::free_split`]). Where native lists
    /// unifiers for the equations the free unifier leaves, the proved family
    /// comes with the unify check's verdict on their compositions from one
    /// run of the total unifier ([`Self::proved_family_checking`]), so a
    /// split whose compositions are not that family member for member is
    /// checked without running the unifier again.
    #[cfg(feature = "lean-unification")]
    fn fresh_unify_split(&self, eqs: &[Equal<LNTerm>]) -> Result<Option<UnifySplit>, MaudeError> {
        let stats = &self.caches.stats.store_split;
        let add = |n: &AtomicU64, since: std::time::Instant| {
            n.fetch_add(since.elapsed().as_nanos() as u64, Ordering::Relaxed);
        };
        let started = std::time::Instant::now();
        let proposed = proposing(|| self.free_split(eqs));
        add(&stats.nanos_split, started);
        if let Err(MaudeError::Cancelled) = proposed {
            return Err(MaudeError::Cancelled);
        }
        // The proved unifier's own family: where native's family differs
        // from it, the split's compositions are that family (it is how
        // native composes), and they go to the unify check instead.
        let check = match &proposed {
            Ok(Some(FreeSplit {
                native: Some((_, composed)),
                ..
            })) if !composed.is_empty() => Some(composed),
            _ => None,
        };
        let started = std::time::Instant::now();
        let (whole, _, verdict) = self.proved_family_checking(eqs, false, check)?;
        add(&stats.nanos_whole, started);
        if whole.is_empty() {
            stats.none.fetch_add(1, Ordering::Relaxed);
            return Ok(None);
        }
        let started = std::time::Instant::now();
        let split = proposed.and_then(|proposed| match proposed {
            Some(proposed) => {
                proposing(|| self.proposed_unify_split(eqs, &whole, proposed, verdict))
            }
            None => Ok(None),
        });
        add(&stats.nanos_split, started);
        let split = match split {
            Ok(split) => split,
            Err(MaudeError::Cancelled) => return Err(MaudeError::Cancelled),
            // The proved family is in hand: an error of the split leaves it
            // the answer.
            Err(error) => {
                stats.failed.fetch_add(1, Ordering::Relaxed);
                if tamarin_utils::env_gate!("TAM_DBG_STORE_UNIFY") {
                    eprintln!(
                        "[STORE_UNIFY] the split of {} failed: {error}",
                        unify_request_text(eqs)
                    );
                }
                None
            }
        };
        Ok(Some(match split {
            Some(split) => split,
            None => {
                stats.whole.fetch_add(1, Ordering::Relaxed);
                UnifySplit {
                    free: crate::subst::Subst::empty(),
                    residual: eqs.to_vec(),
                    unifiers: whole,
                }
            }
        }))
    }

    /// The split of `eqs` the store's free unifier proposes: its unifier,
    /// the equations it leaves, and where it leaves some, the family native
    /// lists for them ([`Self::native_unifiers`]) with that family's
    /// compositions with the free unifier. `None` where it proposes no
    /// split: under `TAM_RS_NATIVE_REFERENCE=unify`, where it fails, and
    /// where `eqs` has an open natural sum the free unifier cannot sort
    /// ([`has_kind_sum`]), as the Maude backend does not ask it. An error is
    /// the caller's to absorb ([`Self::fresh_unify_split`]).
    #[cfg(feature = "lean-unification")]
    fn free_split(&self, eqs: &[Equal<LNTerm>]) -> Result<Option<FreeSplit>, MaudeError> {
        if self.reference.unify || has_kind_sum(&self.sig, eqs) {
            return Ok(None);
        }
        let Some((free, residual)) = crate::unification::unify_lnterm_factored(eqs.to_vec()) else {
            return Ok(None);
        };
        let mut native = None;
        if !residual.is_empty() {
            #[cfg(test)]
            if let Some(SplitFault::Residual(error)) = self.reference.split_fault {
                return Err(self.lean_error(error));
            }
            if let Some(theory) = self.native_theory()
                && let Some(family) = self.native_unifiers(theory, &residual)?
            {
                let composed = compose_residual_arms(family.clone(), &free);
                native = Some((family, composed));
            }
        }
        Ok(Some(FreeSplit {
            free,
            residual,
            native,
        }))
    }

    /// The split `proposed` of `eqs`, with unifiers of the equations it
    /// leaves (the family native lists for them, else the handle's), where
    /// its compositions are `whole`, the proved unifier's nonempty family
    /// for `eqs`, or the unify check accepts them as a family of unifiers of
    /// `eqs`. `verdict` is the check's verdict on native's compositions from
    /// the run of the total unifier that listed `whole`, where it ran there.
    /// An error is the caller's to absorb ([`Self::fresh_unify_split`]).
    #[cfg(feature = "lean-unification")]
    fn proposed_unify_split(
        &self,
        eqs: &[Equal<LNTerm>],
        whole: &crate::lean_unification::Substitutions,
        proposed: FreeSplit,
        verdict: Option<bool>,
    ) -> Result<Option<UnifySplit>, MaudeError> {
        let FreeSplit {
            free,
            residual,
            native,
        } = proposed;
        let (unifiers, composed) = if residual.is_empty() {
            (Vec::new(), vec![free_composition(&free)])
        } else {
            // The family native lists for the equations left is proposed
            // first. Proved-only's own answer to them is that family wherever
            // the unify check accepts it, so with it the split composes as it
            // would with that answer; where its compositions are `whole`, or
            // the check accepts them for `eqs`, the split stands for the
            // proved family, and the equations left need not be unified and
            // checked on their own.
            if let Some((native, composed)) = native {
                let stats = &self.caches.stats.store_split;
                let counter = if composed == *whole {
                    Some(&stats.equal)
                } else if self.split_accepted(eqs, &composed, whole, verdict)? {
                    Some(&stats.checked)
                } else {
                    None
                };
                if let Some(counter) = counter {
                    counter.fetch_add(1, Ordering::Relaxed);
                    stats.proposed.fetch_add(1, Ordering::Relaxed);
                    return Ok(Some(UnifySplit {
                        free,
                        residual,
                        unifiers: native,
                    }));
                }
            }
            let unifiers = self.unify(&residual)?;
            let composed = compose_residual_arms(unifiers.clone(), &free);
            (unifiers, composed)
        };
        let stats = &self.caches.stats.store_split;
        if composed == *whole {
            stats.equal.fetch_add(1, Ordering::Relaxed);
        } else if self.split_accepted(eqs, &composed, whole, None)? {
            stats.checked.fetch_add(1, Ordering::Relaxed);
        } else {
            if tamarin_utils::env_gate!("TAM_DBG_STORE_UNIFY") {
                eprintln!(
                    "[STORE_UNIFY] the split of {} composes to {composed:?}, not {whole:?}",
                    unify_request_text(eqs)
                );
            }
            return Ok(None);
        }
        Ok(Some(UnifySplit {
            free,
            residual,
            unifiers,
        }))
    }

    /// Whether the unify check accepts `composed` as a complete family of
    /// unifiers of `eqs`: `verdict`, its verdict from the run of the total
    /// unifier that listed `whole` ([`Self::proved_family_checking`]),
    /// where it ran there, else the check asked now, with the proved
    /// unifier's family `whole` as its hints.
    ///
    /// `composed` is what the store's answer means. The store applies the
    /// free unifier `free` literally and keeps each unifier `u` of the
    /// residual as a fresh substitution; the composition `composeVFresh u
    /// free` read as a fresh substitution (as the check's rows are written)
    /// is `u` after `free` with every variable of `free`'s range that `u`
    /// leaves unbound renamed to a fresh one, which the composition also
    /// binds that variable to. The two are instances of each other by that
    /// renaming, so they have the same instances, and the family of
    /// compositions is a complete set of unifiers exactly when the store's
    /// answer is. Dropping a renaming from `u` first (`removeRenamings`)
    /// changes no instance either.
    #[cfg(feature = "lean-unification")]
    fn split_accepted(
        &self,
        eqs: &[Equal<LNTerm>],
        composed: &crate::lean_unification::Substitutions,
        whole: &crate::lean_unification::Substitutions,
        verdict: Option<bool>,
    ) -> Result<bool, MaudeError> {
        use crate::lean_unification::{unpack_conjunction, Conjunction, Error, UnifyCheck};
        let checked = match verdict {
            Some(accepted) => Ok(accepted),
            None => {
                let Some(theory) = self.native_theory() else {
                    return Ok(false);
                };
                let rows = match unpack_conjunction(theory, eqs).map_err(|e| self.lean_error(e))? {
                    Conjunction::Rows(rows) => rows,
                    Conjunction::Clash | Conjunction::Unsupported => return Ok(false),
                };
                self.check_unifiers(theory, &rows, composed, whole)
                    .map(|checked| {
                        matches!(
                            checked,
                            Ok((proposal, UnifyCheck::Accepted, _)) if proposal.family() == composed
                        )
                    })
            }
        };
        #[cfg(test)]
        let checked = match self.reference.split_fault {
            Some(SplitFault::Check(error)) => Err(error),
            _ => checked,
        };
        match checked {
            Ok(accepted) => Ok(accepted),
            Err(Error::SearchBudget { .. }) => Ok(false),
            Err(error) => Err(self.lean_error(error)),
        }
    }

    /// Unify through the proved exports alone: the only unifier of a
    /// proved-only session. The existence question has its own export
    /// ([`Self::proved_unifiable`]) and reads this method's memo.
    ///
    /// The total export answers a conjunction of algebraic terms with a
    /// complete family of unifiers modulo the module's C and AC attributes,
    /// and one theorem covers that whole command. Tuple wrappers are not
    /// algebraic terms: a request that carries them is first unpacked by a
    /// separate kernel into such a conjunction, or into a clash of shapes.
    /// Rust composes those two steps, so that answer counts as native Rust.
    ///
    /// The answer is the unifier's reply read through the tables of the
    /// naming export of the algebra library. That export names every
    /// witness, and nothing here renames one: by default a witness is called
    /// `x` and numbered above the query, and for a family that is the
    /// composition the Maude backend builds the export is asked for that
    /// backend's names ([`spelling_as_maude`]), which it takes only where
    /// they rename each arm injectively and away from the query.
    ///
    /// There are two memos. The replies of the exports are kept by the words
    /// of their requests, as the words they returned: a request of the
    /// unifier has the same words as one that differs only in the names of
    /// its variables, and a repeat reads the stored reply through tables for
    /// its own names. The answers are kept under the equations as sent, for
    /// the exact repeats that make up most requests.
    #[cfg(feature = "lean-unification")]
    fn proved_unify(
        &self,
        eqs: &[Equal<LNTerm>],
    ) -> Result<crate::lean_unification::Substitutions, MaudeError> {
        self.check_backend_status()?;
        cancellation::check()?;
        let hash = EqsKey::hash_of(eqs, false);
        let hit = (self.caches.proved_unify.lock().unwrap())
            .answers
            .get(hash, |k| k.is(eqs, false))
            .cloned();
        let provenance = &self.caches.provenance;
        if let Some((answers, origin)) = hit {
            provenance.record_cached(Asked::Unify, origin);
            return Ok(answers);
        }
        let (answers, origin) = self.proved_family(eqs, !self.reference.unify)?;
        if self.intact() {
            self.caches.proved_unify.lock().unwrap().insert(
                EqsKey::with_hash(hash, eqs, false),
                &answers,
                origin,
            );
        }
        Ok(answers)
    }

    /// The answer of [`Self::proved_unify`] on a miss of its memo of
    /// answers, counted, with the origin it counts under: the proved
    /// unifier's family, or with `certify` native's family where the unify
    /// check certifies it ([`Self::certified_unifiers`]).
    #[cfg(feature = "lean-unification")]
    fn proved_family(
        &self,
        eqs: &[Equal<LNTerm>],
        certify: bool,
    ) -> Result<(crate::lean_unification::Substitutions, Origin), MaudeError> {
        let (answers, origin, _) = self.proved_family_checking(eqs, certify, None)?;
        Ok((answers, origin))
    }

    /// [`Self::proved_family`], and with `check` a family the caller proposes
    /// for `eqs`, the unify check's verdict on it from the same run of the
    /// total unifier ([`Self::unify_checked`]): whether it accepted `check`.
    /// The verdict is `None` where the check did not run with the unifier.
    #[cfg(feature = "lean-unification")]
    fn proved_family_checking(
        &self,
        eqs: &[Equal<LNTerm>],
        certify: bool,
        check: Option<&crate::lean_unification::Substitutions>,
    ) -> Result<(crate::lean_unification::Substitutions, Origin, Option<bool>), MaudeError> {
        use crate::lean_unification::{unpack_conjunction, Conjunction};
        let mut verdict = None;
        let provenance = &self.caches.provenance;
        let origin = if crate::lean_unification::is_single_export(eqs) {
            Origin::Proved
        } else {
            Origin::NativeRust
        };
        let unsupported = || self.unsupported_native_operation("AC/C unification");
        let Some(theory) = self.native_theory() else {
            return Err(unsupported());
        };
        let mut stored = false;
        let answers = match unpack_conjunction(theory, eqs).map_err(|e| self.lean_error(e))? {
            Conjunction::Clash => Vec::new(),
            Conjunction::Unsupported => return Err(unsupported()),
            Conjunction::Rows(rows) => {
                let checked = match check {
                    Some(check) => self.unify_checked(theory, &rows, check)?,
                    None => None,
                };
                let family = match checked {
                    Some((family, accepted, reused)) => {
                        verdict = accepted;
                        stored = reused;
                        family
                    }
                    None => {
                        let (family, reused) = crate::lean_unification::total_unify(
                            theory,
                            &rows,
                            self.shared_replies(),
                            self.reference.search_work,
                        )
                        .map_err(|e| self.lean_error(e))?;
                        stored = reused;
                        family.ok_or_else(unsupported)?
                    }
                };
                // For a request the Maude backend's free unifier solves
                // alone, the algebra library proposes the names that
                // backend composes itself.
                let free = solved_by_free_unifier(eqs);
                debug_assert!(
                    !free || factor_unification(&self.sig, eqs).is_none_or(|(_, r)| r.is_empty()),
                    "the free unifier leaves an AC or C equation of {eqs:?}",
                );
                let own = if free {
                    let own = family
                        .self_named(self.shared_replies())
                        .map_err(|e| self.lean_error(e))?;
                    let counter = match own {
                        Some(_) => &self.caches.stats.lean_unify_self_named,
                        None => &self.caches.stats.lean_unify_self_declined,
                    };
                    counter.fetch_add(1, Ordering::Relaxed);
                    own
                } else {
                    None
                };
                let proved = match own {
                    Some(mut own) => {
                        // The Maude backend lists a unifier in the order of
                        // its variables.
                        for arm in &mut own {
                            arm.sort_unstable_by_key(|(v, _)| *v);
                        }
                        #[cfg(debug_assertions)]
                        {
                            let proposed = self.spelled_as_maude(eqs, &family)?;
                            debug_assert_eq!(
                                own, proposed,
                                "the names the algebra library chose for {eqs:?} are not the \
                                 names proposed from the free unifier",
                            );
                        }
                        own
                    }
                    None => {
                        let spelled = &self.caches.stats.lean_unify_spelled;
                        spelled.fetch_add(1, Ordering::Relaxed);
                        self.spelled_as_maude(eqs, &family)?
                    }
                };
                // An empty family is proved to say that no unifier exists, so
                // no other family can be accepted in its place.
                if !certify || proved.is_empty() {
                    proved
                } else {
                    self.certified_unifiers(theory, eqs, &rows, proved)?
                }
            }
        };
        if stored {
            provenance.record_cached(Asked::Unify, origin);
        } else {
            self.bump_stats(|stats| stats.lean_unify_count += 1);
            self.caches.stats.lean_unify.fetch_add(1, Ordering::Relaxed);
            provenance.record(Asked::Unify, origin);
        }
        Ok((answers, origin, verdict))
    }

    /// The total unifier's family for `request`, a conjunction of algebraic
    /// terms, with the unify check's verdict on `family`, a family proposed
    /// for it, from one run of the unifier (the contract export
    /// `tamarin_theory_unify_checked`, whose reply is the replies of
    /// `tamarin_theory_unify_check` and `tamarin_theory_unify`:
    /// `theoryUnifyChecked_eq`), and whether the unifier's reply was stored.
    /// The verdict is whether the check accepted the rows sent, which read
    /// back to `family`. It is `None` where the reply was stored, so the
    /// unifier did not run. `None` where `family` cannot be written for the
    /// check, has more rows than it takes, or the call runs out of the
    /// check's work bound ([`Self::unify_check_work`]): the unifier then
    /// answers alone.
    #[cfg(feature = "lean-unification")]
    fn unify_checked(
        &self,
        theory: &Arc<crate::lean_unification::Theory>,
        request: &[Equal<LNTerm>],
        family: &crate::lean_unification::Substitutions,
    ) -> Result<Option<(crate::lean_unification::Unifiers, Option<bool>, bool)>, MaudeError> {
        use crate::lean_unification::{Error, UnifyCheck};
        let Some(proposal) = crate::lean_unification::propose_unifiers(theory, request, family)
            .map_err(|e| self.lean_error(e))?
        else {
            return Ok(None);
        };
        if proposal.row_count() > crate::lean_unification::UNIFY_CHECK_ROWS {
            return Ok(None);
        }
        match proposal.unify_checked(self.shared_replies(), self.unify_check_work()) {
            Ok((unifiers, verdict, reused)) => {
                let accepted = verdict
                    .map(|verdict| verdict == UnifyCheck::Accepted && proposal.family() == family);
                Ok(Some((unifiers, accepted, reused)))
            }
            Err(Error::SearchBudget { .. }) => Ok(None),
            Err(error) => Err(self.lean_error(error)),
        }
    }

    /// The family read through the tables of the naming export for the
    /// names [`spelling_as_maude`] proposes, where it proposes names and the
    /// family read through them is the answer it expects; otherwise read
    /// with the export's own names.
    #[cfg(feature = "lean-unification")]
    fn spelled_as_maude(
        &self,
        eqs: &[Equal<LNTerm>],
        family: &crate::lean_unification::Unifiers,
    ) -> Result<crate::lean_unification::Substitutions, MaudeError> {
        // The names the Maude backend would use are only proposed. The
        // answer is the reply read through the tables of the naming export,
        // and it keeps those names only if it is the answer that backend
        // would give.
        let spelled =
            match spelling_as_maude(&self.sig, eqs, family).map_err(|e| self.lean_error(e))? {
                Some(mut spelling) if !spelling.is_empty() => {
                    // Only the expected arms are looked at again.
                    let targets: Vec<_> = spelling
                        .iter_mut()
                        .map(|arm| std::mem::take(&mut arm.targets))
                        .collect();
                    let mut spelled = family
                        .named(Some(&targets), self.shared_replies())
                        .map_err(|e| self.lean_error(e))?;
                    // The Maude backend lists a unifier in the order of its
                    // variables.
                    for arm in &mut spelled {
                        arm.sort_unstable_by_key(|(v, _)| *v);
                    }
                    let same = spelled.len() == spelling.len()
                        && spelled
                            .iter()
                            .zip(&spelling)
                            .all(|(arm, spelling)| spelling.expected.is(arm));
                    same.then_some(spelled)
                }
                // No member the caller keeps: nothing to name. The proposer
                // saw that through a view, from which nothing is answered,
                // so the family is read with the export's own names.
                Some(_) => Some(
                    family
                        .named(None, self.shared_replies())
                        .map_err(|e| self.lean_error(e))?,
                ),
                None => None,
            };
        match spelled {
            Some(spelled) => Ok(spelled),
            None => {
                let unspelled = &self.caches.stats.lean_unify_unspelled;
                unspelled.fetch_add(1, Ordering::Relaxed);
                family
                    .named(None, self.shared_replies())
                    .map_err(|e| self.lean_error(e))
            }
        }
    }

    /// The answer of proved-only to `eqs`, whose conjunction of algebraic
    /// terms is `request`, given the family `proved` of the proved total
    /// unifier: the family native lists for `eqs`
    /// ([`Self::native_unifiers`]) where the contract export
    /// `tamarin_theory_unify_check` certifies it, and `proved` otherwise.
    ///
    /// Native's family is Maude's unifiers in Maude's order wherever the port
    /// of Maude's algorithm answers, so with it proved-only prints what the
    /// Maude backend prints. It is listed by unproved Rust (the Maude
    /// backend's factoring and composition) around the port, and is used only
    /// when the export accepts it, which proves it a complete, sound,
    /// domain-restricted set of unifiers of `request` (`theoryUnifyCheck_correct`).
    /// The rows sent are read back to the family used
    /// ([`crate::lean_unification::Proposal`] says how they are written so
    /// that the export's literal reading of a member is the member as the
    /// prover reads it, with the variables of its range fresh whatever their
    /// names), so an accepted answer is a proved one and counts as `proved`
    /// does.
    ///
    /// Where native's family is `proved` itself, nothing needs checking.
    /// Where it cannot be listed or written, or the export refuses it, finds
    /// its rows malformed or gives up, `proved` answers; a refusal on a real
    /// request means native's factoring disagrees with the proved unifier and
    /// is reported on stderr under `TAM_MAUDE_CACHE_STATS`, once per session.
    /// Only a cancellation of the check is an error. A check that runs out of
    /// its work bound ([`UNIFY_CHECK_WORK`]) leaves `proved` the answer.
    #[cfg(feature = "lean-unification")]
    fn certified_unifiers(
        &self,
        theory: &Arc<crate::lean_unification::Theory>,
        eqs: &[Equal<LNTerm>],
        request: &[Equal<LNTerm>],
        proved: crate::lean_unification::Substitutions,
    ) -> Result<crate::lean_unification::Substitutions, MaudeError> {
        use crate::lean_unification::UnifyCheck;
        let stats = &self.caches.stats.unify_check;
        let bump = |n: &AtomicU64| {
            n.fetch_add(1, Ordering::Relaxed);
        };
        let add = |n: &AtomicU64, since: std::time::Instant| {
            n.fetch_add(since.elapsed().as_nanos() as u64, Ordering::Relaxed);
        };
        bump(&stats.requests);
        let started = std::time::Instant::now();
        let native = self.native_unifiers(theory, eqs);
        add(&stats.nanos_proposal, started);
        let Some(native) = native? else {
            bump(&stats.unavailable);
            return Ok(proved);
        };
        #[cfg(test)]
        let native = {
            let mut native = native;
            if let Some(tamper) = self.reference.tamper_unifiers {
                tamper(&mut native);
            }
            native
        };
        if native == proved {
            bump(&stats.equal);
            return Ok(proved);
        }
        let started = std::time::Instant::now();
        let checked = self.check_unifiers(theory, request, &native, &proved);
        add(&stats.nanos_check, started);
        let checked = match checked {
            // The proved family is in hand: a check that does not finish
            // within its own bound leaves it the answer.
            Err(crate::lean_unification::Error::SearchBudget { .. }) => {
                bump(&stats.over_budget);
                return Ok(proved);
            }
            checked => checked.map_err(|e| self.lean_error(e))?,
        };
        let (proposal, verdict, reused) = match checked {
            Ok(checked) => checked,
            Err(Unchecked::TooLarge) => {
                bump(&stats.too_large);
                return Ok(proved);
            }
            Err(Unchecked::Unencodable) => {
                bump(&stats.unencodable);
                report_unencodable(eqs, &native, &proved);
                return Ok(proved);
            }
        };
        bump(&stats.checked);
        if reused {
            bump(&stats.reused);
        }
        let counter = match verdict {
            UnifyCheck::Accepted => {
                bump(&stats.accepted);
                return Ok(proposal.into_family());
            }
            UnifyCheck::Refused { reason, .. } => match reason {
                1..=4 => &stats.refused[reason as usize - 1],
                _ => &stats.malformed,
            },
            UnifyCheck::Malformed => &stats.malformed,
            UnifyCheck::GaveUp => &stats.gave_up,
        };
        bump(counter);
        self.report_refusal(eqs, verdict, native.len(), proved.len());
        Ok(proved)
    }

    /// The verdict of the check on `native` for `request`, the proposal it
    /// was given and whether the verdict came from the session's store, or
    /// why the check was not asked: `native` cannot be written for it, or its
    /// rows are more than [`crate::lean_unification::UNIFY_CHECK_ROWS`].
    #[cfg(feature = "lean-unification")]
    fn check_unifiers(
        &self,
        theory: &Arc<crate::lean_unification::Theory>,
        request: &[Equal<LNTerm>],
        native: &crate::lean_unification::Substitutions,
        proved: &crate::lean_unification::Substitutions,
    ) -> Result<
        Result<
            (
                crate::lean_unification::Proposal,
                crate::lean_unification::UnifyCheck,
                bool,
            ),
            Unchecked,
        >,
        crate::lean_unification::Error,
    > {
        let Some(proposal) = crate::lean_unification::propose_unifiers(theory, request, native)?
        else {
            return Ok(Err(Unchecked::Unencodable));
        };
        if proposal.row_count() > crate::lean_unification::UNIFY_CHECK_ROWS {
            return Ok(Err(Unchecked::TooLarge));
        }
        debug_assert_eq!(
            proposal.family(),
            native,
            "the rows sent for {request:?} do not read back to the family proposed",
        );
        let hints = proposal.hints(proved)?;
        let (verdict, reused) =
            proposal.check(&hints, self.shared_replies(), self.unify_check_work())?;
        Ok(Ok((proposal, verdict, reused)))
    }

    /// The work bound of one call of the unify check: [`UNIFY_CHECK_WORK`],
    /// or the bound of every interruptible search ([`SEARCH_WORK`]) where
    /// that is lower.
    #[cfg(feature = "lean-unification")]
    fn unify_check_work(&self) -> u64 {
        match self.reference.search_work {
            0 => UNIFY_CHECK_WORK,
            work => work.min(UNIFY_CHECK_WORK),
        }
    }

    /// Say on stderr, under `TAM_MAUDE_CACHE_STATS` and for the first
    /// refusal of the session (under `TAM_DBG_UNIFY_CHECK`, for every one),
    /// that the check did not accept native's family for `eqs`.
    #[cfg(feature = "lean-unification")]
    fn report_refusal(
        &self,
        eqs: &[Equal<LNTerm>],
        verdict: crate::lean_unification::UnifyCheck,
        native: usize,
        proved: usize,
    ) {
        use crate::lean_unification::UnifyCheck;
        let every = tamarin_utils::env_gate!("TAM_DBG_UNIFY_CHECK");
        if !every && !tamarin_utils::env_gate!("TAM_MAUDE_CACHE_STATS") {
            return;
        }
        let warned = &self.caches.stats.unify_check.warned;
        if warned.swap(true, Ordering::Relaxed) && !every {
            return;
        }
        let why = match verdict {
            UnifyCheck::Refused { reason, member } => match reason {
                1 => format!("reason 1: member {member} names the request's variables otherwise"),
                2 => format!("reason 2: a term of member {member} has the wrong sort"),
                3 => format!("reason 3: member {member} is no unifier"),
                4 => format!("reason 4: member {member} of the proved family is covered by none"),
                _ => format!("reason {reason}, member {member}"),
            },
            UnifyCheck::Malformed => "malformed rows".to_owned(),
            UnifyCheck::GaveUp => "the check gave up".to_owned(),
            UnifyCheck::Accepted => return,
        };
        let request = unify_request_text(eqs);
        eprintln!(
            "[UNIFY_CHECK] warning: the proved check did not accept native's {native} unifiers \
             ({why}); answered with the proved unifier's {proved} instead, for {request}"
        );
    }

    /// The family native lists for `eqs` ([`Self::unify_with_maude`] on
    /// native), for proved-only to propose: the Maude backend's free
    /// unifier, the port of Maude's unification algorithm on the delayed
    /// equations, decoded and composed with that backend's code, and where
    /// the port gives up or cannot take them, the proved total unifier on
    /// the delayed equations, named and composed as native names and
    /// composes them. `None` where a step fails: only a cancellation is an
    /// error, and nothing here fails the session.
    #[cfg(feature = "lean-unification")]
    fn native_unifiers(
        &self,
        theory: &Arc<crate::lean_unification::Theory>,
        eqs: &[Equal<LNTerm>],
    ) -> Result<Option<crate::lean_unification::Substitutions>, MaudeError> {
        use crate::lean_unification::{unpack_conjunction, Conjunction, Error, PortReply};
        let declined = |error: Error| match error {
            Error::Cancelled => Err(MaudeError::Cancelled),
            _ => Ok(None),
        };
        cancellation::check()?;
        if eqs.is_empty() {
            return Ok(Some(vec![Vec::new()]));
        }
        let Some((factored, residual)) = factor_unification(&self.sig, eqs) else {
            return Ok(Some(Vec::new()));
        };
        if residual.is_empty() {
            return Ok(Some(vec![free_composition(&factored)]));
        }
        let mut ctx = ConvCtx::new();
        let sides = conj_eqs_mterms(&residual, &mut ctx);
        let reply = crate::lean_unification::maude_unify(
            theory,
            self.maude_ranks(),
            &sides,
            MAUDE_PORT_FUEL,
            self.reference.search_work,
            None,
        );
        match reply {
            Ok(PortReply::Unifiers(msubsts)) => {
                return match decode_unify_reply(&msubsts, &ctx, &factored) {
                    Ok(family) => Ok(Some(family)),
                    Err(MaudeError::Cancelled) => Err(MaudeError::Cancelled),
                    Err(_) => Ok(None),
                };
            }
            Ok(PortReply::GaveUp | PortReply::Unencodable) => {}
            Err(error) => return declined(error),
        }
        let rows = match unpack_conjunction(theory, &residual) {
            Ok(Conjunction::Clash) => return Ok(Some(Vec::new())),
            Ok(Conjunction::Unsupported) => return Ok(None),
            Ok(Conjunction::Rows(rows)) => rows,
            Err(error) => return declined(error),
        };
        let family = match crate::lean_unification::total_unify(
            theory,
            &rows,
            self.shared_replies(),
            self.reference.search_work,
        ) {
            Ok((Some(family), _)) => family,
            Ok((None, _)) => return Ok(None),
            Err(error) => return declined(error),
        };
        match self.engine_named(&residual, &family) {
            Ok((arms, _)) => Ok(Some(compose_residual_arms(arms, &factored))),
            Err(error) => declined(error),
        }
    }

    /// Decide through the proved existence export whether `eqs` has a
    /// unifier modulo the module's C and AC attributes, without listing one.
    ///
    /// The export takes the request of the total unifier and is proved to
    /// answer "exists" exactly when a unifier exists, so it agrees with the
    /// emptiness of the family [`Self::proved_unify`] lists. A request with
    /// tuple wrappers is unpacked first by the same kernel as there, and
    /// that composition counts as native Rust here too.
    ///
    /// A family already listed for the request answers by its emptiness,
    /// under the equations as sent or under the words of the request.
    /// Otherwise the decision is kept, under both keys, as a decision only:
    /// [`Self::proved_unify`] reads neither store.
    #[cfg(feature = "lean-unification")]
    fn proved_unifiable(&self, eqs: &[Equal<LNTerm>]) -> Result<bool, MaudeError> {
        use crate::lean_unification::{unpack_conjunction, Conjunction};
        cancellation::check()?;
        let hash = EqsKey::hash_of(eqs, false);
        let origin = if crate::lean_unification::is_single_export(eqs) {
            Origin::Proved
        } else {
            Origin::NativeRust
        };
        let provenance = &self.caches.provenance;
        let listed = self
            .caches
            .proved_unify
            .lock()
            .unwrap()
            .answers
            .get(hash, |k| k.is(eqs, false))
            .map(|(answers, _)| !answers.is_empty());
        let decided = listed.or_else(|| {
            let unifiable = self.caches.unifiable.lock().unwrap();
            Some(unifiable.get(hash, |k| k.is(eqs, false))?.0)
        });
        if let Some(found) = decided {
            provenance.record_cached(Asked::Unify, origin);
            return Ok(found);
        }
        let unsupported = || self.unsupported_native_operation("AC/C unification");
        let Some(theory) = self.native_theory() else {
            return Err(unsupported());
        };
        let (found, reused) =
            match unpack_conjunction(theory, eqs).map_err(|e| self.lean_error(e))? {
                Conjunction::Clash => (false, false),
                Conjunction::Unsupported => return Err(unsupported()),
                Conjunction::Rows(rows) => {
                    let (found, reused) = crate::lean_unification::total_unify_exists(
                        theory,
                        &rows,
                        self.shared_replies(),
                        self.reference.search_work,
                    )
                    .map_err(|e| self.lean_error(e))?;
                    (found.ok_or_else(unsupported)?, reused)
                }
            };
        if reused {
            provenance.record_cached(Asked::Unify, origin);
        } else {
            self.bump_stats(|stats| stats.lean_unify_exists_count += 1);
            let exists = &self.caches.stats.lean_unify_exists;
            exists.fetch_add(1, Ordering::Relaxed);
            provenance.record(Asked::Unify, origin);
        }
        if self.intact() {
            self.caches.unifiable.lock().unwrap().insert(
                hash,
                EqsKey::with_hash(hash, eqs, false),
                (found, origin),
            );
        }
        Ok(found)
    }

    #[cfg(feature = "lean-unification")]
    fn lean_error(&self, error: crate::lean_unification::Error) -> MaudeError {
        native_runtime_error(&self.caches, error)
    }

    /// The Maude backend's unifier: HS `unifyLTermFactored` solves the free
    /// part locally and sends Maude only the delayed AC/C equations. Native
    /// runs the same code and hands those equations to the proved port of
    /// Maude's unification algorithm instead
    /// ([`Self::unify_residuals_as_maude`]), and where that gives up to the
    /// proved total unifier ([`Self::unify_residuals_with_lean`]).
    fn unify_with_maude(
        &self,
        eqs: &[Equal<LNTerm>],
    ) -> Result<Vec<Vec<(crate::lterm::LVar, LNTerm)>>, MaudeError> {
        self.check_backend_status()?;
        if eqs.is_empty() {
            return Ok(vec![Vec::new()]);
        }
        let Some((factored_m, residual_eqs)) = factor_unification(&self.sig, eqs) else {
            return Ok(Vec::new());
        };
        if residual_eqs.is_empty() {
            return Ok(vec![free_composition(&factored_m)]);
        }
        #[cfg(feature = "lean-unification")]
        if self.backend == AlgebraBackend::Native {
            if let Some(answers) = self.unify_residuals_as_maude(&residual_eqs, &factored_m)? {
                return Ok(answers);
            }
            return self.unify_residuals_with_lean(&residual_eqs, &factored_m);
        }
        self.unify_residuals_with_maude(&residual_eqs, &factored_m)
    }

    /// Native's answer to the delayed equations `residual` that the Maude
    /// backend sends to Maude: the port of Maude's unification algorithm in
    /// the algebra library, run on the terms of the `unify` command that
    /// backend writes, under the ranks of Maude's term order on the session's
    /// module ([`crate::maude_ranks`]). Its reply takes the form of Maude's
    /// parsed reply and is decoded and composed with the free unifier
    /// `factored` by that backend's own code ([`decode_unify_reply`]), so the
    /// answer is the one the Maude backend returns whenever the port lists
    /// what Maude lists. The export proves that it lists a complete family of
    /// unifiers whatever the ranks.
    ///
    /// `None` when the port gave up or a term is outside the theory; the
    /// proved total unifier then answers ([`Self::unify_residuals_with_lean`]).
    ///
    /// The port's reply is kept in the session's store of replies by the
    /// words of the request (`maude_unify`), as the Maude backend keeps
    /// Maude's reply by the bytes of the command, so a request whose terms
    /// differ only by a renaming that the command's `xN` numbering undoes is
    /// answered once.
    #[cfg(feature = "lean-unification")]
    fn unify_residuals_as_maude(
        &self,
        residual: &[Equal<LNTerm>],
        factored: &crate::subst::Subst<crate::lterm::Name, crate::lterm::LVar>,
    ) -> Result<Option<Vec<Vec<(crate::lterm::LVar, LNTerm)>>>, MaudeError> {
        use crate::lean_unification::PortReply;
        cancellation::check()?;
        let stats = &self.caches.stats;
        let Some(theory) = self.native_theory() else {
            stats.maude_port_declined.fetch_add(1, Ordering::Relaxed);
            return Ok(None);
        };
        let mut ctx = ConvCtx::new();
        let sides = conj_eqs_mterms(residual, &mut ctx);
        let reply = crate::lean_unification::maude_unify(
            theory,
            self.maude_ranks(),
            &sides,
            MAUDE_PORT_FUEL,
            self.reference.search_work,
            self.shared_replies(),
        )
        .map_err(|e| self.lean_error(e))?;
        match reply {
            PortReply::Unifiers(msubsts) => {
                trace_unify(TRACE_NATIVE);
                self.bump_stats(|stats| stats.lean_unify_count += 1);
                stats.lean_unify.fetch_add(1, Ordering::Relaxed);
                stats.maude_port.fetch_add(1, Ordering::Relaxed);
                decode_unify_reply(&msubsts, &ctx, factored).map(Some)
            }
            PortReply::GaveUp => {
                stats.maude_port_gave_up.fetch_add(1, Ordering::Relaxed);
                Ok(None)
            }
            PortReply::Unencodable => {
                stats.maude_port_declined.fetch_add(1, Ordering::Relaxed);
                Ok(None)
            }
        }
    }

    /// Native's unifier of the delayed equations `residual`, which the Maude
    /// backend sends to Maude, where the port of Maude's unification
    /// algorithm gave up or could not take them
    /// ([`Self::unify_residuals_as_maude`]): the proved unifier lists their
    /// family, the proved naming export names its witnesses, and Rust
    /// composes each member with the free unifier `factored` as that backend
    /// composes the members of Maude's reply.
    ///
    /// The witnesses are named as the Maude reply decoder names them, `x`
    /// numbered above the variables of `residual`, in an order of first
    /// occurrence that is that of [`crate::unifier_presentation`] for the
    /// same request on proved-only. The family and its order may differ from
    /// Maude's.
    ///
    /// The reply of the unifier is kept by the words of the request, as on
    /// proved-only, and the naming and the composition run on every call
    /// that reaches here, as the decoding of a stored Maude reply does.
    /// [`Self::unify`] keeps the composed answers.
    #[cfg(feature = "lean-unification")]
    fn unify_residuals_with_lean(
        &self,
        residual: &[Equal<LNTerm>],
        factored: &crate::subst::Subst<crate::lterm::Name, crate::lterm::LVar>,
    ) -> Result<Vec<Vec<(crate::lterm::LVar, LNTerm)>>, MaudeError> {
        cancellation::check()?;
        let (arms, reused) = self.proved_engine_unify(residual)?;
        if reused {
            trace_unify(TRACE_NATIVE_CACHED);
        } else {
            trace_unify(TRACE_NATIVE);
            self.bump_stats(|stats| stats.lean_unify_count += 1);
            self.caches.stats.lean_unify.fetch_add(1, Ordering::Relaxed);
        }
        Ok(compose_residual_arms(arms, factored))
    }

    /// The family of the delayed equations `residual` from the proved
    /// unifier, named as [`Self::unify_residuals_with_lean`] describes, and
    /// whether the unifier's reply came from the session's store of replies.
    #[cfg(feature = "lean-unification")]
    fn proved_engine_unify(
        &self,
        residual: &[Equal<LNTerm>],
    ) -> Result<(crate::lean_unification::Substitutions, bool), MaudeError> {
        use crate::lean_unification::{unpack_conjunction, Conjunction};
        let unsupported = || self.unsupported_native_operation("AC/C unification");
        let Some(theory) = self.native_theory() else {
            return Err(unsupported());
        };
        let rows = match unpack_conjunction(theory, residual).map_err(|e| self.lean_error(e))? {
            Conjunction::Clash => return Ok((Vec::new(), false)),
            Conjunction::Unsupported => return Err(unsupported()),
            Conjunction::Rows(rows) => rows,
        };
        let (family, reused) = crate::lean_unification::total_unify(
            theory,
            &rows,
            self.shared_replies(),
            self.reference.search_work,
        )
        .map_err(|e| self.lean_error(e))?;
        let family = family.ok_or_else(unsupported)?;
        let spelled = &self.caches.stats.lean_unify_spelled;
        spelled.fetch_add(1, Ordering::Relaxed);
        let (arms, named) = self
            .engine_named(residual, &family)
            .map_err(|e| self.lean_error(e))?;
        if !named {
            let unspelled = &self.caches.stats.lean_unify_unspelled;
            unspelled.fetch_add(1, Ordering::Relaxed);
        }
        Ok((arms, reused))
    }

    /// The family of the proved unifier for the delayed equations `residual`
    /// named as [`Self::unify_residuals_with_lean`] describes, and whether it
    /// kept the names proposed for it (otherwise every witness has the
    /// naming export's own name).
    #[cfg(feature = "lean-unification")]
    fn engine_named(
        &self,
        residual: &[Equal<LNTerm>],
        family: &crate::lean_unification::Unifiers,
    ) -> Result<(crate::lean_unification::Substitutions, bool), crate::lean_unification::Error>
    {
        // Every variable of the request is a variable of the delayed
        // equations, and every one of its images is read.
        let views = family.views(|_| true)?;
        let mut targets = Vec::with_capacity(views.len());
        let mut expected = Vec::with_capacity(views.len());
        for view in &views {
            let proposed = crate::unifier_presentation::engine_part(residual, &view.images)
                .and_then(|(names, mut arm)| {
                    let named: Option<Vec<_>> = view
                        .witnesses
                        .iter()
                        .map(|(w, _)| names.get(w).copied())
                        .collect();
                    arm.sort_unstable_by_key(|(v, _)| *v);
                    Some((named?, arm))
                });
            let Some((named, arm)) = proposed else {
                break;
            };
            targets.push(named);
            expected.push(arm);
        }
        if targets.len() == views.len() {
            let mut arms = family.named(Some(&targets), self.shared_replies())?;
            for arm in &mut arms {
                arm.sort_unstable_by_key(|(v, _)| *v);
            }
            // The names are only proposed: they are kept only if the export
            // took them, and the family read through them is the expected one.
            if arms == expected {
                return Ok((arms, true));
            }
        }
        Ok((family.named(None, self.shared_replies())?, false))
    }

    fn unify_residuals_with_maude(
        &self,
        maude_eqs: &[Equal<LNTerm>],
        factored_m: &crate::subst::Subst<crate::lterm::Name, crate::lterm::LVar>,
    ) -> Result<Vec<Vec<(crate::lterm::LVar, LNTerm)>>, MaudeError> {
        self.require_maude("AC/C unification")?;
        let mut ctx = ConvCtx::new();
        let cmd = build_conj_eqs_cmd(b"unify in MSG : ", maude_eqs, &mut ctx);
        // Raw-reply memo (see `SharedMaudeCaches::reply`): identical `unify in MSG` command
        // bytes yield an identical reply, and the per-arm back-conversion below
        // still runs on every call, so a hit is bit-for-bit a real round-trip.
        let reply = self.execute_memo(&cmd, ctx.variable_bound(), Asked::Unify, |s| {
            s.unify_count += 1
        })?;
        let msubsts = maude_parse::parse_unify_reply_with_sig(&reply, &self.sig)?;
        decode_unify_reply(&msubsts, &ctx, factored_m)
    }

    #[cfg(feature = "lean-unification")]
    fn total_match(
        &self,
        eqs: &[Equal<LNTerm>],
        swapped: bool,
        bindable: Bindable<'_>,
    ) -> Result<Option<crate::lean_unification::Substitutions>, MaudeError> {
        let _timed = Timed::new(&self.caches.stats.match_nanos);
        let eqs_hash = EqsKey::hash_of(eqs, swapped);
        let hash = bindable.hash_with(eqs_hash);
        let origin = match_origin(eqs);
        cancellation::check()?;
        let cached = (self.caches.total_match.lock().unwrap())
            .get(hash, |k| bindable.is_key(k, eqs, swapped))
            .cloned();
        if let Some(answers) = cached {
            self.caches.provenance.record_cached(Asked::Match, origin);
            return Ok(Some(answers));
        }
        let _fresh = Timed::new(&self.caches.stats.match_fresh_nanos);
        let Some(theory) = self.native_theory() else {
            return Ok(None);
        };
        let oriented = oriented(eqs, swapped);
        let key = bindable.key(eqs, swapped, eqs_hash);
        match crate::lean_unification::match_in(
            theory,
            &oriented,
            |v| bindable.contains(v),
            self.shared_replies(),
        )
        .map_err(|e| self.lean_error(e))?
        {
            crate::lean_unification::Outcome::Complete(mut answers) => {
                // The export may list one matcher more than once. A family
                // with the same members is complete for the same request
                // (`Matching.Complete.of_same_members`), so keep one copy of
                // each in a fixed order.
                answers.sort_unstable();
                answers.dedup();
                if self.intact() {
                    let mut memo = self.caches.total_match.lock().unwrap();
                    memo.insert(hash, key, answers.clone());
                }
                self.caches.provenance.record(Asked::Match, origin);
                Ok(Some(answers))
            }
            crate::lean_unification::Outcome::Unsupported => Ok(None),
        }
    }

    /// Decide through the proved existence export whether `oriented` (pattern
    /// on the left) has a matcher that binds only `bindable` variables.
    #[cfg(feature = "lean-unification")]
    fn proved_has_match(
        &self,
        eqs: &[Equal<LNTerm>],
        swapped: bool,
        bindable: Bindable<'_>,
        operation: &'static str,
    ) -> Result<bool, MaudeError> {
        let _timed = Timed::new(&self.caches.stats.match_nanos);
        let eqs_hash = EqsKey::hash_of(eqs, swapped);
        let hash = bindable.hash_with(eqs_hash);
        let is = |k: &MatchKey| bindable.is_key(k, eqs, swapped);
        let origin = match_origin(eqs);
        cancellation::check()?;
        let cached = {
            let listed = (self.caches.total_match.lock().unwrap())
                .get(hash, is)
                .map(|answers| !answers.is_empty());
            listed.or_else(|| self.caches.has_match.lock().unwrap().get(hash, is).copied())
        };
        if let Some(found) = cached {
            self.caches.provenance.record_cached(Asked::Match, origin);
            return Ok(found);
        }
        let _fresh = Timed::new(&self.caches.stats.match_fresh_nanos);
        let found = match self.native_theory() {
            Some(theory) => crate::lean_unification::has_match_in(
                theory,
                &oriented(eqs, swapped),
                |v| bindable.contains(v),
                self.shared_replies(),
            )
            .map_err(|e| self.lean_error(e))?,
            None => None,
        }
        .ok_or_else(|| self.unsupported_native_operation(operation))?;
        if self.intact() {
            let key = bindable.key(eqs, swapped, eqs_hash);
            self.caches
                .has_match
                .lock()
                .unwrap()
                .insert(hash, key, found);
        }
        self.caches.provenance.record(Asked::Match, origin);
        Ok(found)
    }

    #[cfg(feature = "lean-unification")]
    fn proved_match(
        &self,
        eqs: &[Equal<LNTerm>],
        swapped: bool,
        bindable: Bindable<'_>,
        operation: &'static str,
    ) -> Result<crate::lean_unification::Substitutions, MaudeError> {
        self.total_match(eqs, swapped, bindable)?
            .ok_or_else(|| self.unsupported_native_operation(operation))
    }

    /// Compute AC matchers for a batch of `(subject, pattern)` problems.
    ///
    /// **Convention — faithful to Haskell.** Each `Equal { lhs, rhs }`
    /// has `lhs = subject` (its variables are rigid) and
    /// `rhs = pattern` (vars bind). This mirrors HS exactly:
    /// `matchWith t p = DelayedMatches [(t, p)]` is `(subject, pattern)`
    /// (`Term/Rewriting/Definitions.hs`), and `matchViaMaude`
    /// turns each pair into `Equal subject pattern` via
    /// `uncurry Equal <$> ms` (`Term/Maude/Process.hs`). The
    /// emitted Maude command is then `match PATTERN <=? SUBJECT`,
    /// i.e. `matchCmd`'s `ppTerms t2s <> " <=? " <> ppTerms t1s` where
    /// `(t1s, t2s) = unzip [(a, b) | Equal a b <- eqs]` so `t2s = b =
    /// pattern` lands on Maude's LEFT (pattern slot) and `t1s = a =
    /// subject` on the RIGHT (subject slot) — `Maude/Process.hs`.
    ///
    /// Maude's `match A <=? B` binds vars in **A (PATTERN, left)** and
    /// leaves variables in **B (SUBJECT, right)** unchanged.
    /// So pattern must go LEFT — which is why
    /// `pp_mterm_list(&pats)` (= `t2s` = each `eq.rhs`) is emitted first.
    ///
    /// NOTE the opposite field order from `Equal` as used by callers
    /// that pass `Equal { lhs = pattern, rhs = subject }`: HS's `Equal`
    /// holds `(subject, pattern)`, and so does this routine. Callers
    /// constructed from `matchFact`/`matchWith` (e.g. `sources.rs`) MUST
    /// therefore put the subject in `lhs` and the pattern in `rhs`.
    /// Each match lists its bindings in variable order, as in HS `substToList`.
    pub fn match_eqs(
        &self,
        eqs: &[Equal<LNTerm>],
    ) -> Result<Vec<Vec<(crate::lterm::LVar, LNTerm)>>, MaudeError> {
        let mut answers = self.match_eqs_impl(eqs)?;
        self.order_native_alternatives(&mut answers);
        Ok(answers)
    }

    /// Source refinement chooses the lexicographically least complete binding
    /// map in the caller's variable and term order, including identity bindings.
    /// This choice is independent of the backend's enumeration order.
    pub fn first_match_eqs(
        &self,
        eqs: &[Equal<LNTerm>],
    ) -> Result<Option<Vec<(crate::lterm::LVar, LNTerm)>>, MaudeError> {
        Ok(self.match_eqs_impl(eqs)?.into_iter().min())
    }

    /// The experimental backend exposes the lexicographic order of complete
    /// binding maps in the caller's scope. This also removes repeat answers.
    fn order_native_alternatives(&self, answers: &mut Vec<Vec<(crate::lterm::LVar, LNTerm)>>) {
        if !self.backend.uses_maude() && answers.len() > 1 {
            answers.sort_unstable();
            answers.dedup();
        }
    }

    /// Determine whether any match exists, independent of arm order.
    ///
    /// Native answers what the Maude backend's front end answers, and hands
    /// the match that backend would send to Maude to the proved existence
    /// export, which decides what the emptiness of Maude's reply would.
    pub fn has_match_eqs(&self, eqs: &[Equal<LNTerm>]) -> Result<bool, MaudeError> {
        #[cfg(feature = "lean-unification")]
        if !self.backend.uses_maude() {
            self.check_backend_status()?;
            if self.backend == AlgebraBackend::Native
                && let Some(answers) = self.match_front_end(eqs)?
            {
                return Ok(!answers.is_empty());
            }
            // The matcher takes each equation pattern first.
            return self.proved_has_match(eqs, true, Bindable::All, "matching");
        }
        self.match_eqs_impl(eqs).map(|answers| !answers.is_empty())
    }

    /// `t` rebuilt in canonical form when its C and AC children are out of
    /// order, `None` when it is canonical already. A term with an operator
    /// outside the module, or of the wrong arity, is unsupported.
    fn canonical_command_term(
        &self,
        t: &LNTerm,
        operation: &'static str,
    ) -> Result<Option<LNTerm>, MaudeError> {
        match self.command_term_is_canonical(t) {
            Some(true) => Ok(None),
            Some(false) => Ok(Some(crate::term::map_lits(t, &mut |lit| *lit))),
            None => Err(self.unsupported_native_operation(operation)),
        }
    }

    /// Validate arity and native module membership while checking C/AC child order.
    fn command_term_is_canonical(&self, t: &LNTerm) -> Option<bool> {
        self.term_is_canonical(t, self.native_declarations.as_deref())
    }

    /// Validate arity, and membership of `declarations` where given, while
    /// checking C/AC child order.
    fn term_is_canonical(
        &self,
        t: &LNTerm,
        declarations: Option<&crate::function_symbols::FunSig>,
    ) -> Option<bool> {
        use crate::function_symbols::FunSym;
        use crate::{lterm::LSort, term::Term, vterm::Lit};
        let (f, args) = match t {
            Term::Lit(_) if declarations.is_none() || self.sig.enable_nat => return Some(true),
            Term::Lit(lit) => {
                let sort = match lit {
                    Lit::Var(v) => v.sort,
                    Lit::Con(n) => crate::maude_types::sort_of_name(n),
                };
                return (sort != LSort::Nat).then_some(true);
            }
            Term::App(f, args) => (f, args),
        };
        // Every module declares the administrative list/cons/nil operators at TOP.
        if *f != FunSym::List && declarations.is_some_and(|symbols| !symbols.contains(f)) {
            return None;
        }
        let mut sorted = match f {
            FunSym::Ac(_) if args.len() >= 2 => {
                args.is_sorted() && !args.iter().any(|a| matches!(a, Term::App(g, _) if g == f))
            }
            FunSym::C(_) if args.len() == 2 => args[0] <= args[1],
            FunSym::NoEq(head) if args.len() == head.arity => true,
            FunSym::List => true,
            _ => return None,
        };
        for arg in args.iter() {
            sorted &= self.term_is_canonical(arg, declarations)?;
        }
        Some(sorted)
    }

    // Maude backend and native. With no bindable variables, matching reduces to
    // equality modulo C and AC. Smart constructors already produce the canonical
    // representation. A library caller can also supply valid raw trees with
    // unsorted or nested AC children.
    fn rigid_match_equal(
        &self,
        eqs: &[Equal<LNTerm>],
        operation: &'static str,
    ) -> Result<Option<bool>, MaudeError> {
        let mut raw = false;
        for term in eqs.iter().flat_map(|eq| [&eq.lhs, &eq.rhs]) {
            // The Maude backend's test, which knows no declarations.
            let Some(already_sorted) = self.term_is_canonical(term, None) else {
                // The wire encoder itself rebuilds through smart constructors.
                // Empty or singleton AC nodes have no valid application to send.
                self.require_maude(operation)?;
                return Err(MaudeError::Other(
                    "invalid operator arity in matching query".into(),
                ));
            };
            raw |= !already_sorted;
        }
        // A raw tree goes to Maude, which canonicalizes it.
        Ok((!raw).then(|| eqs.iter().all(|eq| eq.lhs == eq.rhs)))
    }

    /// The answer of the Maude backend's front end for matching, which needs
    /// no algebra engine: no equation, or subjects equal to their rigid
    /// patterns. `None` when the request goes to the engine.
    fn match_front_end(
        &self,
        eqs: &[Equal<LNTerm>],
    ) -> Result<Option<Vec<Vec<(crate::lterm::LVar, LNTerm)>>>, MaudeError> {
        if eqs.is_empty() {
            self.caches
                .provenance
                .record(Asked::Match, Origin::SharedRust);
            return Ok(Some(vec![Vec::new()]));
        }
        let rigid = eqs.iter().all(|eq| crate::vterm::is_ground_vterm(&eq.rhs));
        if rigid && let Some(matched) = self.rigid_match_equal(eqs, "matching")? {
            self.caches
                .provenance
                .record(Asked::Match, Origin::SharedRust);
            return Ok(Some(if matched { vec![Vec::new()] } else { vec![] }));
        }
        Ok(None)
    }

    fn match_eqs_impl(
        &self,
        eqs: &[Equal<LNTerm>],
    ) -> Result<Vec<Vec<(crate::lterm::LVar, LNTerm)>>, MaudeError> {
        self.check_backend_status()?;
        // Proved-only answers every match through the proved total matcher.
        // Native runs the Maude backend's front end first, and hands the
        // match that backend would send to Maude to the same matcher.
        #[cfg(feature = "lean-unification")]
        if !self.backend.uses_maude() {
            if self.backend == AlgebraBackend::Native
                && let Some(answers) = self.match_front_end(eqs)?
            {
                return Ok(answers);
            }
            // The matcher takes each equation pattern first.
            return self.proved_match(eqs, true, Bindable::All, "matching");
        }
        if let Some(answers) = self.match_front_end(eqs)? {
            return Ok(answers);
        }
        let mut ctx = ConvCtx::new();
        // `subjs` ← each `eq.lhs` (HS `t1s = a = subject`);
        // `pats`  ← each `eq.rhs` (HS `t2s = b = pattern`).
        self.require_maude("matching")?;
        let mut subjs: Vec<MTerm> = Vec::with_capacity(eqs.len());
        let mut pats: Vec<MTerm> = Vec::with_capacity(eqs.len());
        for eq in eqs {
            subjs.push(lterm_to_mterm_global(&eq.lhs, &mut ctx));
            pats.push(lterm_to_mterm_global(&eq.rhs, &mut ctx));
        }
        // `match in MSG : list(pats) <=? list(subjs) .`
        // Mirrors HS `matchCmd` (`Maude/Process.hs`): PATTERN on the
        // left (vars bind), SUBJECT on the right (its variables stay rigid).
        // `pp_mterm_list` emits `list( cons(t1, cons(t2, nil)) )` style,
        // formatting the borrowed slice directly without a `Vec`+`Arc`
        // round-trip.
        let cmd = pp_match_cmd(&pats, &subjs);
        let reply = self.execute_memo(&cmd, ctx.variable_bound(), Asked::Match, |s| {
            s.match_count += 1
        })?;
        let msubsts = maude_parse::parse_match_reply_with_sig(&reply, &self.sig)?;
        let mut out = Vec::with_capacity(msubsts.len());
        for ms in &msubsts {
            out.push(msubst_to_lnsubst(ms, &mut ctx)?);
        }
        Ok(out)
    }

    /// Match where BOTH the pattern and subject sides have their free
    /// non-pattern-vars skolemized to synthetic constants — using the
    /// SAME mapping for both sides, so that occurrences of the same
    /// LVar in pattern and subject still match each other through
    /// their shared synthetic constant.
    ///
    /// This mirrors HS's `matchTerm` (Guarded.hs) called from
    /// `impliedFormulas` (System.hs): the universal is fully
    /// `skolemizeGuarded`-ed before matching, so every FREE LVar
    /// (universal-non-bound vars, originating from the system context)
    /// becomes a `Con (SkConst x)`, while the universal-bound
    /// (pattern) vars stay `Var x`.  The subject side (the system's
    /// own term) is also skolemized via `skolemizeTerm`, so the same
    /// LVar `y` on both sides maps to the same `SkConst y` constant.
    /// Maude can then match the pattern against the subject without
    /// spuriously binding the pattern's `y` to anything (it's a
    /// constant on both sides).
    ///
    /// Used by `insert_implied_formulas_pass`'s Eq-guard branch to
    /// handle AC-symbol patterns (e.g. multiset `y++z` against
    /// `'1'++y++h(y)`) faithfully.
    /// Each match lists its bindings in the same order as `match_eqs`.
    pub fn match_eqs_skolemize_both(
        &self,
        eqs: &[Equal<LNTerm>],
        pattern_vars: &std::collections::BTreeSet<(&'static str, u64)>,
    ) -> Result<Vec<Vec<(crate::lterm::LVar, LNTerm)>>, MaudeError> {
        self.check_backend_status()?;
        use crate::lterm::LVar;
        // Proved-only answers every match through the proved total matcher,
        // which takes the scope of bindable variables directly.
        #[cfg(feature = "lean-unification")]
        if self.backend == AlgebraBackend::ProvedOnly {
            let mut answers = self.proved_match(
                eqs,
                false,
                Bindable::Pattern(pattern_vars),
                "rigid-context matching",
            )?;
            self.order_native_alternatives(&mut answers);
            return Ok(answers);
        }
        if eqs.is_empty() {
            self.caches
                .provenance
                .record(Asked::Match, Origin::SharedRust);
            return Ok(vec![Vec::new()]);
        }
        // Skolemization on both sides is injective on the rigid variables, so a
        // query with no bindable pattern variable can compare the original terms.
        fn has_pattern_var(
            t: &LNTerm,
            pattern_vars: &std::collections::BTreeSet<(&'static str, u64)>,
        ) -> bool {
            use crate::vterm::Lit;
            match t {
                crate::term::Term::Lit(Lit::Var(lv)) => pattern_vars.contains(&(lv.name, lv.idx)),
                crate::term::Term::App(_, args) => {
                    args.iter().any(|a| has_pattern_var(a, pattern_vars))
                }
                _ => false,
            }
        }
        let rigid = eqs.iter().all(|eq| !has_pattern_var(&eq.lhs, pattern_vars));
        if rigid && let Some(matched) = self.rigid_match_equal(eqs, "rigid-context matching")? {
            self.caches
                .provenance
                .record(Asked::Match, Origin::SharedRust);
            return Ok(if matched { vec![Vec::new()] } else { vec![] });
        }
        // Native hands the match the Maude backend would send to Maude to
        // the proved total matcher. The Maude backend skolemizes the
        // variables that may not be bound, so that Maude leaves them alone;
        // the matcher is told which variables it may bind instead.
        #[cfg(feature = "lean-unification")]
        if self.backend == AlgebraBackend::Native {
            let mut answers = self.proved_match(
                eqs,
                false,
                Bindable::Pattern(pattern_vars),
                "rigid-context matching",
            )?;
            self.order_native_alternatives(&mut answers);
            return Ok(answers);
        }
        // Step 1: collect ALL non-pattern free vars from BOTH sides.
        // The same LVar appearing on both sides must skolemize to the
        // same Name so the two occurrences match each other.
        let mut free_vars: std::collections::BTreeSet<LVar> = std::collections::BTreeSet::new();
        for eq in eqs {
            collect_free_non_pattern_vars(&eq.lhs, pattern_vars, &mut free_vars);
            collect_free_non_pattern_vars(&eq.rhs, pattern_vars, &mut free_vars);
        }
        let (skolem_map, reverse) =
            build_skolem_maps(&free_vars, eqs.iter().flat_map(|eq| [&eq.lhs, &eq.rhs]))?;
        // Step 2: rewrite BOTH sides via the shared skolem_map.
        let rewritten_eqs: Vec<Equal<LNTerm>> = eqs
            .iter()
            .map(|eq| Equal {
                lhs: rewrite_skolem(&eq.lhs, &skolem_map),
                rhs: rewrite_skolem(&eq.rhs, &skolem_map),
            })
            .collect();

        self.require_maude("rigid-context matching")?;
        let mut ctx = ConvCtx::new();
        let mut pats: Vec<MTerm> = Vec::with_capacity(rewritten_eqs.len());
        let mut subjs: Vec<MTerm> = Vec::with_capacity(rewritten_eqs.len());
        for eq in &rewritten_eqs {
            pats.push(lterm_to_mterm_global(&eq.lhs, &mut ctx));
            subjs.push(lterm_to_mterm_global(&eq.rhs, &mut ctx));
        }
        // Maude's `match A <=? B` syntax means: find σ such that B = σ(A).
        // So A is the PATTERN (left), B is the SUBJECT (right).
        // Callers of THIS routine pass `Equal { lhs = pattern, rhs =
        // subject }`, so the command is `match pattern(lhs) <=?
        // subject(rhs)`.  The plain `match_eqs` uses the OPPOSITE `Equal`
        // field order (`lhs = subject, rhs = pattern`, faithful to HS's
        // `Equal a b = Equal subject pattern`); it still emits
        // `match PATTERN <=? SUBJECT` on the wire, just sourced from the
        // flipped fields.  So both matchers emit pattern-on-the-left,
        // which is what Maude requires (vars bind in the left operand).
        let cmd = pp_match_cmd(&pats, &subjs);
        let reply = self.execute_memo(&cmd, ctx.variable_bound(), Asked::Match, |s| {
            s.match_count += 1
        })?;
        let msubsts = maude_parse::parse_match_reply_with_sig(&reply, &self.sig)?;
        let mut out = Vec::with_capacity(msubsts.len());
        for ms in &msubsts {
            let lnsubst = msubst_to_lnsubst(ms, &mut ctx)?;
            // Un-skolemize all bindings so the caller gets LVars back.
            out.push(unskolemize_subst(lnsubst, &reverse));
        }
        Ok(out)
    }

    #[cfg(feature = "lean-unification")]
    fn bounded_variants(
        &self,
        sig: &MaudeSig,
        query: &LNTerm,
        finite_variants: impl Fn() -> bool,
    ) -> Result<(crate::lean_unification::Outcome, VariantRoute), crate::lean_unification::Error>
    {
        use crate::lean_unification::{pairing_variants, Outcome};
        // Every family but the last is assembled by a specialised Rust
        // solver, and is a proposal that the checker has yet to accept.
        let trace = tamarin_utils::env_gate!("TAM_DBG_VARIANTS");
        let rust = |outcome, solver: &str| {
            if trace {
                eprintln!("[variants] solver {solver}");
            }
            Ok((outcome, VariantRoute::Proposer))
        };
        let pairing = pairing_variants(sig, query)?;
        if let Outcome::Complete(_) = pairing {
            return rust(pairing, "pairing");
        }
        let Some(theory) = self.native_rules() else {
            return rust(Outcome::Unsupported, "none");
        };
        if let complete @ Outcome::Complete(_) = theory.fresh_xor_variants(query)? {
            return rust(complete, "fresh_xor");
        }
        match theory.variants(query)? {
            Outcome::Unsupported => match theory.joined_variants(query)? {
                Outcome::Unsupported => {
                    // No specialised solver covers the query. Folding
                    // variant narrowing proposes a family for any sorted
                    // query; like every proposal it is used only if the
                    // checker accepts it. The search ends only when the
                    // table has the finite variant property, so it runs only
                    // where the certifier proved that property. Kind-level products
                    // go to the bounded search below, and so does every
                    // query on a table the certifier did not accept.
                    if !crate::lean_unification::kind_level(query)
                        && finite_variants()
                        && let Outcome::Complete(family) = theory.fold_variants(
                            sig,
                            query,
                            self.reference.variant_check_search,
                            crate::lean_unification::FOLD_WORK_LIMIT,
                        )?
                    {
                        // The search lists the layers in Maude's order. The
                        // witnesses get Maude's numbering, and a family
                        // without AC or C operators Maude's exact order.
                        return rust(
                            Outcome::Complete(theory.maude_listing(sig, query, family)?),
                            "fold",
                        );
                    }
                    // The bounded narrowing search of the Lean library is a
                    // proposer like the others: its family is used only if
                    // the checker accepts it.
                    if trace {
                        eprintln!("[variants] solver checked_export");
                    }
                    theory
                        .checked_variants(sig, query, &finite_variants)
                        .map(|outcome| (outcome, VariantRoute::CheckedExport))
                }
                // The join solver lists a family in the order of its own
                // search. Maude's listing is restored before the check.
                Outcome::Complete(family) => rust(
                    Outcome::Complete(theory.maude_listing(sig, query, family)?),
                    "joined",
                ),
            },
            complete => rust(complete, "rule_table"),
        }
    }

    /// Native's answer to the `get variants` command the Maude backend sends
    /// Maude for `t`. It goes first to the contract export of Maude's
    /// listings in the algebra library, which runs the generator of Maude's
    /// listings on the command's term and the equations of the module the
    /// Maude backend writes, under the ranks of Maude's term order on that
    /// module ([`crate::maude_ranks`]), and checks its own search. Its family
    /// is complete on a canonical table (`theoryMaudeVariants_correct`), so
    /// it is used without the certificate checker; it counts as proved on a
    /// table the certifier accepted and as assumed on any other, as a family
    /// the checker accepted does. Where the export gives up, the generator
    /// itself is asked, unless the export's search ran out of fuel or work,
    /// which the generator's would as well; it is a proposer, and its family
    /// is used only once the certificate checker accepted it, as every family
    /// of native's own route is ([`Self::checked_family`]). Either reply
    /// takes the form of Maude's parsed reply and is decoded by the Maude
    /// backend's own code, so the answer is the one the Maude backend returns
    /// whenever the listing is what Maude lists.
    ///
    /// Proved-only asks the contract export in the same way and takes its
    /// family in the same way on a table the certifier accepted. On any other
    /// table it takes the family only once the checker accepted it, as its
    /// own route takes every family there. Where the export gives up or does
    /// not take the request, or the checker refuses its family, it asks no
    /// generator: its own route answers.
    ///
    /// `None` when the export's search ran out, the generator gave up as
    /// well (or, on proved-only, was not asked), the checker did not accept
    /// its family, or a term is outside the theory: the backend's own route
    /// then answers. A verdict is kept for the session by the command's
    /// bytes.
    #[cfg(feature = "lean-unification")]
    fn variants_as_maude(
        &self,
        t: &LNTerm,
    ) -> Result<Option<Vec<Vec<(crate::lterm::LVar, LNTerm)>>>, MaudeError> {
        cancellation::check()?;
        let stats = &self.caches.stats;
        let Some(theory) = self.native_theory() else {
            stats
                .maude_variants_declined
                .fetch_add(1, Ordering::Relaxed);
            return Ok(None);
        };
        let mut ctx = ConvCtx::new();
        let mt = lterm_to_mterm_global(t, &mut ctx);
        let mut cmd = Vec::new();
        pp_mterm_into(&mt, &mut cmd);
        let memo = self
            .caches
            .maude_variants
            .lock()
            .unwrap()
            .get(&cmd)
            .cloned();
        let (memo, cached) = match memo {
            Some(memo) => (memo, true),
            None => {
                let memo = self.listed_variants(theory, t, &mt)?;
                if self.intact() {
                    self.caches
                        .maude_variants
                        .lock()
                        .unwrap()
                        .insert(cmd.clone(), memo.clone());
                }
                (memo, false)
            }
        };
        let proved_gave_up = memo.proved_gave_up;
        if let Some(reason) = proved_gave_up {
            use crate::lean_unification::GaveUp;
            stats
                .maude_variants_proved_gave_up
                .fetch_add(1, Ordering::Relaxed);
            match reason {
                GaveUp::Exhausted => &stats.maude_variants_proved_gave_up_exhausted,
                GaveUp::Incoherent => &stats.maude_variants_proved_gave_up_incoherent,
                GaveUp::Rules => &stats.maude_variants_proved_gave_up_rules,
                GaveUp::Check => &stats.maude_variants_proved_gave_up_check,
                GaveUp::Other => &stats.maude_variants_proved_gave_up_other,
            }
            .fetch_add(1, Ordering::Relaxed);
        }
        // On a table the certifier did not accept, the export's family is
        // complete only on the theory author's premise that the equations
        // are convergent. Proved-only, whose own route submits every family
        // on such a table to the certificate checker and fails where the
        // checker finds the premise false, submits this one too, as native
        // does a proposal: its own route answers if the checker refuses it.
        let check_listing = self.backend == AlgebraBackend::ProvedOnly;
        let (msubsts, listed) = match memo.verdict {
            MaudeVariants::Proved(msubsts, origin)
                if !(check_listing && origin == Origin::Assumed) =>
            {
                let answers = decode_variants(&msubsts, &ctx)?;
                stats.maude_variants_proved.fetch_add(1, Ordering::Relaxed);
                self.caches
                    .provenance
                    .record_route(VariantRoute::ProvedMaudeListing);
                if cached {
                    self.caches
                        .provenance
                        .record_cached(Asked::Variants, origin);
                } else {
                    self.caches.provenance.record(Asked::Variants, origin);
                }
                trace_variant_family(t, &answers);
                return Ok(Some(answers));
            }
            MaudeVariants::Proved(msubsts, _) => (msubsts, true),
            MaudeVariants::Proposed(msubsts) => (msubsts, false),
            other => {
                other.count(stats);
                return Ok(None);
            }
        };
        let answers = decode_variants(&msubsts, &ctx)?;
        #[cfg(test)]
        let answers = {
            let mut answers = answers;
            if let Some(tamper) = self.reference.tamper_maude_variants {
                tamper(&mut answers);
            }
            answers
        };
        match self.check_family(t, &answers)? {
            Ok((origin, cached)) => {
                let (counter, route) = if listed {
                    (
                        &stats.maude_variants_proved,
                        VariantRoute::ProvedMaudeListing,
                    )
                } else {
                    (&stats.maude_variants, VariantRoute::MaudeListing)
                };
                counter.fetch_add(1, Ordering::Relaxed);
                self.caches.provenance.record_route(route);
                if cached {
                    self.caches
                        .provenance
                        .record_cached(Asked::Variants, origin);
                } else {
                    self.caches.provenance.record(Asked::Variants, origin);
                }
                trace_variant_family(t, &answers);
                Ok(Some(answers))
            }
            Err(refused) => {
                if tamarin_utils::env_gate!("TAM_DBG_VARIANTS") {
                    eprintln!("[variants] Maude's listing refused: {refused}; query {t}");
                }
                if self.intact() {
                    self.caches.maude_variants.lock().unwrap().insert(
                        cmd,
                        MaudeVariantsMemo {
                            proved_gave_up,
                            verdict: MaudeVariants::Refused,
                        },
                    );
                }
                MaudeVariants::Refused.count(stats);
                Ok(None)
            }
        }
    }

    /// Ask the contract export of Maude's listings for the variants of the
    /// command's term `mt` (of `t`), and where it gives up, on native, the
    /// generator of Maude's listings ([`Self::variants_as_maude`]). Both take the fuel
    /// [`MAUDE_VARIANTS_FUEL`] and the work bound [`MAUDE_VARIANTS_WORK`].
    /// Where the export's search ran out of fuel or work the generator is not
    /// asked: it runs the same search under the same bounds and would run out
    /// as well (on a theory without the finite variant property, after as
    /// long again).
    #[cfg(feature = "lean-unification")]
    fn listed_variants(
        &self,
        theory: &crate::lean_unification::Theory,
        t: &LNTerm,
        mt: &MTerm,
    ) -> Result<MaudeVariantsMemo, MaudeError> {
        use crate::lean_unification::{GaveUp, VariantsReply};
        let trace = tamarin_utils::env_gate!("TAM_DBG_VARIANTS");
        let listed = |reply: &VariantsReply| match reply {
            VariantsReply::Variants(msubsts) => format!("{} members", msubsts.len()),
            other => format!("{other:?}"),
        };
        let equations = self
            .caches
            .maude_equations
            .get_or_init(|| crate::lean_unification::module_equations(&self.sig));
        let generator = || {
            crate::lean_unification::maude_variants(
                theory,
                self.maude_ranks(),
                equations,
                mt,
                self.reference.maude_variants_fuel,
                self.reference.maude_variants_work,
            )
            .map_err(|e| self.lean_error(e))
        };
        #[cfg(test)]
        let ask = self.reference.proved_maude_variants;
        #[cfg(not(test))]
        let ask = true;
        let mut proved_gave_up = None;
        // On a table the certifier did not accept, the export's family is
        // complete only on the theory author's premise that the equations
        // are convergent. A raw proved-only session takes no answer on that
        // premise (see `proved_reduce`): its own route answers.
        let premise = self.backend != AlgebraBackend::ProvedOnly || self.theory_fallback;
        if ask
            && let Some(table) = self.reduction_table()?
            && (premise || table.certified())
        {
            let started = std::time::Instant::now();
            let reply = crate::lean_unification::proved_maude_variants(
                &table,
                self.maude_ranks(),
                equations,
                mt,
                self.reference.maude_variants_fuel,
                self.reference.maude_variants_work,
            )
            .map_err(|e| self.lean_error(e))?;
            if trace {
                eprintln!(
                    "[variants] proved Maude listing: {} after {} ms; query {t}",
                    listed(&reply),
                    started.elapsed().as_millis()
                );
            }
            match reply {
                VariantsReply::Variants(msubsts) => {
                    // For a comparison of the two listings on a corpus: the
                    // generator's listing of the same request.
                    if tamarin_utils::env_gate!("TAM_DBG_MAUDE_VARIANTS_COMPARE") {
                        let same = generator()? == VariantsReply::Variants(msubsts.clone());
                        eprintln!(
                            "[variants] proved and proposed listings {}; query {t}",
                            if same { "agree" } else { "differ" }
                        );
                    }
                    let origin = if table.certified() {
                        Origin::Proved
                    } else {
                        Origin::Assumed
                    };
                    return Ok(MaudeVariantsMemo {
                        proved_gave_up,
                        verdict: MaudeVariants::Proved(Arc::new(msubsts), origin),
                    });
                }
                VariantsReply::GaveUp(reason) => {
                    let reason = reason.unwrap_or(GaveUp::Other);
                    proved_gave_up = Some(reason);
                    if reason == GaveUp::Exhausted {
                        return Ok(MaudeVariantsMemo {
                            proved_gave_up,
                            verdict: MaudeVariants::Exhausted,
                        });
                    }
                }
                VariantsReply::Unencodable => {}
            }
        }
        // Proved-only takes no family the generator proposes: its own route
        // answers instead.
        if self.backend == AlgebraBackend::ProvedOnly {
            return Ok(MaudeVariantsMemo {
                proved_gave_up,
                verdict: if proved_gave_up.is_some() {
                    MaudeVariants::Unproposed
                } else {
                    MaudeVariants::Declined
                },
            });
        }
        let started = std::time::Instant::now();
        let reply = generator()?;
        if trace {
            eprintln!(
                "[variants] Maude's listing: {} after {} ms; query {t}",
                listed(&reply),
                started.elapsed().as_millis()
            );
        }
        let verdict = match reply {
            VariantsReply::Variants(msubsts) => MaudeVariants::Proposed(Arc::new(msubsts)),
            VariantsReply::GaveUp(_) => MaudeVariants::GaveUp,
            VariantsReply::Unencodable => MaudeVariants::Declined,
        };
        Ok(MaudeVariantsMemo {
            proved_gave_up,
            verdict,
        })
    }

    /// Native's own route for a request no specialised solver and no bounded
    /// search answered, on a session started for a Tamarin theory: the
    /// theory author's premise is that the equations are convergent and have
    /// the finite variant property, which the certifier did not establish.
    /// Folding variant narrowing proposes the family within the bound
    /// [`NATIVE_VARIANTS_WORK`]; the caller uses it only once the checker
    /// accepted it. A search that does not finish within the bound fails the
    /// session ([`Self::unfinished_variants`]): no partial family is used.
    /// A kind-level query, and a table outside the folding search, go to
    /// `reference`, the general export, which has neither a work bound nor
    /// an interrupt: one of its calls on `merge(x, merge(x, r)) = merge(x, r)`
    /// with `merge(x, x) = x` did not return within two minutes, where
    /// folding lists the five variants in 19 ms.
    #[cfg(feature = "lean-unification")]
    fn premise_variants(
        &self,
        t: &LNTerm,
        reference: impl FnOnce() -> Result<
            (crate::lean_unification::Outcome, VariantRoute),
            crate::lean_unification::Error,
        >,
    ) -> Result<(crate::lean_unification::Outcome, VariantRoute), MaudeError> {
        use crate::lean_unification::{Error, Outcome};
        if !crate::lean_unification::kind_level(t)
            && let Some(theory) = self.native_rules()
        {
            if tamarin_utils::env_gate!("TAM_DBG_VARIANTS") {
                eprintln!("[variants] solver fold (theory premise)");
            }
            match theory.fold_variants(
                &self.sig,
                t,
                self.reference.variant_check_search,
                self.reference.native_variants_work,
            ) {
                Ok(Outcome::Complete(family)) => {
                    let family = theory
                        .maude_listing(&self.sig, t, family)
                        .map_err(|error| self.lean_error(error))?;
                    return Ok((Outcome::Complete(family), VariantRoute::GeneralExport));
                }
                Ok(Outcome::Unsupported) => {}
                Err(error @ (Error::VariantSearchBudget { .. } | Error::SearchBudget { .. })) => {
                    return Err(self.unfinished_variants(t, &error));
                }
                Err(error) => return Err(self.lean_error(error)),
            }
        }
        reference().map_err(|error| self.lean_error(error))
    }

    /// [`Self::checked_family`] for a family listed under the theory
    /// author's premise ([`Self::premise_variants`]). A family the checker
    /// rejects is not complete for the equations, so the premise does not
    /// hold for them, and the error says so.
    #[cfg(feature = "lean-unification")]
    fn premise_family(
        &self,
        t: &LNTerm,
        family: &[Vec<(crate::lterm::LVar, LNTerm)>],
    ) -> Result<(Origin, bool), MaudeError> {
        match self.check_family(t, family)? {
            Ok(accepted) => Ok(accepted),
            Err(refused @ crate::lean_unification::Error::RejectedVariants { .. }) => {
                Err(self.caches.fail(|| {
                    NativeFailure::Runtime(format!(
                        "{VARIANTS_FAILED} {t}: {refused}, family of {} members \
                         listed on the premise that the equations are convergent and have the \
                         finite variant property. The equations may not be convergent or \
                         AC-coherent; check the equations that Tamarin flags with a Subterm \
                         Convergence or AC Coherence warning. No incomplete set of variants \
                         was used",
                        family.len()
                    ))
                }))
            }
            Err(refused) => Err(self.caches.fail(|| {
                NativeFailure::Runtime(format!(
                    "{refused}; query {t}, family of {} members",
                    family.len()
                ))
            })),
        }
    }

    /// Fail the session because native's own variant search for `t` did not
    /// finish within its bound (`error`).
    #[cfg(feature = "lean-unification")]
    fn unfinished_variants(
        &self,
        t: &LNTerm,
        error: &crate::lean_unification::Error,
    ) -> MaudeError {
        use crate::lean_unification::Error;
        let stopped = match error {
            Error::SearchBudget { work, .. } => format!(
                "one call of the search was stopped after {work} search steps \
                 ({VARIANT_CHECK_SEARCH} sets the bound, 0 removes it)"
            ),
            Error::VariantSearchBudget { work } => format!(
                "the search did not finish within {work} narrowing sites \
                 ({NATIVE_VARIANTS_WORK} sets the bound, 0 removes it)"
            ),
            other => other.to_string(),
        };
        self.caches.fail(|| {
            NativeFailure::Runtime(format!(
                "{VARIANTS_UNFINISHED} {t}: {stopped}. The equational theory \
                 may lack the finite variant property; check the equations that Tamarin flags \
                 with a Subterm Convergence or AC Coherence warning. No incomplete set of \
                 variants was used"
            ))
        })
    }

    /// Get one fresh substitution per variant. The native constructor path
    /// returns the identity as an empty substitution. Maude may spell it out
    /// with independent same-sort fresh variables. Each Maude answer has its
    /// own local witness scope.
    pub fn variants(
        &self,
        t: &LNTerm,
    ) -> Result<Vec<Vec<(crate::lterm::LVar, LNTerm)>>, MaudeError> {
        self.check_backend_status()?;
        cancellation::check()?;
        // Native hands every request to the same route: the Maude backend
        // sends each one to Maude. Proved-only asks the same contract export
        // first, and nothing else on that route.
        #[cfg(feature = "lean-unification")]
        if !self.backend.uses_maude()
            && !self.reference.variants
            && let Some(answers) = self.variants_as_maude(t)?
        {
            return Ok(answers);
        }
        #[cfg(feature = "lean-unification")]
        if !self.backend.uses_maude() {
            use crate::lean_unification::Outcome;
            // The general export lists a family for any table. It is a
            // proposal that the checker has yet to accept.
            let reference = || {
                if tamarin_utils::env_gate!("TAM_DBG_VARIANTS") {
                    eprintln!("[variants] solver general_export");
                }
                crate::lean_unification::variants_for_convergent_theory(&self.sig, t).map(|rows| {
                    (
                        rows.map_or(Outcome::Unsupported, Outcome::Complete),
                        VariantRoute::GeneralExport,
                    )
                })
            };
            let (result, route) = if self.reference.variants {
                reference().map_err(|error| self.lean_error(error))?
            } else {
                // A table the certifier accepted is canonical and has the
                // finite variant property.
                let finite_variants = || {
                    matches!(
                        self.reduction_table(),
                        Ok(Some(table)) if table.certified()
                    )
                };
                match self
                    .bounded_variants(&self.sig, t, finite_variants)
                    .map_err(|error| self.lean_error(error))?
                {
                    (Outcome::Unsupported, _) if self.theory_fallback => {
                        self.premise_variants(t, reference)?
                    }
                    other => other,
                }
            };
            if let crate::lean_unification::Outcome::Complete(answers) = result {
                #[cfg(test)]
                let answers = {
                    let mut answers = answers;
                    if let Some(tamper) = self.reference.tamper_variants {
                        tamper(&mut answers);
                    }
                    answers
                };
                self.caches.provenance.record_route(route);
                // Every family, whichever solver or Lean search listed it,
                // is used only as a certificate that the checker accepted: a
                // refusal returns here, before the family.
                let (origin, cached) = if route == VariantRoute::GeneralExport {
                    self.premise_family(t, &answers)?
                } else {
                    self.checked_family(t, &answers)?
                };
                if cached {
                    self.caches
                        .provenance
                        .record_cached(Asked::Variants, origin);
                } else {
                    self.caches.provenance.record(Asked::Variants, origin);
                }
                trace_variant_family(t, &answers);
                return Ok(answers);
            }
        }
        self.require_maude("variant generation")?;
        let mut ctx = ConvCtx::new();
        let mt = lterm_to_mterm_global(t, &mut ctx);
        let mut cmd = b"get variants in MSG : ".to_vec();
        pp_mterm_into(&mt, &mut cmd);
        cmd.extend_from_slice(b" .\n");
        // Raw-reply memo (see `SharedMaudeCaches::reply`): `get variants in MSG` replies are
        // command-local and deterministic, and each variant is back-converted
        // on its own `ctx` clone below, so a cached reply is consumed exactly
        // like a fresh one.  This is the biggest single lever on variant-heavy
        // theories (Joux re-issues the same expensive `get variants` twice —
        // once in the derivcheck phase, once at main close).
        let reply = self.execute_memo(&cmd, ctx.variable_bound(), Asked::Variants, |s| {
            s.var_count += 1
        })?;
        let msubsts = maude_parse::parse_variants_reply_with_sig(&reply, &self.sig)?;
        let mut out = Vec::with_capacity(msubsts.len());
        // HS-faithful: each variant's back-conversion uses a fresh ctx
        // clone.  Mirrors HS `msubstToLSubstVFresh` (Maude/Types.hs)
        // where each call to `runBackConversion (...) bindings` runs
        // `evalBindT back bindings` with the same INITIAL bindings —
        // augmentations to the binding map are per-call.
        //
        // Without this, the shared `ctx.inverse` causes
        // `MaudeLit::FreshVar(N, sort)` to collide between variants —
        // variant 1's `#1:Msg` and variant 2's `%1:Msg` both parse to
        // `FreshVar(1, Msg)` (`maude_parse.rs::parse_term` collapses
        // # and %) and the second lookup returns the first's LVar.
        //
        // HS-faithful: variant back-conversion uses hint "x" unconditionally
        // (Maude/Types.hs), NOT the perform_split-motivated
        // name-preserve path used by `unify`/`match`.  The variants flow
        // into `composeVFresh`+`pracVariants` rendering; using "x" here
        // matches both HS's printed `~k = ~x.5` form AND HS's variant
        // ordering after the per-variant Ord sort (Ord LVar = idx <> sort
        // <> name puts `~x.N` AFTER same-idx `~na.N`/`~nb.N`).
        for ms in &msubsts {
            let mut variant_ctx = ctx.clone();
            out.push(msubst_to_lnsubst_unify(ms, &mut variant_ctx)?);
        }
        trace_variant_family(t, &out);
        Ok(out)
    }
}

/// `TAM_DBG_UNIFY=1` prints every unification request with its answers as
/// they are handed to the caller, for comparing the two backends.
fn trace_unifiers(eqs: &[Equal<LNTerm>], answers: &[Vec<(crate::lterm::LVar, LNTerm)>]) {
    if !tamarin_utils::env_gate!("TAM_DBG_UNIFY") {
        return;
    }
    let mut text = String::from("[unify] query");
    for eq in eqs {
        text.push_str(&format!(" {} =? {} ;", eq.lhs, eq.rhs));
    }
    text.push_str(&format!("\n[unify] answers {}\n", answers.len()));
    for answer in answers {
        text.push_str("[unify] answer");
        for (variable, image) in answer {
            text.push_str(&format!(" {variable} := {image} ;"));
        }
        text.push('\n');
    }
    eprint!("{text}");
}

/// The Maude backend's decoding of a `get variants` reply: each variant on
/// its own clone of the request's context `ctx`.
#[cfg(feature = "lean-unification")]
fn decode_variants(
    msubsts: &[MSubst],
    ctx: &ConvCtx,
) -> Result<Vec<Vec<(crate::lterm::LVar, LNTerm)>>, MaudeError> {
    msubsts
        .iter()
        .map(|ms| msubst_to_lnsubst_unify(ms, &mut ctx.clone()))
        .collect()
}

/// `TAM_DBG_VARIANTS=1` prints every variant family as it is handed to the
/// caller, one member per line, for comparing the two backends.
fn trace_variant_family(query: &LNTerm, family: &[Vec<(crate::lterm::LVar, LNTerm)>]) {
    if !tamarin_utils::env_gate!("TAM_DBG_VARIANTS") {
        return;
    }
    let mut text = format!(
        "[variants] query {query}\n[variants] members {}\n",
        family.len()
    );
    for member in family {
        text.push_str("[variants] member");
        for (variable, image) in member {
            text.push_str(&format!(" {variable} := {image} ;"));
        }
        text.push('\n');
    }
    eprint!("{text}");
}

/// Why proved-only did not ask the check about native's family of unifiers.
#[cfg(feature = "lean-unification")]
enum Unchecked {
    /// A member binds a variable outside the request or has a term outside
    /// the theory, or the rows do not read back to the family
    /// ([`crate::lean_unification::Proposal`]).
    Unencodable,
    /// It has more rows than [`crate::lean_unification::UNIFY_CHECK_ROWS`].
    TooLarge,
}

/// Say on stderr, under `TAM_DBG_UNIFY_CHECK`, that native's family
/// `native` of unifiers of `eqs` could not be written for the check, and
/// which family answered instead.
#[cfg(feature = "lean-unification")]
fn report_unencodable(
    eqs: &[Equal<LNTerm>],
    native: &crate::lean_unification::Substitutions,
    proved: &crate::lean_unification::Substitutions,
) {
    if !tamarin_utils::env_gate!("TAM_DBG_UNIFY_CHECK") {
        return;
    }
    let family = |family: &crate::lean_unification::Substitutions| {
        family
            .iter()
            .map(|member| {
                let bindings: Vec<_> = member.iter().map(|(v, t)| format!("{v} ~> {t}")).collect();
                format!("{{{}}}", bindings.join(", "))
            })
            .collect::<Vec<_>>()
            .join(" ")
    };
    eprintln!(
        "[UNIFY_CHECK] native's unifiers not written for the check: {} for {}; proved {}",
        family(native),
        unify_request_text(eqs),
        family(proved),
    );
}

/// A unification request as one line, for a diagnostic.
#[cfg(feature = "lean-unification")]
fn unify_request_text(eqs: &[Equal<LNTerm>]) -> String {
    eqs.iter()
        .map(|eq| format!("{} =? {}", eq.lhs, eq.rhs))
        .collect::<Vec<_>>()
        .join(" /\\ ")
}

/// The answer of the Maude backend to a request its free unifier solves
/// alone, with the free unifier `factored`: the composition of the empty
/// fresh substitution with it. `composeVFresh` gives aliases shared fresh
/// images, as `apply_eq_store` expects.
fn free_composition(
    factored: &crate::subst::Subst<crate::lterm::Name, crate::lterm::LVar>,
) -> Vec<(crate::lterm::LVar, LNTerm)> {
    let identity = crate::subst_vfresh::LNSubstVFresh::empty();
    crate::subst_vfresh::compose_vfresh(&identity, factored).to_list()
}

/// Convert residual witnesses into the caller's scope and compose with the
/// free substitution obtained by factoring the original equations.
fn compose_residual_arms(
    arms: Vec<Vec<(crate::lterm::LVar, LNTerm)>>,
    factored: &crate::subst::Subst<crate::lterm::Name, crate::lterm::LVar>,
) -> Vec<Vec<(crate::lterm::LVar, LNTerm)>> {
    arms.into_iter()
        .map(|arm| {
            let fresh = crate::subst_vfresh::LNSubstVFresh::from_list(arm).remove_renamings();
            crate::subst_vfresh::compose_vfresh(&fresh, factored).to_list()
        })
        .collect()
}

/// The solver's fresh supply.  HS `Reduction` is
/// `StateT System (FreshT (DisjT (Reader ProofContext)))` (Reduction.hs)
/// and `Control.Monad.Fresh` re-exports the FAST `FreshT`
/// (Control/Monad/Fresh.hs), so the name is ignored and both methods draw
/// from the one counter (Control/Monad/Fresh/Class.hs).
impl MonadFresh for &MaudeHandle {
    fn fresh_ident(&mut self, _name: &str) -> u64 {
        self.reserve_idxs(1)
    }

    fn fresh_idents(&mut self, k: u64) -> u64 {
        self.reserve_idxs(k)
    }
}

/// One-letter sort tag for synthesizing skolem constant names.
fn sort_tag(s: crate::lterm::LSort) -> &'static str {
    use crate::lterm::LSort;
    match s {
        LSort::Msg => "M",
        LSort::Pub => "P",
        LSort::Fresh => "F",
        LSort::Node => "N",
        LSort::Nat => "T",
    }
}

/// Build a conjunction-equation Maude command: `<prefix>lhs =? rhs /\ ... .\n`.
/// Each side is converted via `lterm_to_mterm_global` threading the shared
/// `ctx`, so one wire encoding serves the whole conjunction.
fn build_conj_eqs_cmd(prefix: &[u8], eqs: &[Equal<LNTerm>], ctx: &mut ConvCtx) -> Vec<u8> {
    let mut cmd = prefix.to_vec();
    for (i, (lm, rm)) in conj_eqs_mterms(eqs, ctx).iter().enumerate() {
        if i > 0 {
            cmd.extend_from_slice(b" /\\ ");
        }
        pp_mterm_into(lm, &mut cmd);
        cmd.extend_from_slice(b" =? ");
        pp_mterm_into(rm, &mut cmd);
    }
    cmd.extend_from_slice(b" .\n");
    cmd
}

/// The terms of [`build_conj_eqs_cmd`]: each equation's sides converted in
/// turn, left side first, with the shared `ctx`.
fn conj_eqs_mterms(eqs: &[Equal<LNTerm>], ctx: &mut ConvCtx) -> Vec<(MTerm, MTerm)> {
    eqs.iter()
        .map(|eq| {
            let lm = lterm_to_mterm_global(&eq.lhs, ctx);
            let rm = lterm_to_mterm_global(&eq.rhs, ctx);
            (lm, rm)
        })
        .collect()
}

/// Decode the parsed reply `msubsts` of a `unify` command whose terms were
/// converted with `ctx`, and compose each unifier with the free unifier
/// `factored`: the Maude backend's decoding of Maude's reply, which native
/// also applies to the reply of the port of Maude's algorithm.
fn decode_unify_reply(
    msubsts: &[MSubst],
    ctx: &ConvCtx,
    factored: &crate::subst::Subst<crate::lterm::Name, crate::lterm::LVar>,
) -> Result<Vec<Vec<(crate::lterm::LVar, LNTerm)>>, MaudeError> {
    // HS `avoid (M.elems bindings)` (`runBackConversion`,
    // Term/Maude/Types.hs, via
    // LTerm.hs `avoid = maybe 0 (succ . snd) . boundsVarIdx`):
    // the witness fresh-supply floor is the max idx over ALL of the
    // query's own binding vars — i.e. the vars of `maude_eqs`, which
    // `lterm_to_mterm_global` has registered in `ctx`'s inverse map.
    // This is the ONLY input to witness numbering: HS injects NO
    // system-wide avoid (there is no HS `avoid` parameter on unify), so
    // neither do we.  Each reply arm is converted below in this SAME
    // local scope, never reading or advancing `self`'s session counter.
    let mut input_max = 0u64;
    for lit in ctx.bindings().values() {
        if let crate::vterm::Lit::Var(lv) = lit
            && lv.idx > input_max
        {
            input_max = lv.idx;
        }
    }
    let mut out = Vec::with_capacity(msubsts.len());
    // HS-faithful per-unifier conversion (Term/Maude/Process.hs
    // + Term/Maude/Types.hs).  HS does:
    //   map (msubstToLSubstVFresh bindings) <$> parseUnifyReply ...
    // where each `msubstToLSubstVFresh bindings substMaude` calls
    //   runBackConversion (traverse translate substMaude) bindings
    // and `runBackConversion back bindings =
    //   evalBindT back bindings `evalFreshAvoiding` M.elems bindings`.
    //
    // Every unifier conversion gets:
    //   (a) the SAME initial bind-map `bindings` (the toMaude
    //       conversion's output) — no carryover of witness/FreshVar
    //       allocations from one unifier to the next, AND
    //   (b) a fresh supply seeded LOCALLY at `avoid (M.elems bindings)`
    //       = `input_max + 1` — the SAME base per unifier, drawn ONLY
    //       from the query's own vars.  HS reads NO global fresh state
    //       here and writes NONE back: after `evalFreshAvoiding` the
    //       supply is discarded, so a `unifyViaMaude` call is
    //       counter-neutral (the session `MonadFresh` state is
    //       unchanged across it).
    //
    // This per-unifier same-base restart is load-bearing for arm Ord:
    // on Resp_1 / Init_1 / generate_ltk multi-AC arms
    // (UM_wPFS::wPFS_responder_key + JKL_TS2_2008), the Mult arm's
    // witness gets a lower idx than the "everything-equates" arm's
    // because it traverses fewer distinct FreshVars before the equate
    // target, so HS sorts Mult before Equates under the SubstVFresh Ord.
    //
    // Faithful realisation: convert each arm on its OWN clone of the
    // shared `ctx`, seeding the witness supply at the same local
    // `input_max` via `msubst_to_lnsubst_with_avoid`.  The session
    // counter (`self`) is never passed, never read, never advanced —
    // matching HS's pure `evalFreshAvoiding` scope.  Sharing `ctx` (or
    // the counter) across arms would collapse the per-arm idx
    // differences and mis-order the arms (fallback to VALUE-structure
    // Ord).
    for ms in msubsts {
        let mut per_arm_ctx = ctx.clone();
        out.push(msubst_to_lnsubst_with_avoid(
            ms,
            &mut per_arm_ctx,
            input_max,
        )?);
    }
    // HS-faithful `removeRenamings` (Maude/Types.hs): HS's
    // `msubstToLSubstVFresh bindings substMaude` ends with
    // `removeRenamings $ substFromListVFresh slist` — drops every
    // entry whose image is just a Var with no role elsewhere in
    // the substitution (`isRenamedVar` in SubstVFresh.hs).
    // RS's `msubst_to_lnsubst_with_avoid` returns the raw slist without
    // that filter, so it is applied here: left in, the trivial rename
    // entries reach the disjunction's substs as extra node-id bindings
    // and drive spurious `setNodes` collisions.
    Ok(compose_residual_arms(out, factored))
}

/// Build a `match in MSG : <pats> <=? <subjs> .\n` command.  Pattern list on the
/// left (variables may bind), subject list on the right (variables stay rigid), as used
/// by both matchers (see `match_eqs`' doc-comment).  `pp_mterm_list_into` is the
/// shared list formatter.
fn pp_match_cmd(pats: &[MTerm], subjs: &[MTerm]) -> Vec<u8> {
    let mut cmd = b"match in MSG : ".to_vec();
    pp_mterm_list_into(pats, &mut cmd);
    cmd.extend_from_slice(b" <=? ");
    pp_mterm_list_into(subjs, &mut cmd);
    cmd.extend_from_slice(b" .\n");
    cmd
}

/// Build the forward (LVar→skolem `Name`) and reverse (`Name`→LVar) skolem maps
/// for `vars`, assigning synthetic constants in BTreeSet iteration order via
/// `skolem_name`, avoiding every original constant and previously allocated
/// identity. A reserved-looking string alone is not a disjoint namespace.
pub(crate) fn build_skolem_maps<'a>(
    vars: &std::collections::BTreeSet<crate::lterm::LVar>,
    terms: impl IntoIterator<Item = &'a LNTerm>,
) -> Result<
    (
        std::collections::BTreeMap<crate::lterm::LVar, crate::lterm::Name>,
        std::collections::BTreeMap<crate::lterm::Name, crate::lterm::LVar>,
    ),
    MaudeError,
> {
    fn constants(t: &LNTerm, out: &mut std::collections::BTreeSet<crate::lterm::Name>) {
        match t {
            crate::term::Term::Lit(crate::vterm::Lit::Con(name)) => {
                out.insert(*name);
            }
            crate::term::Term::App(_, args) => {
                for arg in args.iter() {
                    constants(arg, out);
                }
            }
            _ => {}
        }
    }
    let mut occupied = std::collections::BTreeSet::new();
    for term in terms {
        constants(term, &mut occupied);
    }
    let mut skolem_map = std::collections::BTreeMap::new();
    let mut reverse = std::collections::BTreeMap::new();
    let mut counter = 0_u64;
    for lv in vars {
        let n = loop {
            let n = skolem_name(counter, lv);
            counter = counter.checked_add(1).ok_or_else(|| {
                MaudeError::Other("rigid matching identity capacity exceeded".into())
            })?;
            if occupied.insert(n) {
                break n;
            }
        };
        skolem_map.insert(*lv, n);
        reverse.insert(n, *lv);
    }
    Ok((skolem_map, reverse))
}

/// Un-skolemize the range of each binding in `sub`, mapping synthetic
/// constants back to their original LVars via `reverse`.  Used by
/// `match_eqs_skolemize_both`'s result loop.
fn unskolemize_subst(
    sub: Vec<(crate::lterm::LVar, LNTerm)>,
    reverse: &std::collections::BTreeMap<crate::lterm::Name, crate::lterm::LVar>,
) -> Vec<(crate::lterm::LVar, LNTerm)> {
    sub.into_iter()
        .map(|(lv, lt)| (lv, unskolemize(&lt, reverse)))
        .collect()
}

/// Build the synthetic skolem-constant `Name` for a free/subject `LVar`
/// `lv`, using `counter` to keep the id unique across one match call.
///
/// The constant must round-trip through Maude with the SAME order-sorted
/// behaviour HS gives a `SkConst`, whose sort is `lvarSort v`
/// (`sortOfSkol`, Guarded.hs) — i.e. the variable's *own* sort, which may be
/// `Msg`.  Maude's `match A <=? B` requires the pattern's declared sort
/// to be a supersort of the subject's, so encoding a `Msg`-sorted
/// subject variable as `Pub` (a strict subsort of `Msg`) would let it
/// match a `Pub` pattern position that HS would reject — an over-match
/// that can change `--prove` results.
///
/// `NameTag` has no `Msg` variant, and adding one would break the many
/// exhaustive `match`es on it across other crates.  Instead we carry a
/// `Msg`-sorted skolem as a `NameTag::Pub` `Name` whose id begins with
/// `maude_types::SKOLEM_MSG_PREFIX`; `maude_types::sort_of_name`
/// recognises that sentinel and reports `LSort::Msg`, so the emitted
/// Maude constant is `c(i)` (op `c : Nat -> Msg`) rather than `p(i)`.
/// For every other sort the matching `NameTag` already yields the right
/// Maude sort directly.
fn skolem_name(counter: u64, lv: &crate::lterm::LVar) -> crate::lterm::Name {
    use crate::lterm::{LSort, Name, NameTag};
    // Every sort shares the `<prefix><counter>_<name>_<idx>_<sortTag>` id
    // layout, so distinct LVars stay distinct; only `Msg` swaps the prefix
    // for the sentinel `sort_of_name` decodes back to `LSortMsg`.
    let (tag, prefix) = match lv.sort {
        LSort::Msg => (NameTag::Pub, crate::maude_types::SKOLEM_MSG_PREFIX),
        LSort::Pub => (NameTag::Pub, "__sk"),
        LSort::Fresh => (NameTag::Fresh, "__sk"),
        LSort::Nat => (NameTag::Nat, "__sk"),
        LSort::Node => (NameTag::Node, "__sk"),
    };
    let id = format!(
        "{}{}_{}_{}_{}",
        prefix,
        counter,
        lv.name,
        lv.idx,
        sort_tag(lv.sort)
    );
    Name::new(tag, id)
}

/// Walk an `LNTerm` and replace any `Lit::Con(name)` whose `name` is in
/// `reverse` with the corresponding original `Lit::Var(lv)`.  Used to
/// un-skolemize match results from `match_eqs_skolemize_both`. Rebuild AC/C
/// applications canonically: replacing constants with variables changes ordering.
pub(crate) fn unskolemize(
    t: &LNTerm,
    reverse: &std::collections::BTreeMap<crate::lterm::Name, crate::lterm::LVar>,
) -> LNTerm {
    use crate::vterm::Lit;
    match t {
        crate::term::Term::Lit(Lit::Con(n)) => {
            if let Some(lv) = reverse.get(n) {
                crate::term::Term::Lit(Lit::Var(*lv))
            } else {
                t.clone()
            }
        }
        crate::term::Term::App(sym, args) => {
            let new_args: Vec<LNTerm> = args.iter().map(|a| unskolemize(a, reverse)).collect();
            crate::term::f_app(*sym, new_args)
        }
        _ => t.clone(),
    }
}

/// Collect every free `LVar` in `t` whose `(name, idx)` is NOT in
/// `pattern_vars`, appending into `out`.  `match_eqs_skolemize_both` calls
/// it once per side.
fn collect_free_non_pattern_vars(
    t: &LNTerm,
    pattern_vars: &std::collections::BTreeSet<(&'static str, u64)>,
    out: &mut std::collections::BTreeSet<crate::lterm::LVar>,
) {
    use crate::vterm::Lit;
    match t {
        crate::term::Term::Lit(Lit::Var(lv)) if !pattern_vars.contains(&(lv.name, lv.idx)) => {
            out.insert(*lv);
        }
        crate::term::Term::App(_, args) => {
            for a in args.iter() {
                collect_free_non_pattern_vars(a, pattern_vars, out);
            }
        }
        _ => {}
    }
}

/// Rewrite `t`, replacing each `LVar` bound in `map` with its synthetic
/// skolem `Con` constant (leaving all other subterms untouched).  Shared
/// by `match_eqs_skolemize_both`.
fn rewrite_skolem(
    t: &LNTerm,
    map: &std::collections::BTreeMap<crate::lterm::LVar, crate::lterm::Name>,
) -> LNTerm {
    use crate::vterm::Lit;
    match t {
        crate::term::Term::Lit(Lit::Var(lv)) => {
            if let Some(n) = map.get(lv) {
                crate::term::Term::Lit(Lit::Con(*n))
            } else {
                t.clone()
            }
        }
        crate::term::Term::App(sym, args) => {
            let new_args: Vec<LNTerm> = args.iter().map(|a| rewrite_skolem(a, map)).collect();
            crate::term::Term::App(*sym, new_args.into())
        }
        _ => t.clone(),
    }
}

/// Haskell constructs a map in `msubstToLSubstVFree`. Source refinement
/// traverses it in ascending variable order via `substToList`.
fn order_match_bindings(bindings: &mut [(crate::lterm::LVar, LNTerm)]) {
    bindings.sort_unstable_by_key(|(variable, _)| *variable);
}

/// Decode in wire order, then present the directional match in domain order.
fn msubst_to_lnsubst(
    ms: &MSubst,
    ctx: &mut ConvCtx,
) -> Result<Vec<(crate::lterm::LVar, LNTerm)>, MaudeError> {
    let mut bindings = msubst_to_lnsubst_with_avoid(ms, ctx, 0)?;
    order_match_bindings(&mut bindings);
    Ok(bindings)
}

/// Decode the witness-bearing variant substitution in wire order.
fn msubst_to_lnsubst_unify(
    ms: &MSubst,
    ctx: &mut ConvCtx,
) -> Result<Vec<(crate::lterm::LVar, LNTerm)>, MaudeError> {
    msubst_to_lnsubst_with_avoid(ms, ctx, 0)
}

// Whether one unification request of the Maude backend reached Maude or its
// reply memo, on the calling thread.
thread_local! {
    static UNIFY_TRACE: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
    static LAST_UNIFY_ORIGIN: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
}
const TRACE_MAUDE: u8 = 1;
const TRACE_MAUDE_CACHED: u8 = 2;
/// On native, the proved unifier answered the delayed equations afresh or
/// from a memo.
const TRACE_NATIVE: u8 = 4;
const TRACE_NATIVE_CACHED: u8 = 8;

fn trace_unify(engine: u8) {
    UNIFY_TRACE.set(UNIFY_TRACE.get() | engine);
}

/// The origin recorded for the unification that just finished on this thread.
fn last_unify_origin() -> Origin {
    let trace = LAST_UNIFY_ORIGIN.get();
    if trace & (TRACE_MAUDE | TRACE_MAUDE_CACHED) != 0 {
        Origin::Maude
    } else if trace & (TRACE_NATIVE | TRACE_NATIVE_CACHED) != 0 {
        Origin::NativeRust
    } else {
        Origin::SharedRust
    }
}

/// A request without tuple wrappers is answered by the total-match export
/// alone. With wrappers, Rust first unpacks them through a separate kernel,
/// which counts as a composition.
#[cfg(feature = "lean-unification")]
fn match_origin(oriented: &[Equal<LNTerm>]) -> Origin {
    if crate::lean_unification::is_single_export(oriented) {
        Origin::Proved
    } else {
        Origin::NativeRust
    }
}

/// The witness names the Maude backend gives the unifiers of the proved
/// export, or `None` when they cannot be the composition that backend
/// builds. See [`crate::unifier_presentation`].
#[cfg(feature = "lean-unification")]
fn spelling_as_maude(
    sig: &MaudeSig,
    eqs: &[Equal<LNTerm>],
    family: &crate::lean_unification::Unifiers,
) -> Result<Option<Vec<crate::unifier_presentation::Spelling>>, crate::lean_unification::Error> {
    let Some((factored, residual)) = factor_unification(sig, eqs) else {
        // No unifier of the free part: no composition, unless the family is
        // empty too.
        let none = family.views(|_| false)?.is_empty();
        return Ok(none.then(Vec::new));
    };
    // Only the engine's part of an answer is looked at as terms: the images
    // of the variables of the delayed equations.
    let mut engine: tamarin_utils::FastSet<crate::lterm::LVar> = Default::default();
    for eq in &residual {
        use crate::lterm::HasFrees;
        eq.lhs.for_each_free(&mut |v| {
            engine.insert(*v);
        });
        eq.rhs.for_each_free(&mut |v| {
            engine.insert(*v);
        });
    }
    let views = if engine.is_empty() {
        family.views(|_| false)?
    } else {
        family.views(|v| engine.contains(v))?
    };
    if views.is_empty() {
        return Ok(Some(Vec::new()));
    }
    Ok(crate::unifier_presentation::present(
        factored, &residual, &views,
    ))
}

/// Convert one Maude reply substitution to `[(LVar, LNTerm)]`, minting
/// witness idxs in a PURE per-call scope — the faithful port of HS's
/// `msubstToLSubstVFresh bindings` / `msubstToLSubstVFree bindings`, whose
/// `runBackConversion (...) bindings =
///  evalBindT (...) bindings `evalFreshAvoiding` M.elems bindings`
/// (Term/Maude/Types.hs) seeds the fresh supply at
/// `avoid (M.elems bindings)` and reads/writes NO global fresh state.
///
/// `avoid_max` is the caller's `avoid (M.elems bindings)` value (max idx
/// over the query's own binding vars); the witness supply starts at
/// `avoid_max + 1`.  There is deliberately no `MaudeHandle` here: witness
/// numbering must be counter-neutral so that a `unify`/`match` call leaves
/// the session `MonadFresh` state unchanged, exactly as HS's pure
/// `evalFreshAvoiding` scope does.
fn msubst_to_lnsubst_with_avoid(
    ms: &MSubst,
    ctx: &mut ConvCtx,
    avoid_max: u64,
) -> Result<Vec<(crate::lterm::LVar, LNTerm)>, MaudeError> {
    let mut out = Vec::with_capacity(ms.len());
    // HS `avoid (M.elems bindings) = maybe 0 (succ . snd) . boundsVarIdx`
    // (LTerm.hs): the local fresh supply starts just above the max
    // idx among the query's own binding vars.  `avoid_max` already carries
    // that max (the caller scans ALL of `ctx`'s Var bindings, not just
    // `x`-named ones), so `avoid_max + 1` is the HS seed; the extra scan
    // below is a defensive floor for any `x`-named binding.
    let mut next: u64 = {
        let mut n = avoid_max.saturating_add(1);
        for lit in ctx.bindings().values() {
            if let crate::vterm::Lit::Var(lv) = lit
                && lv.name == "x"
                && lv.idx >= n
            {
                n = lv.idx.saturating_add(1);
            }
        }
        n
    };
    // Fresh witness IDs follow their first occurrence during back-conversion.
    for ((sort, idx), mt) in ms {
        let lv = crate::maude_types::substitute_lookup_var(ctx, *sort, *idx).ok_or_else(|| {
            MaudeError::Other(format!("no binding for Maude variable x{}:{:?}", idx, sort))
        })?;
        // HS-faithful: HS's `msubstToLSubstVFresh` (Maude/Types.hs)
        // UNCONDITIONALLY uses `"x"` as the name hint for Maude-introduced
        // witnesses inside `eqsConj` substitutions.  The commented-out
        // alternative branch at Maude/Types.hs (preserve domain
        // name for `xi → xj` renames) is explicitly marked "seems wrong".
        let name_hint: &str = "x";
        let t = mterm_to_lnterm(mt, ctx, name_hint, &mut next);
        out.push((lv, t));
    }
    Ok(out)
}

mod pool;
pub use pool::{MaudeLease, MaudePool, OwnedPooledMaude, PooledMaude};

#[cfg(test)]
#[path = "maude_proc_tests.rs"]
mod tests;

#[cfg(all(test, feature = "lean-unification"))]
#[path = "lean_unification_integration_tests.rs"]
mod lean_integration_tests;

#[cfg(all(test, feature = "lean-unification"))]
#[path = "lean_ac_feasibility_tests.rs"]
mod ac_feasibility_tests;
