// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! In-memory store of loaded theories, mirroring Haskell `TheoryMap`.
//!
//! Indexed by integer (1-based, matching Haskell's behaviour) — the
//! frontend reads/writes these indices in URLs like
//! `/thy/trace/<idx>/main/...`.
//!
//! The closed theory is what [`ProofState::new`] builds the
//! live prover session from, what the web renderers print, and what the
//! accessor helpers (lemma list, restriction count, …) read.
//!
//! Concurrency: `parking_lot::Mutex` protects only short store operations;
//! proof mutations and other blocking prover work run outside it through
//! `tokio::task::spawn_blocking`.

use parking_lot::Mutex;
use std::collections::BTreeMap;
use std::fmt;
use std::path::PathBuf;
use std::sync::Arc;
use tamarin_utils::cancellation::Cancelled;
use tamarin_utils::parallel::SharedOnce;

use chrono::{DateTime, Local};

use crate::handlers::proof_tree::ProofState;

/// One loaded theory with bookkeeping.
#[derive(Clone)]
pub struct TheoryEntry {
    /// Stable index used in URLs.  Set by `TheoryStore::insert`.
    pub idx: usize,
    /// The closed theory (HS `closeThy`, which every web load runs) — the
    /// accessor helpers' source and the theory the lazily built
    /// [`ProofState`] proves. Shared, so the entry clones cheaply.
    pub typed_theory: tamarin_theory::closed_theory::ClosedTheory,
    /// The signature every Maude process for this theory loads its module
    /// from, taken before the load joins `check_close_intr_rule`'s verdicts
    /// into [`typed_theory`](Self::typed_theory)'s signature.  A symbol's NDC
    /// state is part of its Maude operator name, while the signature's rewrite
    /// rules and the theory's terms keep their untagged symbols, so a module
    /// built from the joined signature declares operators nothing else names.
    pub prover_maude_sig: Arc<tamarin_term::maude_sig::MaudeSig>,
    /// The prover session's cut strategy, resolved at load time.
    pub cut: tamarin_theory::constraint::solver::context::CutStrategy,
    /// Where the theory came from.
    pub origin: TheoryOrigin,
    /// Load time for the UI.
    pub loaded_at: DateTime<Local>,
    /// True for the originally loaded copy (vs. ones produced by edits).
    pub primary: bool,
    /// The theory's wellformedness report, computed at load time by the
    /// same pipeline `--prove` runs (`theory_io::load_from_source`, mirroring
    /// `run.rs`'s `checkWellformedness`).  This is the single source of truth
    /// for both wellformedness renderings: the `/* WARNING: ... */` comment in
    /// the `source`/`message` routes (`format_wf_block`) and the
    /// `<div class="wf-warning">` header banner in the `help`/`overview` routes
    /// (`theory_io::make_wf_errors_html`, HS `errorsHtml`).  Empty ⇒ no
    /// warnings (theory is well-formed).
    pub wf_report: Arc<[tamarin_theory::wellformedness::WfError]>,
    /// The NDC-checked intruder rules shared with the theory's proof session.
    pub ndc_cache: tamarin_theory::constraint::solver::context::IntrRuleCache,
    /// A detached/materialized proof state. Stored entries always keep this
    /// `None`: their generation cell is the sole authoritative proof owner.
    /// Materialized snapshots attach that generation's state here so existing
    /// rendering and detached-edit code can consume one self-contained value.
    pub proof_state: Option<Arc<ProofState>>,
}

impl TheoryEntry {
    /// The materialized proof state. Every route that renders or edits a
    /// proof reads an entry from [`TheoryStore::materialized_snapshot`] or
    /// [`TheoryStore::detached_fork`], which always attach one.
    pub fn proof(&self) -> &Arc<ProofState> {
        self.proof_state
            .as_ref()
            .expect("materialized entries always have a proof state")
    }
}

/// Lightweight data needed by the theory index page.
pub struct TheorySummary {
    pub idx: usize,
    pub name: String,
    pub origin: String,
    pub loaded_at: DateTime<Local>,
    pub primary: bool,
}

#[derive(Clone, Debug)]
pub enum TheoryOrigin {
    /// Loaded from a path on disk.
    Local(PathBuf),
    /// Uploaded via POST `/`.
    Upload(String),
    /// Generated interactively (e.g. by an edit). Currently never
    /// constructed — placeholder for the unported interactive-edit
    /// path (HS `Interactive`).
    Interactive,
}

impl TheoryOrigin {
    pub fn label(&self) -> String {
        match self {
            TheoryOrigin::Local(p) => p.display().to_string(),
            TheoryOrigin::Upload(n) => n.clone(),
            TheoryOrigin::Interactive => "(interactively created)".into(),
        }
    }
}

#[derive(Default, Clone)]
pub struct TheoryStore {
    inner: Arc<Mutex<TheoryStoreInner>>,
}

#[derive(Default)]
struct TheoryStoreInner {
    by_idx: BTreeMap<usize, StoredTheory>,
}

struct StoredTheory {
    generation: Arc<StoredGeneration>,
    entry: TheoryEntry,
}

/// A store operation failed without conflating absence, prover startup, and a
/// concurrent replacement of the theory being operated on.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StoreError {
    Cancelled,
    NotFound(usize),
    Build(String),
    Stale(usize),
}

impl From<Cancelled> for StoreError {
    fn from(_: Cancelled) -> Self {
        Self::Cancelled
    }
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled => f.write_str("Canceled request!"),
            Self::NotFound(idx) => write!(f, "theory index {idx} not found"),
            Self::Build(error) => f.write_str(error),
            Self::Stale(idx) => write!(f, "theory index {idx} changed during the operation"),
        }
    }
}

impl std::error::Error for StoreError {}

/// A consistent theory generation.  The generation token is deliberately
/// private: callers can inspect the entry and pass the whole snapshot back to
/// [`TheoryStore::replace_if_current`], but cannot forge a comparison token.
#[derive(Clone)]
pub struct TheorySnapshot {
    pub entry: TheoryEntry,
    generation: Arc<StoredGeneration>,
}

/// A generation's proof state. Each store write allocates a fresh `Arc`, so
/// `Arc::ptr_eq` on it is the generation token.
type StoredGeneration = RetryCell<Arc<ProofState>, StoreError>;

/// One single-flight attempt at a time. Callers that joined the same attempt
/// share its result, including a failure; a failed attempt is then replaced,
/// so the next request builds again. A cancelled build is retried by a
/// waiter within the same attempt, as [`SharedOnce`] does.
struct RetryCell<T, E> {
    attempt: parking_lot::Mutex<Arc<SharedOnce<Result<T, E>>>>,
}

impl<T: Clone, E: Clone + From<Cancelled>> RetryCell<T, E> {
    fn new(value: Option<T>) -> Self {
        let attempt = value.map_or_else(SharedOnce::default, |value| SharedOnce::from(Ok(value)));
        Self {
            attempt: parking_lot::Mutex::new(Arc::new(attempt)),
        }
    }

    /// The value, if a build has succeeded. Never builds or waits for one.
    fn peek(&self) -> Option<T> {
        let attempt = self.attempt.lock().clone();
        attempt.get()?.as_ref().ok().cloned()
    }

    fn get_or_try_init(&self, build: impl FnOnce() -> Result<T, E>) -> Result<T, E> {
        let attempt = self.attempt.lock().clone();
        self.run_attempt(attempt, build)
    }

    fn run_attempt(
        &self,
        attempt: Arc<SharedOnce<Result<T, E>>>,
        build: impl FnOnce() -> Result<T, E>,
    ) -> Result<T, E> {
        let result = attempt
            .get_or_try_init(|| Ok::<_, Cancelled>(build()))?
            .clone();
        if result.is_err() {
            let mut current = self.attempt.lock();
            if Arc::ptr_eq(&current, &attempt) {
                *current = Arc::default();
            }
        }
        result
    }
}

/// Next free store index: Haskell's `M.findMax + 1` (empty → 1).
/// `next_back()` is O(log n) (unlike `keys().last()`, which walks).
fn next_free_idx(inner: &TheoryStoreInner) -> usize {
    inner.by_idx.keys().next_back().map_or(1, |k| k + 1)
}

impl TheoryStore {
    /// Insert a new theory and return the freshly assigned index.
    pub fn insert(&self, mut entry: TheoryEntry) -> usize {
        let mut inner = self.inner.lock();
        // Match Haskell's `M.findMax + 1` (BTreeMap max key); empty → 1.
        let idx = next_free_idx(&inner);
        entry.idx = idx;
        entry.loaded_at = Local::now();
        let generation = Arc::new(StoredGeneration::new(entry.proof_state.take()));
        inner.by_idx.insert(idx, StoredTheory { generation, entry });
        idx
    }

    /// Capture an entry together with its unforgeable store-generation token.
    pub fn snapshot(&self, idx: usize) -> Result<TheorySnapshot, StoreError> {
        let inner = self.inner.lock();
        let stored = inner.by_idx.get(&idx).ok_or(StoreError::NotFound(idx))?;
        Ok(TheorySnapshot {
            entry: stored.entry.clone(),
            generation: stored.generation.clone(),
        })
    }

    pub fn get(&self, idx: usize) -> Option<TheoryEntry> {
        self.inner
            .lock()
            .by_idx
            .get(&idx)
            .map(|stored| stored.entry.clone())
    }

    pub(crate) fn contains(&self, idx: usize) -> bool {
        self.inner.lock().by_idx.contains_key(&idx)
    }

    /// The stored theory's name at `idx`, or `None` when no theory is stored
    /// there. This avoids cloning the rest of the entry when only its label is
    /// needed.
    pub fn name(&self, idx: usize) -> Option<String> {
        self.inner
            .lock()
            .by_idx
            .get(&idx)
            .map(|stored| stored.entry.typed_theory.name.clone())
    }

    pub fn list(&self) -> Vec<TheorySummary> {
        self.inner
            .lock()
            .by_idx
            .values()
            .map(|stored| TheorySummary {
                idx: stored.entry.idx,
                name: stored.entry.typed_theory.name.clone(),
                origin: stored.entry.origin.label(),
                loaded_at: stored.entry.loaded_at,
                primary: stored.entry.primary,
            })
            .collect()
    }

    pub fn remove(&self, idx: usize) -> Option<TheoryEntry> {
        self.inner
            .lock()
            .by_idx
            .remove(&idx)
            .map(|stored| stored.entry)
    }

    /// Fork a version without publishing it. Callers can perform fallible
    /// proof work on the detached value and insert it only after success.
    pub fn detached_fork(
        &self,
        src_idx: usize,
        cfg: &crate::ServerConfig,
    ) -> Result<TheoryEntry, StoreError> {
        let mut clone = self.materialized_snapshot(src_idx, cfg)?;
        let proof = clone.proof().fork().map_err(StoreError::Build)?;
        clone.proof_state = Some(Arc::new(proof));
        clone.idx = 0;
        clone.primary = false;
        Ok(clone)
    }

    /// Return one internally consistent, materialised generation of a theory.
    pub fn materialized_snapshot(
        &self,
        idx: usize,
        cfg: &crate::ServerConfig,
    ) -> Result<TheoryEntry, StoreError> {
        loop {
            let mut snapshot = self.snapshot(idx)?;
            let proof = self.ensure_snapshot_proof(&snapshot, cfg);
            match proof {
                Ok(proof) => {
                    snapshot.entry.proof_state = Some(proof);
                    return Ok(snapshot.entry);
                }
                Err(StoreError::Stale(_)) => continue,
                Err(error) => return Err(error),
            }
        }
    }

    /// Replace a snapshotted entry in place if it is still the current
    /// generation.  Slow reload work can therefore happen without the store
    /// lock while still being unable to overwrite an unloaded/reused index.
    /// Mirrors Haskell `replaceTheory` (`src/Web/Handler.hs`), but rejects a
    /// concurrent removal/replacement rather than recreating or overwriting
    /// the index.  It forces `primary = false` to match `replaceTheory`'s
    /// hard-coded `False`, so a reloaded theory shows as "Modified".
    ///
    /// Versions share their prover session with the version they were forked
    /// from, so the ones that stay in the store keep the replaced version's
    /// session alive. The reload retires that session, so this clears its
    /// Maude memos, which can hold most of its memory after a proof. A later
    /// proof from one of those versions computes the entries again.
    pub fn replace_if_current(
        &self,
        snapshot: &TheorySnapshot,
        mut entry: TheoryEntry,
    ) -> Result<usize, StoreError> {
        let idx = snapshot.entry.idx;
        let mut inner = self.inner.lock();
        let is_current = inner
            .by_idx
            .get(&idx)
            .is_some_and(|stored| Arc::ptr_eq(&stored.generation, &snapshot.generation));
        if !is_current {
            return Err(StoreError::Stale(idx));
        }
        entry.idx = idx;
        entry.primary = false;
        let generation = Arc::new(StoredGeneration::new(entry.proof_state.take()));
        inner.by_idx.insert(idx, StoredTheory { generation, entry });
        drop(inner);
        if let Some(proof) = snapshot.generation.peek() {
            proof.template_context().maude.clear_memos();
        }
        Ok(idx)
    }

    fn validate_generation(
        &self,
        idx: usize,
        generation: &Arc<StoredGeneration>,
    ) -> Result<(), StoreError> {
        let inner = self.inner.lock();
        match inner.by_idx.get(&idx) {
            Some(stored) if Arc::ptr_eq(&stored.generation, generation) => Ok(()),
            _ => Err(StoreError::Stale(idx)),
        }
    }

    fn ensure_snapshot_proof(
        &self,
        snapshot: &TheorySnapshot,
        cfg: &crate::ServerConfig,
    ) -> Result<Arc<ProofState>, StoreError> {
        let idx = snapshot.entry.idx;
        let generation = snapshot.generation.clone();
        generation.get_or_try_init(|| {
            // A waiter may reach this closure after an earlier builder
            // discovered that reload/removal made the generation stale.
            // Reject it before booting another Maude process; the caller
            // will retry from a fresh snapshot. The post-build check below
            // still closes the race with replacement during the build.
            self.validate_generation(idx, &generation)?;
            let built = ProofState::new(&snapshot.entry, cfg);

            // Publish only into the exact generation that elected this
            // builder.  Removal, reload, and index reuse all replace the Arc.
            let inner = self.inner.lock();
            let stored = inner.by_idx.get(&idx).ok_or(StoreError::Stale(idx))?;
            if !Arc::ptr_eq(&stored.generation, &generation) {
                return Err(StoreError::Stale(idx));
            }
            let proof = Arc::new(built.map_err(StoreError::Build)?);
            Ok(proof)
        })
    }
}

/// App-wide state, used by every handler.
pub struct AppState {
    pub proof_requests: crate::cancellation::ProofRequests,
    pub cfg: crate::ServerConfig,
    pub store: TheoryStore,
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    type Cell = RetryCell<usize, StoreError>;

    fn init(
        cell: &Cell,
        build: impl FnOnce() -> Result<usize, StoreError>,
    ) -> Result<usize, StoreError> {
        cell.get_or_try_init(build)
    }

    /// A server configuration, or `None` (the test skips) when no Maude is
    /// available.
    fn config() -> Option<crate::ServerConfig> {
        let mut cfg = crate::ServerConfig::new(
            "127.0.0.1:0".parse().unwrap(),
            None,
            tamarin_test_support::require_maude_path()?,
        );
        cfg.load.derivation_checks = tamarin_theory::deriv_check::DerivCheckTimeout::Disabled;
        Some(cfg)
    }

    /// A builder of entries holding a closed empty theory, or `None` (the
    /// test skips) when no Maude is available to close it.
    fn entries() -> Option<impl Fn(&str) -> TheoryEntry> {
        let cfg = config()?;
        Some(move |name: &str| {
            crate::theory_io::load_from_source(
                &format!("theory {name} begin end"),
                TheoryOrigin::Interactive,
                &cfg,
            )
            .expect("load an empty theory")
        })
    }

    #[test]
    fn stale_snapshot_cannot_replace_reused_index() {
        let Some(entry) = entries() else { return };
        let store = TheoryStore::default();
        let idx = store.insert(entry("first"));
        let snapshot = store.snapshot(idx).unwrap();

        store.remove(idx);
        assert_eq!(store.insert(entry("second")), idx);

        assert_eq!(
            store.replace_if_current(&snapshot, entry("stale")),
            Err(StoreError::Stale(idx))
        );
        assert_eq!(store.name(idx).as_deref(), Some("second"));
        assert_eq!(
            store.validate_generation(idx, &snapshot.generation),
            Err(StoreError::Stale(idx))
        );
    }

    #[test]
    fn current_snapshot_replaces_in_place_as_modified() {
        let Some(entry) = entries() else { return };
        let store = TheoryStore::default();
        let idx = store.insert(entry("first"));
        let snapshot = store.snapshot(idx).unwrap();

        assert_eq!(
            store.replace_if_current(&snapshot, entry("replacement")),
            Ok(idx)
        );
        let replacement = store.get(idx).unwrap();
        assert_eq!(replacement.typed_theory.name, "replacement");
        assert!(!replacement.primary);
        assert_eq!(
            store.validate_generation(idx, &snapshot.generation),
            Err(StoreError::Stale(idx))
        );
    }

    /// A version stays in the store when the version forked from it is
    /// reloaded, and keeps their shared session alive. The session's memos must
    /// not stay with it, and proving from it must still work.
    #[test]
    fn reload_clears_the_memos_shared_with_the_older_version() {
        use tamarin_term::function_symbols::AcSym;
        use tamarin_term::lterm::{fresh_term, LNTerm};
        use tamarin_term::{rewriting::Equal, term::f_app_ac};
        let Some(cfg) = config() else { return };
        let load = || {
            let source = "theory T begin builtins: xor end";
            crate::theory_io::load_from_source(source, TheoryOrigin::Interactive, &cfg).unwrap()
        };
        let store = TheoryStore::default();
        let older = store.insert(load());
        let newer = store.insert(store.detached_fork(older, &cfg).unwrap());
        let maude = |idx| {
            let entry = store.materialized_snapshot(idx, &cfg).unwrap();
            entry.proof().template_context().maude.clone()
        };
        // An AC problem needs Maude, so it fills the `reply` memo as well as
        // the `unifiable` one.
        let xor = |s, t| -> LNTerm { f_app_ac(AcSym::Xor, vec![fresh_term(s), fresh_term(t)]) };
        let query = [Equal {
            lhs: xor("a", "b"),
            rhs: xor("a", "c"),
        }];

        assert!(!maude(newer).unifiable(&query).unwrap());
        let snapshot = store.snapshot(newer).unwrap();
        assert_eq!(store.replace_if_current(&snapshot, load()), Ok(newer));
        assert_eq!(maude(older).clear_memos(), 0);

        // The older version answers as before, and its memos record again.
        assert!(!maude(older).unifiable(&query).unwrap());
        assert_eq!(maude(older).clear_memos(), 2);
    }

    #[test]
    fn failed_single_flight_build_can_be_retried() {
        let cell = Cell::new(None);
        let attempts = AtomicUsize::new(0);

        assert_eq!(
            init(&cell, || {
                attempts.fetch_add(1, Ordering::SeqCst);
                Err::<usize, _>(StoreError::Build("transient".into()))
            }),
            Err(StoreError::Build("transient".into()))
        );
        assert_eq!(
            init(&cell, || {
                attempts.fetch_add(1, Ordering::SeqCst);
                Ok::<_, StoreError>(7)
            }),
            Ok(7)
        );
        assert_eq!(
            init(&cell, || {
                attempts.fetch_add(1, Ordering::SeqCst);
                Ok::<_, StoreError>(8)
            }),
            Ok(7)
        );
        assert_eq!(attempts.load(Ordering::SeqCst), 2);
    }

    #[test]
    fn concurrent_callers_share_a_failed_attempt_before_retry() {
        use std::sync::mpsc;

        let cell = Arc::new(Cell::new(None));
        let attempt = cell.attempt.lock().clone();
        let attempts = Arc::new(AtomicUsize::new(0));
        let (started_tx, started_rx) = mpsc::channel();
        let (release_tx, release_rx) = mpsc::channel();

        let first_cell = cell.clone();
        let first_attempt = attempt.clone();
        let first_attempts = attempts.clone();
        let first = std::thread::spawn(move || {
            first_cell.run_attempt(first_attempt, || {
                first_attempts.fetch_add(1, Ordering::SeqCst);
                started_tx.send(()).unwrap();
                release_rx.recv().unwrap();
                Err(StoreError::Build("transient".into()))
            })
        });
        started_rx.recv().unwrap();

        let second_cell = cell.clone();
        let second_attempts = attempts.clone();
        let second = std::thread::spawn(move || {
            second_cell.run_attempt(attempt, || {
                second_attempts.fetch_add(1, Ordering::SeqCst);
                Ok(8)
            })
        });

        release_tx.send(()).unwrap();
        assert_eq!(
            first.join().unwrap(),
            Err(StoreError::Build("transient".into()))
        );
        assert_eq!(
            second.join().unwrap(),
            Err(StoreError::Build("transient".into()))
        );
        assert_eq!(attempts.load(Ordering::SeqCst), 1);
        assert_eq!(
            init(&cell, || {
                attempts.fetch_add(1, Ordering::SeqCst);
                Ok(7)
            }),
            Ok(7)
        );
        assert_eq!(attempts.load(Ordering::SeqCst), 2);
    }

    #[test]
    fn cancelled_session_build_is_retryable_for_a_concurrent_request() {
        use std::sync::mpsc;
        use tamarin_utils::cancellation::{CancellationGuard, CancellationToken};
        let cell = Arc::new(Cell::new(None));
        let token = CancellationToken::default();
        let owner_token = token.clone();
        let owner_cell = cell.clone();
        let (started_tx, started_rx) = mpsc::channel();
        let (release_tx, release_rx) = mpsc::channel();
        let owner = std::thread::spawn(move || {
            let _guard = CancellationGuard::new(Some(owner_token));
            init(&owner_cell, || {
                started_tx.send(()).unwrap();
                release_rx.recv().unwrap();
                Err(StoreError::Build("interrupted Maude".into()))
            })
        });
        started_rx.recv().unwrap();
        let waiter_cell = cell.clone();
        let waiter = std::thread::spawn(move || init(&waiter_cell, || Ok(42)));
        token.cancel();
        release_tx.send(()).unwrap();
        assert_eq!(owner.join().unwrap(), Err(StoreError::Cancelled));
        assert_eq!(waiter.join().unwrap(), Ok(42));
        assert_eq!(init(&cell, || panic!("successful retry was lost")), Ok(42));
    }

    #[test]
    fn seeded_single_flight_value_skips_build() {
        let cell = Cell::new(Some(7));
        assert_eq!(init(&cell, || panic!("seeded cell rebuilt")), Ok(7));
    }

    #[test]
    fn concurrent_successful_build_is_single_flight() {
        use std::sync::mpsc;

        let cell = Arc::new(Cell::new(None));
        let attempts = Arc::new(AtomicUsize::new(0));
        let (started_tx, started_rx) = mpsc::channel();
        let (release_tx, release_rx) = mpsc::channel();

        let first_cell = cell.clone();
        let first_attempts = attempts.clone();
        let first = std::thread::spawn(move || {
            init(&first_cell, || {
                first_attempts.fetch_add(1, Ordering::SeqCst);
                started_tx.send(()).unwrap();
                release_rx.recv().unwrap();
                Ok(7)
            })
            .unwrap()
        });
        started_rx.recv().unwrap();

        let second_cell = cell.clone();
        let second_attempts = attempts.clone();
        let second = std::thread::spawn(move || {
            init(&second_cell, || {
                second_attempts.fetch_add(1, Ordering::SeqCst);
                Ok(8)
            })
            .unwrap()
        });

        release_tx.send(()).unwrap();
        assert_eq!(first.join().unwrap(), 7);
        assert_eq!(second.join().unwrap(), 7);
        assert_eq!(attempts.load(Ordering::SeqCst), 1);
    }
}
