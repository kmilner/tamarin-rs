//! The pool of Maude subprocesses that a theory session hands to parallel
//! proof-search jobs.

use super::*;

// ---------------------------------------------------------------------------
// MaudePool — a pool of independent Maude subprocesses.
//
// The single shared `MaudeHandle` serialises every query on an internal
// `Mutex<MaudeProcessInner>`.  Under rayon parallelism (rule-variant
// closure, saturate refinement) every worker contends on that mutex,
// capping speedup at the point where one Maude subprocess is fully busy
// (~4 workers in practice).  A pool of M independent Maudes lets each
// worker hold its own subprocess for the duration of its task, so
// workers run truly in parallel.
//
// HS uses a single Maude per ClosedTheory (Term/Maude/Process.hs); this
// pool is a Rust-specific implementation improvement — it doesn't
// change semantics, only removes a serialisation point.  Per-call
// fresh-counter scope (`with_fresh_counter_from`) already guarantees
// HS-faithful witness allocation regardless of which pool member
// handles a given task.
// ---------------------------------------------------------------------------

/// Mutable state of a `MaudePool`, guarded by a single `Mutex`.
struct PoolState {
    /// Idle members available for immediate `pop`.  Released handles are
    /// pushed back here and reused LIFO, concentrating queries onto the
    /// warm (already-spawned) members.
    free: Vec<MaudeHandle>,
    /// Number of members brought into existence so far (in `free` plus the
    /// ones currently borrowed).  Bounded by `size`; grown lazily by
    /// `acquire`/`try_acquire` when no idle member is available.
    spawned: usize,
}

impl PoolState {
    /// Pop the most recently returned member. One that exited while idle, or
    /// whose last borrower lost it, restarts on its next exchange.
    /// A native or proved-only member has no process and is always ready.
    fn pop(&mut self) -> Option<MaudeHandle> {
        let handle = self.free.pop()?;
        if handle.backend.uses_maude() {
            let mut child = handle
                .child
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if matches!(child.is_running(), Ok(false)) {
                child.invalidate();
                child.restart = true;
            }
        }
        Some(handle)
    }

    fn idle_running(&self) -> Option<usize> {
        // A recycled lease may be waiting for its next exchange to restart
        // Maude. Leave it available for callers that can wait for startup.
        self.free.iter().rposition(|handle| {
            !handle.backend.uses_maude()
                || handle
                    .child
                    .try_lock()
                    .is_ok_and(|mut child| matches!(child.is_running(), Ok(true)))
        })
    }
}

/// Pool of up to `size` independent Maude subprocesses, all initialised
/// with the same `MaudeSig`.  A lease returns its process to the pool on
/// drop.  Proof search only takes leases that never wait for a release
/// (`try_take_idle_owned`, `try_acquire_ready`) and falls back to the
/// caller's own process; `acquire` blocks and is for work outside it.
///
/// Members spawn LAZILY: `new` starts exactly one eagerly (so a failure to
/// launch Maude surfaces as an `Err` from `new`), and the rest are spawned
/// on demand the first time `acquire`/`try_acquire` finds no idle member
/// and the target `size` is not yet reached.  A theory that draws few
/// members never pays for the ones it doesn't use — Maude startup is
/// ~30ms/process (spawn + banner + settings + theory-module load).
///
/// Released handles are reused LIFO (see `PoolState::free`), so under light
/// contention the same warm member serves repeatedly and the lazy members
/// stay unspawned.  Pool members are interchangeable: identical `sig`, and
/// each draw site seeds its own fresh-counter (`with_fresh_counter_next` /
/// `with_fresh_counter_from`), so which member — and how many — handle a
/// task is output-invariant.
///
/// Internally a `Mutex<PoolState>` LIFO works fine — the pool is small
/// (≤ num_cpus) and `acquire` is rare on the hot path (it happens once per
/// parallel task, not per Maude call).
pub struct MaudePool {
    backend: AlgebraBackend,
    state: Mutex<PoolState>,
    notify: Condvar,
    /// Target member count — the ceiling on lazy growth.  Constant after
    /// construction; `size()` returns this, NOT the number spawned so far.
    size: usize,
    /// Maude binary path, retained for lazy spawns.
    path: String,
    /// Theory signature, retained for lazy spawns; cloned per spawn exactly
    /// as the eager first member was.
    sig: MaudeSig,
    /// The session's shared memo caches, retained for lazy spawns: every
    /// member — the eager first and each lazy one — consults the same
    /// `SharedMaudeCaches` the pool was constructed with.
    caches: Arc<SharedMaudeCaches>,
    /// Set once, the first time a lazy spawn fails, to de-duplicate the
    /// warning (see `warn_spawn_failed`).
    pub(super) spawn_warned: AtomicBool,
}

impl std::fmt::Debug for MaudePool {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "MaudePool(size={})", self.size)
    }
}

impl MaudePool {
    /// Construct a pool targeting `n` Maude subprocesses with `sig`, spawning
    /// exactly ONE eagerly.  Returns `Err` if that first process fails to
    /// start (the caller warns and falls back to the single shared Maude);
    /// the remaining `n - 1` members spawn on demand in `acquire` /
    /// `try_acquire`.  Every member consults `caches`; the session caller
    /// (run.rs) passes the same instance to its `file_maude` handle so the
    /// whole theory session shares one memo set (see `SharedMaudeCaches`).
    pub fn new(
        path: &str,
        sig: MaudeSig,
        n: usize,
        caches: Arc<SharedMaudeCaches>,
    ) -> Result<Self, MaudeError> {
        Self::new_with_backend(path, sig, n, caches, AlgebraBackend::default())
    }

    pub fn new_with_backend(
        path: &str,
        sig: MaudeSig,
        n: usize,
        caches: Arc<SharedMaudeCaches>,
        backend: AlgebraBackend,
    ) -> Result<Self, MaudeError> {
        assert!(n >= 1, "MaudePool::new requires n >= 1");
        let first = MaudeHandle::start_with_backend_and_caches(
            path,
            sig.clone(),
            backend,
            Arc::clone(&caches),
        )?;
        Ok(MaudePool {
            backend,
            state: Mutex::new(PoolState {
                free: vec![first],
                spawned: 1,
            }),
            notify: Condvar::new(),
            size: n,
            path: path.to_string(),
            sig,
            caches,
            spawn_warned: AtomicBool::new(false),
        })
    }

    /// Warn (once per pool) that a lazy member failed to start.  The pool
    /// keeps serving the members already spawned (≥ 1 always exists), so
    /// this is a soft degradation, not a fatal error.
    pub(super) fn warn_spawn_failed(&self, e: &MaudeError) {
        if !matches!(e, MaudeError::Cancelled) && !self.spawn_warned.swap(true, Ordering::Relaxed) {
            eprintln!(
                "[warn] MaudePool: starting a Maude process failed ({}); \
                continuing with the members already started",
                e
            );
        }
    }

    /// Block until a handle is available, then return it.  Pops an idle
    /// member if one is free; otherwise spawns a new member on demand (up to
    /// `size`) OUTSIDE the lock and hands it back directly — it is
    /// immediately borrowed and never enters `free`.  If a lazy spawn fails,
    /// the reserved slot is released and the caller falls back to waiting
    /// for a release; at least one live member always exists, so that wait
    /// terminates.  The handle is returned to the pool when the
    /// `PooledMaude` is dropped.
    pub fn acquire(&self) -> PooledMaude<'_> {
        // Cleared on a spawn failure: this call then stops attempting lazy
        // spawns and relies on releases, so a persistently failing spawn
        // can't spin the loop hot.
        let mut try_spawn = true;
        let mut state = self.state.lock().unwrap();
        loop {
            if let Some(h) = state.pop() {
                return PooledMaude {
                    pool: self,
                    inner: Some(h),
                };
            }
            if try_spawn && state.spawned < self.size {
                // Reserve the slot under the lock, then spawn without it so
                // other acquirers aren't blocked for the ~30ms startup.
                state.spawned += 1;
                drop(state);
                match self.spawn_reserved() {
                    Ok(h) => {
                        return PooledMaude {
                            pool: self,
                            inner: Some(h),
                        };
                    }
                    Err(_) => {
                        try_spawn = false;
                        // A member may have been released while the lock was
                        // dropped for the spawn attempt. Re-check `free`
                        // under this relock before waiting.
                        state = self.state.lock().unwrap();
                        continue;
                    }
                }
            }
            // Pool at target size (or spawning disabled) and nothing idle:
            // wait for a release.  Atomic with the lock, so no release can
            // slip between the `free` check above and this wait.
            state = self.notify.wait(state).unwrap();
        }
    }

    /// Start the member whose slot the caller just reserved in `spawned`.
    /// If startup fails or panics, the slot is released and a blocked
    /// `acquire` is woken so it can use it.
    fn spawn_reserved(&self) -> Result<MaudeHandle, MaudeError> {
        struct Reserved<'a>(&'a MaudePool);
        impl Drop for Reserved<'_> {
            fn drop(&mut self) {
                let mut state = self
                    .0
                    .state
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                state.spawned -= 1;
                self.0.notify.notify_one();
            }
        }
        let reserved = Reserved(self);
        match MaudeHandle::start_with_backend_and_caches(
            &self.path,
            self.sig.clone(),
            self.backend,
            Arc::clone(&self.caches),
        ) {
            Ok(handle) => {
                std::mem::forget(reserved);
                Ok(handle)
            }
            Err(error) => {
                drop(reserved);
                self.warn_spawn_failed(&error);
                Err(error)
            }
        }
    }

    /// Non-blocking acquire: pop an idle member, else spawn a new one on
    /// demand (up to `size`), else return `None`.  This NEVER waits on the
    /// condvar, so nested parallel work cannot deadlock on a drained pool.
    /// It may block ~30ms while a lazy member spawns.
    pub fn try_acquire(&self) -> Option<PooledMaude<'_>> {
        self.try_borrow().ok().flatten()
    }

    fn try_borrow(&self) -> Result<Option<PooledMaude<'_>>, MaudeError> {
        let mut state = self.state.lock().unwrap();
        if let Some(h) = state.pop() {
            return Ok(Some(PooledMaude {
                pool: self,
                inner: Some(h),
            }));
        }
        if state.spawned < self.size {
            state.spawned += 1;
            drop(state);
            return self.spawn_reserved().map(|h| {
                Some(PooledMaude {
                    pool: self,
                    inner: Some(h),
                })
            });
        }
        Ok(None)
    }

    /// Take an already-running member, or `None`. Never spawns and never
    /// waits for subprocess I/O, so the caller stays interruptible even if a
    /// new Maude would never print its startup prompt.
    pub fn try_take_idle_owned(self: &Arc<Self>) -> Option<OwnedPooledMaude> {
        let mut state = self.state.lock().unwrap();
        let idle = state.idle_running()?;
        let handle = state.free.remove(idle);
        Some(MaudeLease {
            pool: self.clone(),
            inner: Some(handle),
        })
    }

    /// Take a running member, or start one (up to `size`) and finish its
    /// startup under the caller's cancellation scope. Returns `None` when the
    /// pool is fully leased or startup fails or is cancelled; never waits for
    /// a release. The lease can move between threads with its job.
    pub fn try_acquire_ready(self: &Arc<Self>) -> Option<OwnedPooledMaude> {
        if let Some(lease) = self.try_take_idle_owned() {
            return Some(lease);
        }
        let mut borrowed = self.try_borrow().ok()??;
        let lease = MaudeLease {
            pool: self.clone(),
            inner: borrowed.inner.take(),
        };
        // A native or proved-only member has no process to start.
        if !self.backend.uses_maude() {
            return Some(lease);
        }
        let ready = cancellation::lock(&lease.handle().inner)
            .map_err(MaudeError::from)
            .and_then(|mut inner| inner.with_cancellation(MaudeProcessInner::prepare_worker));
        if let Err(error) = ready {
            self.warn_spawn_failed(&error);
            return None;
        }
        Some(lease)
    }

    /// Target subprocess count this pool was constructed with — the ceiling
    /// on lazy growth, NOT the number spawned so far (see `spawned`).
    pub fn size(&self) -> usize {
        self.size
    }

    /// Number of backend members created so far (≤ `size`), which are not
    /// subprocesses on native or proved-only. Grows lazily as
    /// `acquire`/`try_acquire` demand members beyond the eager first one.
    pub fn spawned(&self) -> usize {
        self.state.lock().unwrap().spawned
    }
}

/// A lease borrowing its pool.
pub type PooledMaude<'a> = MaudeLease<&'a MaudePool>;
/// A lease that keeps its pool alive until the worker returns the process.
pub type OwnedPooledMaude = MaudeLease<Arc<MaudePool>>;

/// Exclusive use of a subprocess until the lease is dropped.
#[must_use = "dropping the lease returns the process to the pool"]
pub struct MaudeLease<P: Deref<Target = MaudePool>> {
    pool: P,
    inner: Option<MaudeHandle>,
}

impl<P: Deref<Target = MaudePool>> MaudeLease<P> {
    /// The leased handle, as `Deref` also returns. A clone of it must not
    /// outlive the lease: the process goes back to the pool on drop.
    pub fn handle(&self) -> &MaudeHandle {
        self.inner
            .as_ref()
            .expect("lease holds its handle until drop")
    }
}

impl<P: Deref<Target = MaudePool>> Deref for MaudeLease<P> {
    type Target = MaudeHandle;
    fn deref(&self) -> &MaudeHandle {
        self.handle()
    }
}

impl<P: Deref<Target = MaudePool>> Drop for MaudeLease<P> {
    fn drop(&mut self) {
        if let Some(h) = self.inner.take() {
            // An IPC error belongs to the borrower that saw it. The slot stays
            // in the pool and `PoolState::pop` restarts it for the next one.
            let mut state = self.pool.state.lock().unwrap();
            // LIFO reuse: the most recently released (warmest) member is the
            // next one popped, keeping queries concentrated on warm members.
            state.free.push(h);
            // Only one waiter can take the handle we just pushed.
            self.pool.notify.notify_one();
        }
    }
}
