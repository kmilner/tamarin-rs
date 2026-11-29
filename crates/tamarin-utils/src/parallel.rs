//! Parallel work with scoped cancellation and ordered speculative results.
//!
//! Contract for work closures:
//!
//! * A job may run on any pool thread, including on the stack of a thread
//!   that is waiting for a map or [`SharedOnce`] and helps meanwhile. It
//!   inherits only the cancellation token and its [`Rank`]. It must install
//!   every other thread-local it reads and restore the previous value before
//!   returning.
//! * A job must not block in a plain Rayon `join`, `scope` or parallel
//!   iterator. While blocked there, Rayon may run an unrelated job on that
//!   stack, which can deadlock if this job owns a [`SharedOnce`] build.
//! * Blocking operations must poll `cancellation::check` or register with
//!   `on_cancel`. Waits in this module wake through `on_cancel`, so they
//!   need `CancellationToken::cancel`, not only `request_cancel`.

use crate::cancellation::{
    self, CancellationGuard, CancellationScope, CancellationToken, Cancelled,
};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

thread_local! {
    static CURRENT_GROUP: RefCell<Option<Arc<Group>>> = const { RefCell::new(None) };
    // A worker can finish many maps without returning to Rayon's event loop.
    // Reuse its dispatch queue across maps instead of queuing a wrapper per job.
    static DISPATCHER: Arc<Dispatcher> = Arc::new(Dispatcher::default());
    static CURRENT_RANK: RefCell<Option<Rank>> = const { RefCell::new(None) };
}

/// Where a job sits in the traversal order of its work tree: the item
/// indices on the way down from the outermost map. A sequential run visits
/// jobs in ascending rank, so of two live jobs the one with the smaller rank
/// is needed first. Ranks of unrelated trees do not compare.
#[derive(Clone, Debug)]
pub struct Rank(Arc<RankPath>);

#[derive(Debug)]
struct RankPath {
    root: u64,
    path: Vec<u32>,
}

impl Rank {
    /// The rank of the job running on this thread, if it is part of a map.
    /// Inside the build of a [`SharedOnce`] value that an earlier job is
    /// waiting for, the builder's part of the rank is replaced by the
    /// waiter's, so that the wait cannot be outlasted by jobs that come
    /// between the two.
    pub fn current() -> Option<Self> {
        let own = Self::own()?;
        let mut rank = own.clone();
        CURRENT_GROUP.with(|cell| {
            let current = cell.borrow();
            for group in std::iter::successors(current.as_deref(), |g| g.parent.as_deref()) {
                if let Some(loan) = &group.loan
                    && let Some(lent) = loan.lent.lock().as_ref()
                    && own.0.root == loan.builder.0.root
                    && let Some(below) = own.0.path.strip_prefix(&loan.builder.0.path[..])
                {
                    // Several enclosing builds can each hold a loan. The
                    // earliest resulting rank is the one that counts.
                    let path: Vec<u32> = lent.0.path.iter().chain(below).copied().collect();
                    if path < rank.0.path {
                        rank = Self::new(lent.0.root, path);
                    }
                }
            }
        });
        Some(rank)
    }

    /// The rank of the job running on this thread, without any loan.
    fn own() -> Option<Self> {
        CURRENT_RANK.with(|cell| cell.borrow().clone())
    }

    /// Whether a sequential run would visit this job before `other`.
    pub fn precedes(&self, other: &Self) -> bool {
        self.0.root == other.0.root && self.0.path < other.0.path
    }

    fn new(root: u64, path: Vec<u32>) -> Self {
        Self(Arc::new(RankPath { root, path }))
    }
}

struct RankGuard(Option<Rank>);
impl RankGuard {
    fn new(rank: Option<Rank>) -> Self {
        Self(CURRENT_RANK.with(|cell| cell.replace(rank)))
    }
}
impl Drop for RankGuard {
    fn drop(&mut self) {
        CURRENT_RANK.with(|cell| cell.replace(self.0.take()));
    }
}

/// The ranks of one map's items: the rank of the job that started the map,
/// or a new root, followed by the item's index.
struct Ranks {
    root: u64,
    base: Vec<u32>,
}

impl Ranks {
    fn new() -> Self {
        static ROOTS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        match Rank::own() {
            Some(rank) => Self {
                root: rank.0.root,
                base: rank.0.path.clone(),
            },
            None => Self {
                root: ROOTS.fetch_add(1, Ordering::Relaxed),
                base: Vec::new(),
            },
        }
    }

    fn enter(&self, index: usize) -> RankGuard {
        let path = self.base.iter().copied().chain([index as u32]).collect();
        RankGuard::new(Some(Rank::new(self.root, path)))
    }
}

/// A rank lent to the build of a [`SharedOnce`] value by a job waiting for it.
struct Loan {
    builder: Rank,
    lent: parking_lot::Mutex<Option<Rank>>,
}

type Job = Box<dyn FnOnce() + Send>;

struct Batch {
    group: Arc<Group>,
    jobs: std::vec::IntoIter<Job>,
}

struct Group {
    token: CancellationToken,
    panic: Mutex<Option<Box<dyn std::any::Any + Send>>>,
    parent: Option<Arc<Group>>,
    dispatcher: Arc<Dispatcher>,
    remaining: AtomicUsize,
    /// Items not yet visited. The group's jobs are lanes that can each visit
    /// several of them.
    items: AtomicUsize,
    /// Set on the group of a `SharedOnce` build started by a ranked job.
    loan: Option<Loan>,
}

impl Group {
    fn new(
        parent: Option<Arc<Group>>,
        token: CancellationToken,
        remaining: usize,
        items: usize,
        builder: Option<Rank>,
    ) -> Arc<Self> {
        let dispatcher = parent
            .as_ref()
            .map_or_else(|| DISPATCHER.with(Arc::clone), |g| g.dispatcher.clone());
        Arc::new(Self {
            token,
            panic: Mutex::default(),
            parent,
            dispatcher,
            remaining: AtomicUsize::new(remaining),
            items: AtomicUsize::new(items),
            loan: builder.map(|builder| Loan {
                builder,
                lent: Default::default(),
            }),
        })
    }

    fn current_member() -> Option<Arc<Self>> {
        let token = cancellation::current()?;
        CURRENT_GROUP.with(|cell| {
            cell.borrow()
                .as_ref()
                .filter(|group| token.descends_from(&group.token))
                .cloned()
        })
    }

    fn root(&self) -> &Self {
        std::iter::successors(Some(self), |g| g.parent.as_deref())
            .last()
            .unwrap()
    }

    fn job(self: &Arc<Self>, work: impl FnOnce() + Send + 'static) -> Job {
        let group = self.clone();
        Box::new(move || {
            let _current = GroupGuard::new(group.clone());
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _panic = CancelOnPanic(&group.token);
                work();
            }));
            if let Err(panic) = outcome {
                group.panic.lock().unwrap().get_or_insert(panic);
            }
            group.finish_item();
        })
    }

    fn join(&self) {
        self.dispatcher
            .wait(self, true, None)
            .expect("unconditional join");
        if let Some(panic) = self.panic.lock().unwrap().take() {
            std::panic::resume_unwind(panic);
        }
    }

    fn finish_item(&self) {
        if self.remaining.fetch_sub(1, Ordering::AcqRel) == 1 {
            let _state = self.dispatcher.state.lock();
            self.dispatcher.changed.notify_all();
        }
    }

    fn descends_from(&self, ancestor: &Group) -> bool {
        std::iter::successors(Some(self), |group| group.parent.as_deref())
            .any(|group| std::ptr::eq(group, ancestor))
    }
}

/// Number of enclosing parallel maps that still have another outstanding item.
pub fn active_split_depth() -> usize {
    CURRENT_GROUP.with(|cell| {
        let current = cell.borrow();
        std::iter::successors(current.as_deref(), |group| group.parent.as_deref())
            .filter(|group| group.items.load(Ordering::Relaxed) > 1)
            .count()
    })
}

#[derive(Default)]
struct DispatchState {
    ready: VecDeque<Batch>,
    scheduled: usize,
}

impl DispatchState {
    fn take(&mut self, index: usize) -> Job {
        let jobs = &mut self.ready[index].jobs;
        let job = jobs.next().expect("only nonempty batches are queued");
        if jobs.len() == 0 {
            self.ready.remove(index);
        }
        job
    }
}

#[derive(Default)]
struct Dispatcher {
    state: parking_lot::Mutex<DispatchState>,
    changed: parking_lot::Condvar,
}

impl Dispatcher {
    fn submit(self: &Arc<Self>, batch: Batch) {
        let spawn = {
            let mut state = self.state.lock();
            let spawn = batch
                .jobs
                .len()
                .min(rayon::current_num_threads().saturating_sub(state.scheduled));
            state.ready.push_back(batch);
            self.changed.notify_all();
            state.scheduled += spawn;
            spawn
        };
        for _ in 0..spawn {
            let dispatcher = self.clone();
            rayon::spawn(move || dispatcher.drain());
        }
    }

    fn drain(self: Arc<Self>) {
        loop {
            let job = {
                let mut state = self.state.lock();
                if state.ready.is_empty() {
                    state.scheduled -= 1;
                    return;
                }
                state.take(0)
            };
            job();
        }
    }

    fn wait(
        &self,
        group: &Group,
        help: bool,
        cancel: Option<&CancellationToken>,
    ) -> Result<(), Cancelled> {
        // Registered before the state lock: a cancelled token runs it at once.
        let _wake = cancel.map(|token| {
            let dispatcher = group.dispatcher.clone();
            token.on_cancel(move || {
                let _state = dispatcher.state.lock();
                dispatcher.changed.notify_all();
            })
        });
        let mut state = self.state.lock();
        while group.remaining.load(Ordering::Acquire) != 0 {
            if let Some(token) = cancel {
                token.check()?;
            }
            if help
                && let Some(i) = state
                    .ready
                    .iter()
                    .position(|batch| batch.group.descends_from(group))
            {
                let job = state.take(i);
                drop(state);
                job();
                state = self.state.lock();
            } else {
                self.changed.wait(&mut state);
            }
        }
        Ok(())
    }
}

struct GroupGuard(Option<Arc<Group>>);
impl GroupGuard {
    fn new(group: Arc<Group>) -> Self {
        Self(CURRENT_GROUP.with(|cell| cell.replace(Some(group))))
    }
}
impl Drop for GroupGuard {
    fn drop(&mut self) {
        CURRENT_GROUP.with(|cell| cell.replace(self.0.take()));
    }
}

/// A fallible lazy value shared by workers. Within one work tree, waiters
/// can run the initializer's descendant jobs. Other requests wait cancellably.
/// A failed or cancelled initializer is not cached: the next caller retries
/// with its own initializer, so a build owned by a speculative branch that
/// gets cut is restarted by a branch that still needs the value.
/// A cancelled waiter that is running a borrowed job leaves only once that
/// job returns.
///
/// Nor is a value cached that was built under a failed job
/// ([`CancellationToken::failure`]), by this initializer or before it: such
/// a value may rest on a placeholder and must not reach other jobs. An
/// initializer should return that failure itself. For one that returns a
/// value all the same, the caller gets `Cancelled`, and the failure stays
/// with its job.
pub struct SharedOnce<T> {
    value: std::sync::OnceLock<T>,
    owner: parking_lot::Mutex<Option<Arc<Group>>>,
}

impl<T> Default for SharedOnce<T> {
    fn default() -> Self {
        Self {
            value: Default::default(),
            owner: Default::default(),
        }
    }
}

impl<T> std::fmt::Debug for SharedOnce<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SharedOnce")
            .field("initialized", &self.get().is_some())
            .finish()
    }
}

impl<T> SharedOnce<T> {
    pub fn get(&self) -> Option<&T> {
        self.value.get()
    }

    pub fn get_or_try_init<E: From<Cancelled>>(
        &self,
        init: impl FnOnce() -> Result<T, E>,
    ) -> Result<&T, E> {
        let token = cancellation::current();
        let map = Group::current_member();
        loop {
            cancellation::check()?;
            let mut owner = self.owner.lock();
            if let Some(value) = self.get() {
                return Ok(value);
            }
            if let Some(group) = owner.clone() {
                drop(owner);
                assert!(
                    !map.as_deref()
                        .is_some_and(|waiter| waiter.descends_from(&group)),
                    "SharedOnce initializer depends on its own value"
                );
                let help = map
                    .as_deref()
                    .zip(group.parent.as_deref())
                    .is_some_and(|(waiter, builder)| std::ptr::eq(waiter.root(), builder.root()));
                if let Some(loan) = &group.loan
                    && let Some(rank) = Rank::current()
                    && rank.precedes(&loan.builder)
                {
                    let mut lent = loan.lent.lock();
                    if lent.as_ref().is_none_or(|earliest| rank.precedes(earliest)) {
                        *lent = Some(rank);
                    }
                }
                group.dispatcher.wait(&group, help, token.as_ref())?;
                continue;
            }
            let attempt = CancellationScope::new(token.clone());
            let group = Group::new(map.clone(), attempt.token(), 1, 1, Rank::own());
            *owner = Some(group.clone());
            drop(owner);

            struct Release<'a>(&'a parking_lot::Mutex<Option<Arc<Group>>>);
            impl Drop for Release<'_> {
                fn drop(&mut self) {
                    self.0.lock().take().unwrap().finish_item();
                }
            }
            let _release = Release(&self.owner);
            let value = {
                let _group = GroupGuard::new(group);
                let _guard = CancellationGuard::new(Some(attempt.token()));
                init()
            };
            cancellation::check()?;
            let value = value?;
            // The value of a failed job may rest on a placeholder. It is
            // not shared, and the next caller builds its own.
            if attempt.token().failure().is_some() {
                return Err(Cancelled.into());
            }
            return Ok(self.value.get_or_init(|| value));
        }
    }
}

/// Cancel queued owned work without waiting for its executor to admit it.
/// Once admitted, wait for completion so no worker outlives its caller's
/// cleanup.
fn run_cancellable_job<R: Send + 'static, E: From<Cancelled> + Send + 'static>(
    submit: impl FnOnce(Box<dyn FnOnce() + Send>),
    f: impl FnOnce() -> Result<R, E> + Send + 'static,
) -> Result<R, E> {
    use std::sync::{mpsc, Arc, Mutex};
    cancellation::check()?;
    let token = cancellation::current();
    let rank = Rank::current();
    // Taking the closure is the admission decision: exactly one of the
    // caller cancelling it and a worker starting it can acquire its payload.
    let pending = Arc::new(Mutex::new(Some(f)));
    let worker_pending = pending.clone();
    enum Event<T> {
        Finished(std::thread::Result<T>),
        Cancelled,
    }
    let (events, received) = mpsc::channel();
    let cancelled = events.clone();
    let _wake = token.as_ref().map(|token| {
        token.on_cancel(move || {
            let _ = cancelled.send(Event::Cancelled);
        })
    });
    submit(Box::new(move || {
        let work = worker_pending.lock().unwrap().take();
        let Some(work) = work else { return };
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _guard = CancellationGuard::new(token);
            let _rank = RankGuard::new(rank);
            cancellation::check()?;
            work()
        }));
        let _ = events.send(Event::Finished(outcome));
    }));
    loop {
        match received.recv().expect("worker lost its result") {
            Event::Finished(Ok(outcome)) => {
                cancellation::check()?;
                return outcome;
            }
            Event::Finished(Err(panic)) => std::panic::resume_unwind(panic),
            Event::Cancelled => {
                // Drop the withdrawn closure only after releasing the lock.
                let withdrawn = pending.lock().unwrap().take();
                if withdrawn.is_some() {
                    return Err(Cancelled.into());
                }
                // Already running: its token stops the solver/I/O, and
                // the result channel acknowledges actual worker cleanup.
            }
        }
    }
}

/// Run `work` on a Rayon worker. A caller outside the pool can withdraw the
/// job while it is still queued.
pub fn in_pool<R, E>(work: impl FnOnce() -> Result<R, E> + Send + 'static) -> Result<R, E>
where
    R: Send + 'static,
    E: From<Cancelled> + Send + 'static,
{
    if rayon::current_thread_index().is_none() {
        run_cancellable_job(rayon::spawn, work)
    } else {
        work()
    }
}

/// Like [`in_pool`], but a caller without a cancellation token keeps the work
/// on its own thread.
pub fn with_worker<R, E>(work: impl FnOnce() -> Result<R, E> + Send + 'static) -> Result<R, E>
where
    R: Send + 'static,
    E: From<Cancelled> + Send + 'static,
{
    cancellation::check()?;
    if cancellation::current().is_some() {
        in_pool(work)
    } else {
        work()
    }
}

/// Like an indexed parallel `map` followed by `collect::<Result<Vec<_>, _>>()`,
/// but a failed task stops its siblings, including their blocking subprocesses.
/// Keep the originating error: cancellation errors from siblings must not mask it.
/// When several tasks fail on their own, the first to fail in time is reported,
/// so which one can vary between runs; [`try_map_until`] reports in input order.
/// All admitted work is joined before returning; successful values retain input
/// order. Tasks must observe `cancellation::check` or register their blocking I/O.
///
/// Cancellation is local to this operation. An enclosing request can cancel it,
/// but a local failure does not cancel that request or poison a subsequent retry.
/// Nested maps keep using the worker pool. Work must not introduce independent
/// Rayon joins, which could steal a blocked ancestor's sibling.
///
/// Inputs must already be materialized. Accepting a parallel iterator would
/// allow upstream adapters to panic before our task guard can cancel siblings.
/// Put fallible or panicking computation in `work`, inside that guard.
///
/// ```compile_fail
/// use rayon::prelude::*;
/// use tamarin_utils::{cancellation::Cancelled, parallel::try_map};
/// let input = (0..2).into_par_iter().map(|i| if i == 1 { panic!() } else { i });
/// let _ = try_map(input, Ok::<_, Cancelled>);
/// ```
pub fn try_map<I, F, T, E>(items: Vec<I>, work: F) -> Result<Vec<T>, E>
where
    I: Send + 'static,
    F: Fn(I) -> Result<T, E> + Sync + Send + 'static,
    T: Send + 'static,
    E: From<Cancelled> + Send + 'static,
{
    map_fail_fast(items, no_helper, move |_, item| work(item))
}

/// Like [`try_map`], with a primary worker and optional helpers.
/// The caller's lane takes item zero and then further items, and calls
/// `work(None, item)`. Before claiming each item a helper lane calls
/// `acquire`: with a resource of its own it calls `work(Some(resource), item)`
/// and returns the resource afterwards, with [`Helper::Shared`] it works as
/// the caller's lane does, and with `None` it leaves. Acquisition may start
/// a resource under the installed cancellation token.
pub fn try_map_with_helpers<I, W, T, E>(
    items: Vec<I>,
    acquire: impl Fn() -> Option<Helper<W>> + Sync + Send + 'static,
    work: impl Fn(Option<W>, I) -> Result<T, E> + Sync + Send + 'static,
) -> Result<Vec<T>, E>
where
    I: Send + 'static,
    W: Send + 'static,
    T: Send + 'static,
    E: From<Cancelled> + Send + 'static,
{
    map_fail_fast(items, acquire, work)
}

/// Map independent CPU computations in input order, including inside a nested group.
pub fn map_independent<I: Send + 'static, T: Send + 'static>(
    items: Vec<I>,
    work: impl Fn(I) -> T + Sync + Send + 'static,
) -> Result<Vec<T>, Cancelled> {
    try_map(items, move |item| Ok(work(item)))
}

/// What a helper lane brings to the items it visits.
pub enum Helper<W> {
    /// A resource of its own, passed to the work.
    Own(W),
    /// Nothing: the work uses what the caller has, as the primary lane does.
    Shared,
}

fn no_helper() -> Option<Helper<()>> {
    Some(Helper::Shared)
}

fn map_fail_fast<I, W, T, E>(
    items: Vec<I>,
    acquire: impl Fn() -> Option<Helper<W>> + Sync + Send + 'static,
    work: impl Fn(Option<W>, I) -> Result<T, E> + Sync + Send + 'static,
) -> Result<Vec<T>, E>
where
    I: Send + 'static,
    W: Send + 'static,
    T: Send + 'static,
    E: From<Cancelled> + Send + 'static,
{
    cancellation::check()?;
    let scope = CancellationScope::new(cancellation::current());
    let token = scope.token();
    let error = Arc::new(Mutex::new(None));
    let worker_error = error.clone();
    let worker_token = token.clone();
    let visit = move |worker: Option<W>, item| {
        let token = &worker_token;
        let _guard = CancellationGuard::new(Some(token.clone()));
        cancellation::check()?;
        match work(worker, item) {
            Ok(value) => Ok(value),
            Err(failure) => {
                // Publish before waking cancelled siblings. Do not hold the
                // error lock while callbacks stop their blocking operations.
                let mut first = worker_error.lock().unwrap();
                if first.is_none() {
                    *first = Some(failure);
                }
                drop(first);
                token.cancel();
                Err(Cancelled)
            }
        }
    };
    let admission = CancellationScope::new(Some(token.clone()));
    let results = lane_map(items, token, admission, acquire, move |worker, _, item| {
        Some(visit(worker, item))
    })?
    .into_iter()
    // A failure stops the lanes before they claim the remaining items.
    .map(|result| result.unwrap_or(Err(Cancelled)));
    // An enclosing request cancellation takes precedence over incidental I/O
    // errors from killed children. Our local token never cancels that request.
    cancellation::check()?;
    let failure = error.lock().unwrap().take();
    match failure {
        Some(error) => Err(error),
        None => results.collect::<Result<Vec<_>, _>>().map_err(E::from),
    }
}

/// Evaluate an ordered prefix, stopping at the first error or value satisfying
/// `stop`, just as a sequential traversal would. Each item runs as a job of
/// its own ([`CancellationScope::job`]): a failure it could not return counts
/// like a returned error, in that it ends the traversal at that item, and
/// it is handed to the caller's job only if the item is part of the prefix
/// that is returned. Later speculative results may
/// finish first, but must never cancel an earlier task or change its outcome.
/// A terminal result cancels only its suffix; all started work is joined before
/// returning. Thus a required error cannot be trapped behind unbounded *later*
/// work, while an earlier solution can still supersede a speculative error.
/// Owns its inputs and closures so nested calls can keep using the worker pool
/// without entering a Rayon join. Waiting callers help only their descendants.
/// A cancellable caller outside Rayon can withdraw the job before pool entry.
/// Work must not introduce independent Rayon joins, which could steal a blocked
/// ancestor's sibling. Scheduling fairness across independent roots is not
/// guaranteed.
/// All user work and its captures finish before returning. A map and its
/// descendants share one ready queue with one entry per pending batch. At most
/// N reusable dispatch tasks per originating worker can remain queued in an
/// N-worker Rayon pool (at most N² across that pool).
/// Like [`try_map`], accepts only materialized inputs so all user computation
/// runs inside the task's cancellation-on-panic guard (including `stop`).
///
/// ```compile_fail
/// use rayon::prelude::*;
/// use tamarin_utils::{cancellation::Cancelled, parallel::try_map_until};
/// let input = (0..2).into_par_iter().map(|i| if i == 1 { panic!() } else { i });
/// let _ = try_map_until(input, Ok::<_, Cancelled>, |_| false);
/// ```
///
/// # Panics
///
/// A panic in `work` or `stop` propagates after all started work finishes,
/// even if the panicking task belongs to a discarded suffix.
pub fn try_map_until<I, F, P, T, E>(items: Vec<I>, work: F, stop: P) -> Result<Vec<T>, E>
where
    I: Send + 'static,
    F: Fn(I) -> Result<T, E> + Sync + Send + 'static,
    P: Fn(&T) -> bool + Sync + Send + 'static,
    T: Send + 'static,
    E: From<Cancelled> + Send + 'static,
{
    ordered_map(items, no_helper, move |_, item| work(item), stop)
}

/// Evaluate an ordered prefix with a primary worker and optional helpers.
/// The caller's lane takes item zero and then further items, and calls
/// `work(None, item)`. Before claiming each item a helper lane calls
/// `acquire`: with a resource of its own it calls `work(Some(resource), item)`
/// and returns the resource afterwards, with [`Helper::Shared`] it works as
/// the caller's lane does, and with `None` it leaves. Acquisition may start
/// a resource under the installed cancellation token.
pub fn try_map_until_with_helpers<I, W, T, E>(
    items: Vec<I>,
    acquire: impl Fn() -> Option<Helper<W>> + Sync + Send + 'static,
    work: impl Fn(Option<W>, I) -> Result<T, E> + Sync + Send + 'static,
    stop: impl Fn(&T) -> bool + Sync + Send + 'static,
) -> Result<Vec<T>, E>
where
    I: Send + 'static,
    W: Send + 'static,
    T: Send + 'static,
    E: From<Cancelled> + Send + 'static,
{
    ordered_map(items, acquire, work, stop)
}

// One map in progress. Its lanes claim the items in order. Only the primary
// lane has a reserved item; a helper claims the next one once it knows what
// it brings.
struct LaneMap<I, A, V, T> {
    admission: CancellationScope,
    pending: Mutex<std::iter::Enumerate<std::vec::IntoIter<I>>>,
    results: Mutex<Vec<Option<T>>>,
    ranks: Ranks,
    group: Arc<Group>,
    acquire: A,
    visit: V,
}

impl<I, A, V, T, W> LaneMap<I, A, V, T>
where
    I: Send + 'static,
    A: Fn() -> Option<Helper<W>> + Send + Sync + 'static,
    V: Fn(Option<W>, usize, I) -> Option<T> + Send + Sync + 'static,
    T: Send + 'static,
{
    fn run(self: &Arc<Self>, mut first: Option<(usize, I)>) {
        let primary = first.is_some();
        while first.is_some() || !self.admission.token().is_cancelled() {
            // A cancelled job that picked this lane up while waiting for a
            // value must not be kept here by another job's items.
            if !primary && cancellation::check().is_err() {
                return self.hand_back();
            }
            let lease = if primary {
                None
            } else {
                let helper = {
                    let _guard = CancellationGuard::new(Some(self.admission.token()));
                    (self.acquire)()
                };
                // Starting a resource can take a while.
                if cancellation::check().is_err() {
                    drop(helper);
                    return self.hand_back();
                }
                match helper {
                    Some(Helper::Own(resource)) => Some(resource),
                    Some(Helper::Shared) => None,
                    // The other lanes visit what is left.
                    None => return,
                }
            };
            let (next, pending) = {
                let mut queue = self.pending.lock().unwrap();
                (first.take().or_else(|| queue.next()), queue.len())
            };
            let Some((index, item)) = next else { break };
            // Stop helpers that are still starting a resource nobody needs.
            if pending == 0 {
                self.admission.token().cancel();
            }
            let _rank = self.ranks.enter(index);
            let Some(result) = (self.visit)(lease, index, item) else {
                self.group.items.fetch_sub(1, Ordering::Relaxed);
                break;
            };
            self.results.lock().unwrap()[index] = Some(result);
            self.group.items.fetch_sub(1, Ordering::Relaxed);
        }
        // Nobody will visit what is left. Drop it inside this job's panic
        // guard, and not while holding the queue.
        let skipped: Vec<_> = self.pending.lock().unwrap().by_ref().collect();
        self.group.items.fetch_sub(skipped.len(), Ordering::Relaxed);
        drop(skipped);
    }

    /// Queue this lane again for another worker.
    fn hand_back(self: &Arc<Self>) {
        if self.pending.lock().unwrap().len() == 0 {
            return;
        }
        // The job that is ending here still counts until it returns.
        self.group.remaining.fetch_add(1, Ordering::AcqRel);
        let lane = self.clone();
        let job = self.group.job(move || lane.run(None));
        self.group.dispatcher.submit(Batch {
            group: self.group.clone(),
            jobs: vec![job].into_iter(),
        });
    }
}

// Both fail-fast and ordered maps run here, with up to one lane per worker.
// The caller runs the primary lane and then waits. While it waits it may only
// run lanes of its own group and that group's descendants, even when another
// request shares the pool. Cancelling `admission` stops lanes from acquiring
// resources or claiming further items. An item that `visit` declines ends its
// lane, and its slot stays empty.
fn lane_map<I, W, T>(
    items: Vec<I>,
    token: CancellationToken,
    admission: CancellationScope,
    acquire: impl Fn() -> Option<Helper<W>> + Send + Sync + 'static,
    visit: impl Fn(Option<W>, usize, I) -> Option<T> + Send + Sync + 'static,
) -> Result<Vec<Option<T>>, Cancelled>
where
    I: Send + 'static,
    W: Send + 'static,
    T: Send + 'static,
{
    let count = items.len();
    let lanes = count.min(rayon::current_num_threads());
    if lanes < 2 {
        let _panic = CancelOnPanic(&token);
        let mut results: Vec<Option<T>> = (0..count).map(|_| None).collect();
        for (index, item) in items.into_iter().enumerate() {
            let Some(result) = visit(None, index, item) else {
                break;
            };
            results[index] = Some(result);
        }
        return Ok(results);
    }
    if rayon::current_thread_index().is_none() {
        return in_pool(move || lane_map(items, token, admission, acquire, visit));
    }
    let mut items = items.into_iter().enumerate();
    let first = items.next();
    let group = Group::new(Group::current_member(), token, lanes, count, None);
    let map = Arc::new(LaneMap {
        group: group.clone(),
        admission,
        pending: Mutex::new(items),
        results: Mutex::new((0..count).map(|_| None).collect()),
        ranks: Ranks::new(),
        acquire,
        visit,
    });
    let jobs = (1..lanes)
        .map(|_| {
            let helper = map.clone();
            group.job(move || helper.run(None))
        })
        .collect::<Vec<_>>()
        .into_iter();
    group.dispatcher.submit(Batch {
        group: group.clone(),
        jobs,
    });
    let primary = map.clone();
    group.job(move || primary.run(first))();
    // All user work has finished before errors or panics leave this operation.
    // Only bounded dispatcher tasks can remain queued in Rayon.
    group.join();
    Ok(std::mem::take(&mut *map.results.lock().unwrap()))
}

fn ordered_map<I, W, T, E>(
    items: Vec<I>,
    acquire: impl Fn() -> Option<Helper<W>> + Send + Sync + 'static,
    work: impl Fn(Option<W>, I) -> Result<T, E> + Sync + Send + 'static,
    stop: impl Fn(&T) -> bool + Sync + Send + 'static,
) -> Result<Vec<T>, E>
where
    I: Send + 'static,
    W: Send + 'static,
    T: Send + 'static,
    E: From<Cancelled> + Send + 'static,
{
    cancellation::check()?;
    let scope = CancellationScope::new(cancellation::current());
    let token = scope.token();
    // Each item is a job of its own: a later one is speculative until the
    // earlier ones have finished without stopping the traversal.
    let children: Arc<Vec<_>> = Arc::new(
        (0..items.len())
            .map(|_| CancellationScope::job(Some(token.clone())))
            .collect(),
    );
    let end = Arc::new(AtomicUsize::new(children.len()));
    let admission = CancellationScope::new(Some(token.clone()));
    let stop_admission = admission.token();
    let worker_end = end.clone();
    let jobs = children.clone();
    let visit = move |worker: Option<W>, index: usize, item| {
        let end = &worker_end;
        let children = &jobs;
        let _guard = CancellationGuard::new(Some(children[index].token()));
        if index > end.load(Ordering::Relaxed) || cancellation::check().is_err() {
            return None;
        }
        let result = work(worker, item);
        // A job that failed without returning the failure ends the traversal
        // where it stands, as a returned error does: its value may rest on a
        // placeholder, so nothing after it is wanted.
        if children[index].token().own_failure().is_some()
            || match &result {
                Ok(value) => stop(value),
                Err(_) => true,
            }
        {
            let previous = end.fetch_min(index, Ordering::Relaxed);
            if index < previous {
                stop_admission.cancel();
                // Do not hold a result lock while subprocess cleanup executes.
                // Earlier tasks stay live even if a later task fails first.
                // Cancel through the previous cutoff, inclusive. That task
                // handles cancellation of the suffix beyond its own index.
                let suffix_end = previous.saturating_add(1).min(children.len());
                for child in &children[index + 1..suffix_end] {
                    child.token().cancel();
                }
            }
        }
        Some(result)
    };
    let results = lane_map(items, token.clone(), admission, acquire, visit)?;
    cancellation::check()?;
    let used = end.load(Ordering::Relaxed).saturating_add(1);
    // The caller gets the results of this prefix, so their jobs' failures
    // are the caller's from here on. The failures of the discarded suffix
    // go with it.
    for failure in children
        .iter()
        .take(used)
        .filter_map(|job| job.token().own_failure())
    {
        token.inherit(failure);
    }
    results
        .into_iter()
        .take(used)
        .map(|result| result.expect("required prefix was not cancelled"))
        .collect()
}

struct CancelOnPanic<'a>(&'a CancellationToken);
impl Drop for CancelOnPanic<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.0.cancel();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;
    use std::time::Duration;

    #[derive(Debug, PartialEq, Eq)]
    enum Error {
        Cancelled,
        Failed,
    }
    impl From<Cancelled> for Error {
        fn from(_: Cancelled) -> Self {
            Self::Cancelled
        }
    }

    fn pool() -> rayon::ThreadPool {
        rayon::ThreadPoolBuilder::new()
            .num_threads(2)
            .build()
            .unwrap()
    }

    /// A job failure that counts how often it left the outermost job.
    struct Failed(&'static str, AtomicUsize);

    impl Failed {
        fn new(name: &'static str) -> Arc<Self> {
            Arc::new(Self(name, AtomicUsize::new(0)))
        }
        fn escalations(&self) -> usize {
            self.1.load(Ordering::Relaxed)
        }
    }

    impl cancellation::JobFailure for Failed {
        fn escalate(&self) {
            self.1.fetch_add(1, Ordering::Relaxed);
        }
        fn as_any(&self) -> &dyn std::any::Any {
            self
        }
    }

    fn name(failure: Option<cancellation::Failure>) -> Option<&'static str> {
        failure.map(|failure| failure.as_any().downcast_ref::<Failed>().unwrap().0)
    }

    /// The speculative item of an ordered map fails while it is still
    /// wanted, and only then does the earlier item stop the traversal. The
    /// failure is discarded with the item, for one worker and for several.
    #[test]
    fn ordered_map_discards_the_failure_of_a_discarded_job() {
        let failed = Failed::new("speculative");
        let pool = pool();
        let outcome = pool.install(|| {
            let job = CancellationScope::job(None);
            let _guard = CancellationGuard::new(Some(job.token()));
            let (recorded, wait) = mpsc::channel();
            let wait = Mutex::new(wait);
            let failure = failed.clone();
            let results = try_map_until(
                vec![0, 1],
                move |item| {
                    if item == 0 {
                        // Stop only once the later item has failed.
                        wait.lock()
                            .unwrap()
                            .recv_timeout(Duration::from_secs(10))
                            .unwrap();
                    } else {
                        assert!(cancellation::check().is_ok());
                        let failure = failure.clone();
                        cancellation::fail_job(move || failure).unwrap();
                        recorded.send(()).unwrap();
                    }
                    Ok::<_, Error>(item)
                },
                |item| *item == 0,
            );
            (results, name(job.token().own_failure()))
        });
        assert_eq!(outcome, (Ok(vec![0]), None));
        assert_eq!(failed.escalations(), 0);
    }

    /// A job of the returned prefix that failed without returning an error
    /// ends the traversal like one that returned it, and its failure
    /// becomes the caller's: the job around the map holds it, or it is
    /// escalated when there is none. One worker and two behave alike.
    #[test]
    fn ordered_map_hands_on_the_failure_of_a_used_job() {
        for threads in [1, 2] {
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build()
                .unwrap();
            let run = |failed: Arc<Failed>| {
                try_map_until(
                    vec![0, 1, 2, 3],
                    move |item| {
                        if item == 1 {
                            let failure = failed.clone();
                            cancellation::fail_job(move || failure).unwrap();
                            // The rest of the job sees its own failure.
                            assert_eq!(name(cancellation::job_failure()), Some("used"));
                        } else if item > 1 {
                            // Later jobs are speculative. They never see a
                            // failure of the job before them, and are cut.
                            assert_eq!(name(cancellation::job_failure()), None);
                            std::thread::sleep(Duration::from_millis(20));
                            cancellation::check()?;
                        }
                        Ok::<_, Error>(item)
                    },
                    |_| false,
                )
            };
            let failed = Failed::new("used");
            let inner = failed.clone();
            let outcome = pool.install(move || {
                let job = CancellationScope::job(None);
                let _guard = CancellationGuard::new(Some(job.token()));
                (run(inner), name(job.token().own_failure()))
            });
            assert_eq!(outcome, (Ok(vec![0, 1]), Some("used")), "{threads}");
            assert_eq!(failed.escalations(), 0);

            // No job around the map.
            let failed = Failed::new("used");
            let inner = failed.clone();
            assert_eq!(pool.install(move || run(inner)), Ok(vec![0, 1]));
            assert_eq!(failed.escalations(), 1, "{threads}");
            // Nor one around its caller's request.
            let failed = Failed::new("used");
            let inner = failed.clone();
            let request = CancellationToken::default();
            let outcome = pool.install(move || {
                let _guard = CancellationGuard::new(Some(request.clone()));
                (run(inner), name(request.failure()))
            });
            assert_eq!(outcome, (Ok(vec![0, 1]), None));
            assert_eq!(failed.escalations(), 1, "{threads}");
        }
    }

    /// The earliest failed job of the prefix is the one that counts, also
    /// when a later job failed first in time, and an error an earlier job
    /// returns supersedes both.
    #[test]
    fn ordered_map_reports_failures_in_traversal_order() {
        let pool = pool();
        let run = |error_first: bool| {
            let (early, late) = (Failed::new("early"), Failed::new("late"));
            let failures = (early.clone(), late.clone());
            let outcome = pool.install(move || {
                let job = CancellationScope::job(None);
                let _guard = CancellationGuard::new(Some(job.token()));
                let (recorded, wait) = mpsc::channel();
                let wait = Mutex::new(wait);
                let results = try_map_until(
                    vec![0, 1],
                    move |item| {
                        if item == 1 {
                            let failure = failures.1.clone();
                            cancellation::fail_job(move || failure).unwrap();
                            recorded.send(()).unwrap();
                            return Ok(item);
                        }
                        wait.lock()
                            .unwrap()
                            .recv_timeout(Duration::from_secs(10))
                            .unwrap();
                        if error_first {
                            return Err(Error::Failed);
                        }
                        let failure = failures.0.clone();
                        cancellation::fail_job(move || failure).unwrap();
                        Ok(item)
                    },
                    |_| false,
                );
                (results, name(job.token().own_failure()))
            });
            assert_eq!(early.escalations() + late.escalations(), 0);
            outcome
        };
        assert_eq!(run(false), (Ok(vec![0]), Some("early")));
        assert_eq!(run(true), (Err(Error::Failed), None));
    }

    /// Every item of a fail-fast map is wanted, so its jobs have no scope
    /// of their own: a failure goes straight to the job around the map.
    #[test]
    fn fail_fast_map_records_failures_on_the_job_around_it() {
        let pool = pool();
        let failed = Failed::new("item");
        let inner = failed.clone();
        let outcome = pool.install(move || {
            let job = CancellationScope::job(None);
            let _guard = CancellationGuard::new(Some(job.token()));
            let results = try_map(vec![0, 1], move |item| {
                if item == 1 {
                    let failure = inner.clone();
                    cancellation::fail_job(move || failure).unwrap();
                }
                Ok::<_, Error>(item)
            });
            (results, name(job.token().own_failure()))
        });
        assert_eq!(outcome, (Ok(vec![0, 1]), Some("item")));
        assert_eq!(failed.escalations(), 0);
        // Without a job around the map there is nothing to hold it, and the
        // caller records it for the whole run.
        let held = pool.install(|| {
            try_map(vec![0, 1], |_| {
                Ok::<_, Error>(
                    cancellation::fail_job(|| -> cancellation::Failure {
                        panic!("no job to hold a failure")
                    })
                    .is_some(),
                )
            })
        });
        assert_eq!(held, Ok(vec![false, false]));
    }

    /// A value built under a failed job is not shared: the job that built
    /// it keeps the failure, and the next caller builds its own.
    #[test]
    fn shared_once_keeps_no_value_of_a_failed_job() {
        let cell = SharedOnce::<usize>::default();
        let failed = Failed::new("build");
        {
            let job = CancellationScope::job(None);
            let _guard = CancellationGuard::new(Some(job.token()));
            let failure = failed.clone();
            assert_eq!(
                cell.get_or_try_init(move || {
                    cancellation::fail_job(move || failure).unwrap();
                    Ok::<_, Error>(1)
                }),
                Err(Error::Cancelled)
            );
            assert_eq!(cell.get(), None);
            assert_eq!(name(job.token().own_failure()), Some("build"));
            // Nor one built after the job failed.
            assert_eq!(
                cell.get_or_try_init(|| Ok::<_, Error>(2)),
                Err(Error::Cancelled)
            );
            assert_eq!(cell.get(), None);
            // A value that is there already is still read.
            let ready = SharedOnce::<usize>::default();
            {
                let _outside = CancellationGuard::new(None);
                assert_eq!(ready.get_or_try_init(|| Ok::<_, Error>(3)), Ok(&3));
            }
            assert_eq!(
                ready.get_or_try_init(|| -> Result<usize, Error> { panic!("built already") }),
                Ok(&3)
            );
        }
        assert_eq!(cell.get_or_try_init(|| Ok::<_, Error>(7)), Ok(&7));
        assert_eq!(cell.get(), Some(&7));
        assert_eq!(failed.escalations(), 0);
    }

    // A cancellable operation which cannot finish until its sibling fails.
    fn wait_for_cancellation(started: &mpsc::Sender<()>) -> Result<usize, Error> {
        let (cancelled, wait) = mpsc::channel();
        let _registration = cancellation::current().unwrap().on_cancel(move || {
            cancelled.send(()).unwrap();
        });
        started.send(()).unwrap();
        wait.recv_timeout(Duration::from_secs(10)).unwrap();
        cancellation::check()?;
        panic!("callback fired without cancellation");
    }

    // Item 1 builds the value, and reports the ranks of a nested map once
    // item 0 of `waiters` is waiting for it.
    fn ranks_in_a_build_with_a_waiter(waiters: Vec<usize>) -> (Vec<Vec<u32>>, u64, u64) {
        let cell = Arc::new(SharedOnce::<(Vec<Vec<u32>>, u64, u64)>::default());
        let building = Arc::new(std::sync::Barrier::new(2));
        let built = cell.clone();
        let build = building.clone();
        let builder = std::thread::spawn(move || {
            pool().install(|| {
                try_map(vec![0, 1], move |index| {
                    if index == 0 {
                        return Ok(());
                    }
                    let build = build.clone();
                    built.get_or_try_init(move || {
                        let own = Rank::current().unwrap();
                        build.wait();
                        // Give the waiter time to block on this build.
                        let waited = std::time::Instant::now();
                        while !Rank::current().unwrap().precedes(&own)
                            && waited.elapsed() < Duration::from_millis(300)
                        {
                            std::thread::yield_now();
                        }
                        let nested = try_map(vec![0, 1], |_| {
                            Ok::<_, Cancelled>(Rank::current().unwrap().0.path.clone())
                        })?;
                        Ok::<_, Cancelled>((nested, own.0.root, Rank::current().unwrap().0.root))
                    })?;
                    Ok::<_, Cancelled>(())
                })
            })
        });
        let waiting = cell.clone();
        pool()
            .install(|| {
                try_map(waiters, move |index| {
                    if index == 0 {
                        building.wait();
                        waiting.get_or_try_init(|| -> Result<_, Cancelled> {
                            panic!("the value is already being built")
                        })?;
                    }
                    Ok::<_, Cancelled>(())
                })
            })
            .unwrap();
        builder.join().unwrap().unwrap();
        cell.get().unwrap().clone()
    }

    #[test]
    fn a_waiter_from_another_tree_does_not_lend_its_rank() {
        let (nested, own_root, root_during_build) = ranks_in_a_build_with_a_waiter(vec![0, 1]);
        assert_eq!(own_root, root_during_build);
        assert_eq!(nested, [[1, 0], [1, 1]]);
    }

    // Item 2 builds a value. Item 1 waits for it first, and the build starts
    // a nested map; only then does item 0 wait too.
    #[test]
    fn a_second_earlier_waiter_lends_its_rank_to_jobs_already_started() {
        use std::sync::Barrier;
        let cell = Arc::new(SharedOnce::<(Vec<bool>, bool)>::default());
        let building = Arc::new(Barrier::new(2));
        let (nested_started, nested) = mpsc::channel::<()>();
        let nested = Mutex::new(nested);
        let first_waiter = Arc::new(Mutex::new(None::<Rank>));
        let built = cell.clone();
        rayon::ThreadPoolBuilder::new()
            .num_threads(3)
            .build()
            .unwrap()
            .install(|| {
                try_map(vec![0usize, 1, 2], move |index| {
                    let being_built = || -> Result<_, Cancelled> { panic!("being built") };
                    match index {
                        0 => {
                            nested
                                .lock()
                                .unwrap()
                                .recv_timeout(Duration::from_secs(5))
                                .unwrap();
                            built.get_or_try_init(being_built)?;
                        }
                        1 => {
                            *first_waiter.lock().unwrap() = Rank::current();
                            building.wait();
                            built.get_or_try_init(being_built)?;
                        }
                        _ => {
                            let (building, first_waiter, nested_started) = (
                                building.clone(),
                                first_waiter.clone(),
                                Mutex::new(nested_started.clone()),
                            );
                            built.get_or_try_init(move || {
                                let own = Rank::current().unwrap();
                                building.wait();
                                while !Rank::current().unwrap().precedes(&own) {
                                    cancellation::check()?;
                                    std::thread::yield_now();
                                }
                                let first = first_waiter.lock().unwrap().clone().unwrap();
                                let seen = first.clone();
                                let nested = try_map(vec![0usize, 1], move |_| {
                                    let _ = nested_started.lock().unwrap().send(());
                                    let started = std::time::Instant::now();
                                    while !Rank::current().unwrap().precedes(&seen)
                                        && started.elapsed() < Duration::from_secs(5)
                                    {
                                        std::thread::sleep(Duration::from_millis(1));
                                    }
                                    Ok::<_, Cancelled>(Rank::current().unwrap().precedes(&seen))
                                })?;
                                Ok::<_, Cancelled>((
                                    nested,
                                    Rank::current().unwrap().precedes(&first),
                                ))
                            })?;
                        }
                    }
                    Ok::<_, Cancelled>(())
                })
            })
            .unwrap();
        assert_eq!(cell.get().unwrap(), &(vec![true, true], true));
    }

    #[test]
    fn a_shared_once_build_takes_the_rank_of_an_earlier_waiter() {
        let cell = Arc::new(SharedOnce::<Vec<Vec<u32>>>::default());
        let building = Arc::new(std::sync::Barrier::new(2));
        let built = cell.clone();
        pool()
            .install(|| {
                try_map(vec![0, 1], move |index| {
                    if index == 0 {
                        building.wait();
                        built.get_or_try_init(|| -> Result<_, Cancelled> {
                            panic!("the value is already being built")
                        })?;
                        return Ok(());
                    }
                    let building = building.clone();
                    built.get_or_try_init(move || {
                        let own = Rank::current().unwrap();
                        building.wait();
                        // The waiter lends its rank just before it blocks.
                        while !Rank::current().unwrap().precedes(&own) {
                            cancellation::check()?;
                            std::thread::yield_now();
                        }
                        // Jobs inside the build keep their order among themselves.
                        try_map(vec![0, 1], |_| {
                            Ok::<_, Cancelled>(Rank::current().unwrap().0.path.clone())
                        })
                    })?;
                    Ok::<_, Cancelled>(())
                })
            })
            .unwrap();
        assert_eq!(cell.get().unwrap(), &[[0, 0], [0, 1]]);
    }

    #[test]
    fn a_helper_that_leaves_does_not_take_the_remaining_items_with_it() {
        let result = pool().install(|| {
            try_map_until_with_helpers(
                (0..50).collect(),
                || None::<Helper<()>>,
                |_, item: usize| {
                    std::thread::sleep(Duration::from_millis(1));
                    Ok::<_, Error>(item)
                },
                |_| false,
            )
        });
        assert_eq!(result, Ok((0..50).collect()));
    }

    #[test]
    fn a_stopped_map_no_longer_counts_as_split() {
        let depth = pool().install(|| {
            try_map_until(
                vec![0, 1, 2, 3],
                |index| {
                    if index != 0 {
                        return Ok::<_, Error>(usize::MAX);
                    }
                    let started = std::time::Instant::now();
                    while active_split_depth() > 0 && started.elapsed() < Duration::from_secs(5) {
                        std::thread::sleep(Duration::from_millis(1));
                    }
                    Ok(active_split_depth())
                },
                |depth| *depth == usize::MAX,
            )
        });
        assert_eq!(depth.unwrap()[0], 0);
    }

    #[test]
    fn a_cancelled_waiter_hands_a_borrowed_lane_back() {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(3)
            .build()
            .unwrap();
        let cell = Arc::new(SharedOnce::<usize>::default());
        let (helping, helped) = mpsc::channel::<()>();
        let helped = Mutex::new(helped);
        let waiter = Arc::new(Mutex::new(None));
        let unfinished_when_left = Arc::new(Mutex::new(None));
        let (shared, left) = (cell.clone(), unfinished_when_left.clone());
        let building = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let result = pool.install(move || {
            try_map_until(
                vec![0, 1, 2],
                move |index| match index {
                    0 => {
                        let (waiter, helping) = (waiter.clone(), Mutex::new(helping.clone()));
                        let building = building.clone();
                        shared
                            .get_or_try_init(move || {
                                building.store(true, std::sync::atomic::Ordering::SeqCst);
                                try_map((0..60).collect(), move |item: usize| {
                                    // The build does not get ahead of the waiter.
                                    let waiting = loop {
                                        match *waiter.lock().unwrap() {
                                            Some(waiting) => break waiting,
                                            None => std::thread::yield_now(),
                                        }
                                    };
                                    if std::thread::current().id() == waiting {
                                        let _ = helping.lock().unwrap().send(());
                                    }
                                    std::thread::sleep(Duration::from_millis(10));
                                    Ok::<_, Cancelled>(item)
                                })
                                .map(|items| items.into_iter().sum())
                            })
                            .copied()
                    }
                    // Stop the map once the waiter is running the builder's items.
                    1 => {
                        let helped = helped.lock().unwrap();
                        helped.recv_timeout(Duration::from_secs(10)).unwrap();
                        Ok(usize::MAX)
                    }
                    _ => {
                        // The waiter does not get ahead of the build.
                        while !building.load(std::sync::atomic::Ordering::SeqCst) {
                            std::thread::yield_now();
                        }
                        *waiter.lock().unwrap() = Some(std::thread::current().id());
                        let value = shared.get_or_try_init(|| -> Result<_, Cancelled> {
                            panic!("the value is already being built")
                        });
                        *left.lock().unwrap() = Some(shared.get().is_none());
                        value.copied()
                    }
                },
                |value| *value == usize::MAX,
            )
        });
        assert_eq!(result, Ok(vec![(0..60).sum(), usize::MAX]));
        assert_eq!(*unfinished_when_left.lock().unwrap(), Some(true));
    }

    #[test]
    fn shared_once_retries_a_failed_initializer_and_caches_a_value() {
        let cell = SharedOnce::default();
        assert_eq!(
            cell.get_or_try_init(|| Err::<usize, _>(Error::Failed)),
            Err(Error::Failed)
        );
        assert_eq!(cell.get(), None);
        assert_eq!(cell.get_or_try_init(|| Ok::<_, Error>(7)), Ok(&7));
        assert_eq!(
            cell.get_or_try_init(|| -> Result<usize, Error> { panic!("already initialized") }),
            Ok(&7)
        );
    }

    #[test]
    fn shared_once_builds_once_for_contending_workers_of_one_tree() {
        let builds = Arc::new(AtomicUsize::new(0));
        let cell = Arc::new(SharedOnce::default());
        let values = pool().install(|| {
            let builds = builds.clone();
            try_map((0..8).collect(), move |_| {
                let builds = builds.clone();
                cell.get_or_try_init(move || {
                    builds.fetch_add(1, Ordering::SeqCst);
                    // The builder's own map needs the workers that are
                    // waiting for this value.
                    try_map((0..8).collect(), |i: usize| {
                        std::thread::sleep(Duration::from_millis(2));
                        Ok::<_, Error>(i)
                    })
                    .map(|parts| parts.into_iter().sum::<usize>())
                })
                .copied()
            })
        });
        assert_eq!(values, Ok(vec![28; 8]));
        assert_eq!(builds.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn a_shared_once_waiter_rebuilds_after_the_builder_is_cancelled() {
        let cell = Arc::new(SharedOnce::default());
        let (entered, started) = mpsc::channel();
        std::thread::scope(|scope| {
            let cell = &cell;
            let token = CancellationToken::default();
            let request = token.clone();
            let builder = scope.spawn(move || {
                let _guard = CancellationGuard::new(Some(request));
                cell.get_or_try_init(|| wait_for_cancellation(&entered))
                    .copied()
            });
            started.recv_timeout(Duration::from_secs(5)).unwrap();
            let waiter = scope.spawn(move || cell.get_or_try_init(|| Ok::<_, Error>(2)).copied());
            token.cancel();
            assert_eq!(builder.join().unwrap(), Err(Error::Cancelled));
            assert_eq!(waiter.join().unwrap(), Ok(2));
        });
        assert_eq!(cell.get(), Some(&2));
    }

    #[test]
    fn a_cancelled_shared_once_waiter_leaves_while_the_build_continues() {
        let cell = Arc::new(SharedOnce::default());
        let (entered, started) = mpsc::channel();
        let (release, blocked) = mpsc::channel::<()>();
        std::thread::scope(|scope| {
            let cell = &cell;
            let builder = scope.spawn(move || {
                cell.get_or_try_init(|| {
                    entered.send(()).unwrap();
                    blocked.recv_timeout(Duration::from_secs(10)).unwrap();
                    Ok::<_, Error>(1)
                })
                .copied()
            });
            started.recv_timeout(Duration::from_secs(5)).unwrap();
            let token = CancellationToken::default();
            let request = token.clone();
            let waiter = scope.spawn(move || {
                let _guard = CancellationGuard::new(Some(request));
                cell.get_or_try_init(|| -> Result<usize, Error> { panic!("second build") })
                    .copied()
            });
            token.cancel();
            assert_eq!(waiter.join().unwrap(), Err(Error::Cancelled));
            assert_eq!(cell.get(), None);
            release.send(()).unwrap();
            assert_eq!(builder.join().unwrap(), Ok(1));
        });
        assert_eq!(cell.get(), Some(&1));
    }

    #[test]
    fn cancelled_admission_retracts_queued_work_and_joins_started_work() {
        for admitted in [false, true] {
            let (submit, queued) = mpsc::channel();
            let (entered, started) = mpsc::channel();
            let (release, blocked) = mpsc::channel();
            let (finished, result) = mpsc::channel();
            let token = CancellationToken::default();
            let request = token.clone();
            std::thread::scope(|scope| {
                scope.spawn(move || {
                    let _guard = CancellationGuard::new(Some(request));
                    let outcome = run_cancellable_job(
                        |job| submit.send(job).unwrap(),
                        move || {
                            entered.send(()).unwrap();
                            blocked.recv_timeout(Duration::from_secs(5)).unwrap();
                            Ok::<_, Error>(())
                        },
                    );
                    finished.send(outcome).unwrap();
                });
                let job = queued.recv_timeout(Duration::from_secs(5)).unwrap();
                if admitted {
                    scope.spawn(job);
                    started.recv_timeout(Duration::from_secs(5)).unwrap();
                    token.cancel();
                    assert!(result.recv_timeout(Duration::from_millis(30)).is_err());
                    release.send(()).unwrap();
                } else {
                    token.cancel();
                    assert_eq!(
                        result.recv_timeout(Duration::from_secs(2)).unwrap(),
                        Err(Error::Cancelled)
                    );
                    job();
                    assert!(started.try_recv().is_err());
                    return;
                }
                assert_eq!(
                    result.recv_timeout(Duration::from_secs(2)).unwrap(),
                    Err(Error::Cancelled)
                );
            });
        }
    }

    #[test]
    fn admitted_panic_reaches_the_caller_and_restores_worker_state() {
        let pool = pool();
        let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _guard = CancellationGuard::new(Some(CancellationToken::default()));
            run_cancellable_job(
                |job| pool.spawn(job),
                || -> Result<(), Error> {
                    panic!("admitted job failed");
                },
            )
        }));
        assert!(panic.is_err());
        assert!(pool
            .broadcast(|_| cancellation::current().is_none())
            .into_iter()
            .all(|clear| clear));
    }

    #[test]
    fn failure_cancels_active_sibling_preserves_error_and_allows_retry() {
        let pool = pool();
        let parent = CancellationToken::default();
        pool.install(|| {
            let _guard = CancellationGuard::new(Some(parent.clone()));
            let (started, wait) = mpsc::channel();
            let wait = Mutex::new(wait);
            let result = try_map((0..2).collect(), move |i| {
                if i == 0 {
                    wait_for_cancellation(&started)
                } else {
                    wait.lock()
                        .unwrap()
                        .recv_timeout(Duration::from_secs(10))
                        .unwrap();
                    Err(Error::Failed)
                }
            });
            assert_eq!(result, Err(Error::Failed));
            assert!(!parent.is_cancelled());
            assert_eq!(
                try_map((0..8).collect(), Ok::<_, Error>),
                Ok((0..8).collect())
            );
        });
        assert!(pool
            .broadcast(|_| cancellation::current().is_none())
            .into_iter()
            .all(|v| v));
    }

    #[test]
    fn nested_failure_cancels_outer_sibling_without_losing_original_error() {
        let (started, wait) = mpsc::channel();
        let wait = Mutex::new(wait);
        let result = pool().install(|| {
            try_map((0..2).collect(), move |i| {
                if i == 0 {
                    wait_for_cancellation(&started)
                } else {
                    wait.lock()
                        .unwrap()
                        .recv_timeout(Duration::from_secs(10))
                        .unwrap();
                    try_map((0..1).collect(), |_| Err::<usize, _>(Error::Failed))?;
                    Ok(1)
                }
            })
        });
        assert_eq!(result, Err(Error::Failed));
    }

    #[test]
    fn cancelled_map_returns_while_unrelated_work_is_blocked() {
        let pool = pool();
        let token = CancellationToken::default();
        let worker_token = token.clone();
        let (done, result) = mpsc::channel();
        let (started, sibling) = mpsc::channel();
        let (queued, pending) = mpsc::channel();
        let (entered, unrelated) = mpsc::channel();
        let (release, blocked) = mpsc::channel::<()>();
        let blocked = Mutex::new(Some(blocked));
        let sibling = Mutex::new(sibling);
        pool.spawn(move || {
            let _guard = CancellationGuard::new(Some(worker_token));
            let outcome = try_map(vec![0, 1], move |item| {
                if item == 1 {
                    return wait_for_cancellation(&started);
                }
                sibling
                    .lock()
                    .unwrap()
                    .recv_timeout(Duration::from_secs(5))
                    .unwrap();
                let blocked = blocked.lock().unwrap().take().unwrap();
                let entered = entered.clone();
                rayon::spawn(move || {
                    let _ = entered.send(());
                    let _ = blocked.recv();
                });
                queued.send(()).unwrap();
                Ok(0)
            });
            let _ = done.send(outcome);
        });
        pending.recv_timeout(Duration::from_secs(5)).unwrap();
        // Give a coordinator using an unrestricted Rayon join a chance to
        // pick up the unrelated job before stopping its own remaining sibling.
        let _ = unrelated.recv_timeout(Duration::from_millis(100));
        token.cancel();
        let outcome = result.recv_timeout(Duration::from_secs(2));
        drop(release);
        assert_eq!(outcome, Ok(Err(Error::Cancelled)));
    }

    #[test]
    fn parent_cancellation_reaches_nested_work() {
        let parent = CancellationToken::default();
        let (started, wait) = mpsc::channel();
        let token = parent.clone();
        let worker = std::thread::spawn(move || {
            pool().install(|| {
                let _guard = CancellationGuard::new(Some(token));
                try_map((0..1).collect(), move |_| {
                    let started = started.clone();
                    try_map((0..1).collect(), move |_| wait_for_cancellation(&started))
                })
            })
        });
        wait.recv_timeout(Duration::from_secs(10)).unwrap();
        parent.cancel();
        assert_eq!(worker.join().unwrap(), Err(Error::Cancelled));
    }

    #[test]
    fn nested_work_can_use_workers_after_outer_tasks_have_started() {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(3)
            .build()
            .unwrap();
        let outer_started = std::sync::Barrier::new(2);
        let (started, wait) = mpsc::channel();
        let wait = Arc::new(Mutex::new(wait));
        pool.install(|| {
            try_map(vec![0, 1], move |outer| {
                outer_started.wait();
                if outer == 0 {
                    let started = started.clone();
                    let wait = wait.clone();
                    let workers = try_map(vec![0, 1], move |inner| {
                        let worker = std::thread::current().id();
                        if inner == 0 {
                            let other = wait
                                .lock()
                                .unwrap()
                                .recv_timeout(Duration::from_secs(10))
                                .expect("nested sibling must be able to start");
                            assert_ne!(worker, other);
                        } else {
                            started.send(worker).unwrap();
                        }
                        Ok::<_, Error>(worker)
                    })?;
                    assert_ne!(workers[0], workers[1]);
                }
                Ok::<_, Error>(())
            })
            .unwrap();
        });
        assert!(pool
            .broadcast(|_| CURRENT_GROUP.with(|group| group.borrow().is_none()))
            .into_iter()
            .all(|clear| clear));
    }

    #[test]
    fn waiting_caller_helps_descendants_in_a_saturated_pool() {
        let pool = pool();
        pool.install(|| {
            let caller = std::thread::current().id();
            let barrier = Arc::new(std::sync::Barrier::new(2));
            let results = try_map_until(
                vec![0, 1],
                move |_| {
                    barrier.wait();
                    if std::thread::current().id() == caller {
                        return Ok::<_, Error>(Vec::new());
                    }
                    let (send, receive) = mpsc::channel();
                    let receive = Mutex::new(receive);
                    try_map_until(
                        vec![0, 1],
                        move |index| {
                            assert_eq!(rayon::current_num_threads(), 2);
                            if index == 0 {
                                let other = receive
                                    .lock()
                                    .unwrap()
                                    .recv_timeout(Duration::from_secs(10))
                                    .expect("waiting parent must help its descendant");
                                assert_ne!(std::thread::current().id(), other);
                            } else {
                                send.send(std::thread::current().id()).unwrap();
                            }
                            Ok::<_, Error>(index)
                        },
                        |_| false,
                    )
                },
                |_| false,
            )
            .unwrap();
            assert_eq!(
                results.into_iter().flatten().collect::<Vec<_>>(),
                vec![0, 1]
            );
        });
        assert!(pool
            .broadcast(|_| CURRENT_GROUP.with(|cell| cell.borrow().is_none()))
            .into_iter()
            .all(|clear| clear));
    }

    // Called from a two-worker pool. Keep its other worker out of Rayon's
    // event loop until the sender signals that queued tasks may run.
    fn park_other_worker() -> mpsc::Sender<()> {
        let (started, start) = mpsc::channel();
        let (release, wait) = mpsc::channel();
        rayon::spawn(move || {
            started.send(()).unwrap();
            let _ = wait.recv_timeout(Duration::from_secs(10));
        });
        start.recv_timeout(Duration::from_secs(10)).unwrap();
        release
    }

    #[test]
    fn skipped_input_drop_panic_cancels_required_sibling() {
        struct Item(usize);
        impl Drop for Item {
            fn drop(&mut self) {
                if self.0 == 2 {
                    panic!("skipped input dropped");
                }
            }
        }
        let parent = CancellationToken::default();
        let token = parent.clone();
        let (done, finished) = mpsc::channel();
        let worker = std::thread::spawn(move || {
            let outcome = std::panic::catch_unwind(|| {
                pool().install(|| {
                    let _guard = CancellationGuard::new(Some(token));
                    let (started, start) = mpsc::channel();
                    let start = Mutex::new(start);
                    try_map_until(
                        vec![Item(0), Item(1), Item(2)],
                        move |item| {
                            match item.0 {
                                0 => {
                                    wait_for_cancellation(&started)?;
                                }
                                1 => {
                                    start
                                        .lock()
                                        .unwrap()
                                        .recv_timeout(Duration::from_secs(10))
                                        .unwrap();
                                }
                                _ => panic!("skipped input must not execute"),
                            }
                            Ok::<_, Error>(item.0)
                        },
                        |_| true,
                    )
                })
            });
            done.send(outcome.map_err(|panic| *panic.downcast::<&str>().unwrap()))
                .unwrap();
        });
        let outcome = finished.recv_timeout(Duration::from_secs(5));
        parent.cancel();
        worker.join().unwrap();
        assert_eq!(outcome, Ok(Err("skipped input dropped")));
    }

    #[test]
    fn completed_descendants_leave_no_ancestor_or_dispatch_backlog() {
        let pool = pool();
        pool.install(|| {
            let release = park_other_worker();
            let capture = Arc::new(());
            let weak = Arc::downgrade(&capture);
            try_map_until(
                vec![0, 1],
                move |outer| {
                    assert!(Arc::strong_count(&capture) >= 1);
                    if outer == 0 {
                        let group = CURRENT_GROUP.with(|cell| cell.borrow().clone().unwrap());
                        for _ in 0..5_000 {
                            assert_eq!(
                                try_map_until(vec![0, 1], Ok::<_, Error>, |_| false)?,
                                vec![0, 1]
                            );
                            // Only the unstarted outer sibling may remain queued.
                            let state = group.dispatcher.state.lock();
                            assert_eq!(state.ready.len(), 1);
                            assert_eq!(state.ready[0].jobs.len(), 1);
                            assert!(state.scheduled <= 2);
                        }
                    }
                    Ok::<_, Error>(outer)
                },
                |_| false,
            )
            .unwrap();
            DISPATCHER.with(|dispatcher| assert!(dispatcher.state.lock().ready.is_empty()));
            assert_eq!(pool.current_thread_has_pending_tasks(), Some(true));
            assert!(
                weak.upgrade().is_none(),
                "queued tasks retained work captures"
            );
            release.send(()).unwrap();
        });
    }

    #[test]
    fn queued_dispatchers_pick_up_new_work_after_reaching_the_limit() {
        let pool = pool();
        pool.install(|| {
            let release = park_other_worker();
            for _ in 0..100 {
                try_map_until(vec![0, 1], Ok::<_, Error>, |_| false).unwrap();
            }
            DISPATCHER.with(|dispatcher| assert_eq!(dispatcher.state.lock().scheduled, 2));
            let (other, finish) = mpsc::channel();
            let finish = Mutex::new(finish);
            let result = try_map_until(
                vec![0, 1],
                move |index| {
                    if index == 0 {
                        release.send(()).unwrap();
                        finish
                            .lock()
                            .unwrap()
                            .recv_timeout(Duration::from_secs(10))
                            .expect("an existing dispatcher must pick up newly submitted work");
                    } else {
                        other.send(()).unwrap();
                    }
                    Ok::<_, Error>(index)
                },
                |_| false,
            )
            .unwrap();
            assert_eq!(result, vec![0, 1]);
        });
    }

    #[test]
    fn speculative_error_cannot_override_earlier_solution() {
        let (failed, wait) = mpsc::channel();
        let wait = Mutex::new(wait);
        let result = pool().install(|| {
            try_map_until(
                (0..2).collect(),
                move |i| {
                    if i == 1 {
                        failed.send(()).unwrap();
                        Err(Error::Failed)
                    } else {
                        wait.lock()
                            .unwrap()
                            .recv_timeout(Duration::from_secs(10))
                            .unwrap();
                        cancellation::check()?;
                        Ok(i)
                    }
                },
                |_| true,
            )
        });
        assert_eq!(result, Ok(vec![0]));
    }

    #[test]
    fn available_worker_starts_a_third_item_and_earlier_failure_cancels_it() {
        let (started, third) = mpsc::channel();
        let third = Mutex::new(third);
        let result = pool().install(|| {
            try_map_until_with_helpers(
                vec![0, 1, 2],
                || Some(Helper::Own(())),
                move |lease, i| match i {
                    0 => {
                        assert!(lease.is_none(), "the primary owns the first item");
                        third
                            .lock()
                            .unwrap()
                            .recv_timeout(Duration::from_secs(5))
                            .unwrap();
                        Err(Error::Failed)
                    }
                    1 => Ok(i),
                    _ => wait_for_cancellation(&started),
                },
                |_| false,
            )
        });
        assert_eq!(result, Err(Error::Failed));
    }

    #[test]
    fn ordered_helpers_stop_starting_when_all_required_items_are_claimed() {
        for stop_at_first in [false, true] {
            let (started, wait) = mpsc::channel();
            let wait = Mutex::new(wait);
            let result = pool().install(|| {
                try_map_until_with_helpers(
                    vec![0, 1],
                    move || {
                        let _ = wait_for_cancellation(&started);
                        None::<Helper<()>>
                    },
                    move |_, i| {
                        if i == 0 {
                            wait.lock()
                                .unwrap()
                                .recv_timeout(Duration::from_secs(5))
                                .unwrap();
                        }
                        cancellation::check()?;
                        Ok::<_, Error>(i)
                    },
                    move |_| stop_at_first,
                )
            });
            assert_eq!(
                result.unwrap(),
                if stop_at_first { vec![0] } else { vec![0, 1] }
            );
        }
    }

    #[test]
    fn ordered_terminal_result_cancels_blocked_suffix() {
        for fail in [false, true] {
            let (started, wait) = mpsc::channel();
            let wait = Mutex::new(wait);
            let result = pool().install(|| {
                try_map_until(
                    (0..2).collect(),
                    move |i| {
                        if i == 1 {
                            wait_for_cancellation(&started)
                        } else {
                            wait.lock()
                                .unwrap()
                                .recv_timeout(Duration::from_secs(10))
                                .unwrap();
                            if fail {
                                Err(Error::Failed)
                            } else {
                                Ok(0)
                            }
                        }
                    },
                    |_| true,
                )
            });
            assert_eq!(
                result,
                if fail {
                    Err(Error::Failed)
                } else {
                    Ok(vec![0])
                }
            );
        }
    }

    #[test]
    fn ordered_work_preserves_all_required_results_and_errors() {
        pool().install(|| {
            assert_eq!(
                try_map_until((0..8).collect(), Ok::<_, Error>, |_| false),
                Ok((0..8).collect())
            );
            assert_eq!(
                try_map_until((0..0).collect(), Ok::<_, Error>, |_| false),
                Ok(vec![])
            );
            assert_eq!(
                try_map_until(
                    (0..2).collect(),
                    |i| {
                        if i == 0 {
                            Err(Error::Failed)
                        } else {
                            Ok(i)
                        }
                    },
                    |_| true
                ),
                Err(Error::Failed)
            );
        });
    }

    #[test]
    fn nested_terminal_result_is_not_trapped_behind_speculative_work() {
        fn tree(path: usize, depth: usize, seed: usize) -> Result<bool, Cancelled> {
            if depth == 0 {
                // The sequential first leaf always succeeds. Later leaves
                // may block forever unless an earlier prefix cancels them.
                if path != 16 && (path * 371 + seed * 17) % 5 < 2 {
                    while cancellation::check().is_ok() {
                        std::thread::sleep(Duration::from_millis(1));
                    }
                    cancellation::check()?;
                }
                std::thread::sleep(Duration::from_micros(
                    ((path * 97 + seed * 71) % 10 * 100) as u64,
                ));
                return Ok(true);
            }
            let prefix = try_map_until(
                (0..2).collect(),
                move |side| tree(path * 2 + side, depth - 1, seed),
                |solved| *solved,
            )?;
            assert_eq!(prefix, vec![true]);
            Ok(true)
        }

        let parent = CancellationToken::default();
        let token = parent.clone();
        let (done, wait) = mpsc::channel();
        let worker = std::thread::spawn(move || {
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(3)
                .build()
                .unwrap();
            let result = pool.install(|| {
                let _guard = CancellationGuard::new(Some(token));
                for seed in 0..64 {
                    tree(1, 4, seed)?;
                    // Exercise an ordered search nested inside a fail-fast batch.
                    try_map((0..2).collect(), move |_| tree(1, 4, seed))?;
                }
                Ok::<_, Cancelled>(())
            });
            assert!(pool
                .broadcast(|_| CURRENT_GROUP.with(|group| group.borrow().is_none()))
                .into_iter()
                .all(|v| v));
            done.send(result).unwrap();
        });
        let result = wait.recv_timeout(Duration::from_secs(10));
        // Rescue a regression before failing so the test never leaves hung
        // Rayon workers or poisons subsequent tests.
        parent.cancel();
        worker.join().unwrap();
        assert_eq!(result, Ok(Ok(())));
    }

    #[test]
    fn request_cancel_reaches_running_nested_checkpoints_without_callbacks() {
        let parent = CancellationToken::default();
        let token = parent.clone();
        let (started, wait) = mpsc::channel();
        let worker = std::thread::spawn(move || {
            pool().install(|| {
                let _guard = CancellationGuard::new(Some(token));
                try_map((0..1).collect(), move |_| {
                    let started = started.clone();
                    try_map_until(
                        (0..1).collect(),
                        move |_| -> Result<usize, Error> {
                            started.send(()).unwrap();
                            let deadline = std::time::Instant::now() + Duration::from_secs(10);
                            loop {
                                cancellation::check().map_err(Error::from)?;
                                assert!(
                                    std::time::Instant::now() < deadline,
                                    "parent request was not observed"
                                );
                                std::thread::yield_now();
                            }
                        },
                        |_| false,
                    )
                })
            })
        });
        wait.recv_timeout(Duration::from_secs(10)).unwrap();
        parent.request_cancel();
        assert_eq!(worker.join().unwrap(), Err(Error::Cancelled));
    }

    #[test]
    fn panic_cancels_blocked_siblings_before_the_map_joins_them() {
        let pool = pool();
        // Both work closures and the ordered helper's stop predicate must
        // cancel blocked siblings before the map waits for them to finish.
        for mode in 0..3 {
            let (started, wait) = mpsc::channel();
            let wait = Mutex::new(wait);
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                pool.install(|| {
                    let work = move |i| {
                        if i == 0 {
                            wait_for_cancellation(&started)
                        } else {
                            wait.lock()
                                .unwrap()
                                .recv_timeout(Duration::from_secs(10))
                                .unwrap();
                            if mode < 2 {
                                panic!("task panicked");
                            }
                            Ok(i)
                        }
                    };
                    if mode == 0 {
                        try_map(vec![0, 1], work)
                    } else {
                        try_map_until(vec![0, 1], work, |_| panic!("stop predicate panicked"))
                    }
                })
            }));
            let panic = result.unwrap_err();
            assert_eq!(
                panic.downcast_ref::<&str>(),
                Some(&if mode < 2 {
                    "task panicked"
                } else {
                    "stop predicate panicked"
                })
            );
            assert!(pool
                .broadcast(|_| cancellation::current().is_none())
                .into_iter()
                .all(|v| v));
        }
    }
}
