//! Which component produced each algebra answer of a session.
//!
//! The tallies by [`Origin`] measure how much of the answers of the backend
//! handle ([`crate::maude_proc::MaudeHandle`]) rest on a whole-command
//! theorem. Classification is conservative: an answer assembled in Rust from
//! several checked kernels counts as native Rust, not as proved.
//!
//! They count only the questions that reach the handle. The constraint
//! solver settles many algebra questions itself, in trusted Rust, on every
//! backend, before or instead of asking the handle (README, "What is
//! trusted"). [`SolverAnswer`] counts those, so that a report of the
//! handle's origins is read beside what never reached it.

use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Command {
    Unify,
    Match,
    Reduce,
    Variants,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    /// One Lean export whose theorem covers the whole command without an
    /// unchecked premise about the theory. The export either computed the
    /// answer or accepted the answer of an unverified solver as a certificate
    /// for the whole command.
    Proved,
    /// One Lean export whose theorem assumes the rule table is convergent
    /// with the finite variant property, on a table the certifier did not
    /// accept. Maude makes the same assumption.
    Assumed,
    /// Proved-only answers that no single theorem covers: Rust that combines
    /// several checked kernels (the tuple unpacker with a total export). On
    /// native, a unification whose delayed equations a proved export (the
    /// port of Maude's unification, or the total unifier where that gave up)
    /// answered, composed in Rust with the Maude backend's free unifier.
    /// No family of variants has this origin: one that a Rust solver
    /// proposed is used only after the certificate checker accepted it.
    NativeRust,
    /// Rust that the Maude backend and native run before consulting an
    /// algebra engine: free unification, the normal-form check and
    /// syntactic shortcuts.
    SharedRust,
    Maude,
}

/// How native or proved-only obtained a family of variants.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VariantRoute {
    /// A specialised Rust solver, or the folding search on a table the
    /// certifier accepted, proposed the family and the certificate checker
    /// accepted it.
    Proposer,
    /// The bounded narrowing search of the Lean library
    /// (`tamarin_checked_variants`) proposed the family and the certificate
    /// checker accepted it.
    CheckedExport,
    /// The general export (`tamarin_general_variants`), or the folding
    /// search on the theory author's premise that the equations have the
    /// finite variant property, proposed the family and the certificate
    /// checker accepted it.
    GeneralExport,
    /// On native, the generator of Maude's listings
    /// (`tamarin_maude_variants`) proposed the family and the certificate
    /// checker accepted it.
    MaudeListing,
    /// On native and proved-only, the contract export of Maude's listings
    /// (`tamarin_theory_maude_variants`) listed the family, which is
    /// complete without a run of the certificate checker.
    ProvedMaudeListing,
}

/// An algebra question of the constraint solver's own: answered in trusted
/// Rust (on Maude and native only; proved-only answers none of them in Rust,
/// so it counts only the `*SentOn` kinds), or passed on to the backend
/// handle. The handle's own tallies count what it then answered.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolverAnswer {
    /// The equation store's free unifier solved a request alone: its most
    /// general unifier is the answer and the handle is not asked.
    UnifyFree,
    /// The equation store's free unifier found no unifier: the store is
    /// contradictory and the handle is not asked.
    UnifyContradiction,
    /// The equation store asked the handle: on Maude and native for the
    /// AC/C equations left by the free unifier, whose answer it composes with
    /// the free unifier's; on proved-only for the whole request
    /// (`MaudeHandle::certified_unify_split`).
    UnifySentOn,
    /// The normal-form check decided a term without asking the handle.
    NormalFormStructural,
    /// The normal-form check asked the handle's matcher at least once.
    NormalFormSentOn,
    /// Source refinement: the local matcher found the match, or found that
    /// there is none.
    SourceMatchLocal,
    /// Source refinement: the request needed matching modulo AC/C and went
    /// to the handle.
    SourceMatchSentOn,
    /// The guards of a formula: the local matcher (or a comparison of ground
    /// terms) decided the match.
    GuardMatchLocal,
    /// The guards of a formula: the request went to the handle.
    GuardMatchSentOn,
}

const COMMANDS: usize = 4;
const ORIGINS: usize = 5;
const ROUTES: usize = 5;
const SOLVER_ANSWERS: usize = 9;

/// Fresh answers and cache hits, by command and by the origin of the answer.
#[derive(Default)]
pub struct Provenance {
    fresh: [[AtomicU64; ORIGINS]; COMMANDS],
    cached: [[AtomicU64; ORIGINS]; COMMANDS],
    routes: [AtomicU64; ROUTES],
    solver: [SolverStripe; SOLVER_STRIPES],
}

/// The solver's tallies are bumped millions of times in a run, from every
/// worker: each thread counts in a stripe of its own cache line, and a
/// report adds the stripes up.
const SOLVER_STRIPES: usize = 16;

#[derive(Default)]
#[repr(align(128))]
struct SolverStripe([AtomicU64; SOLVER_ANSWERS]);

fn solver_stripe() -> usize {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    thread_local! {
        static STRIPE: usize = (NEXT.fetch_add(1, Ordering::Relaxed) as usize) % SOLVER_STRIPES;
    }
    STRIPE.with(|stripe| *stripe)
}

/// A copy of the tallies: `[command][origin]`, in declaration order.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ProvenanceSnapshot {
    pub fresh: [[u64; ORIGINS]; COMMANDS],
    pub cached: [[u64; ORIGINS]; COMMANDS],
}

impl ProvenanceSnapshot {
    pub fn fresh(&self, command: Command, origin: Origin) -> u64 {
        self.fresh[command as usize][origin as usize]
    }

    pub fn cached(&self, command: Command, origin: Origin) -> u64 {
        self.cached[command as usize][origin as usize]
    }

    /// Every answer of `command`, fresh or cached.
    pub fn total(&self, command: Command) -> u64 {
        let row = command as usize;
        self.fresh[row].iter().sum::<u64>() + self.cached[row].iter().sum::<u64>()
    }
}

impl Provenance {
    pub(crate) fn record(&self, command: Command, origin: Origin) {
        self.fresh[command as usize][origin as usize].fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn record_cached(&self, command: Command, origin: Origin) {
        self.cached[command as usize][origin as usize].fetch_add(1, Ordering::Relaxed);
    }

    #[cfg(feature = "lean-unification")]
    pub(crate) fn record_route(&self, route: VariantRoute) {
        self.routes[route as usize].fetch_add(1, Ordering::Relaxed);
    }

    pub(crate) fn record_solver(&self, answer: SolverAnswer) {
        self.solver[solver_stripe()].0[answer as usize].fetch_add(1, Ordering::Relaxed);
    }

    /// The questions the solver settled or passed on as `answer`.
    pub fn solver(&self, answer: SolverAnswer) -> u64 {
        self.solver
            .iter()
            .map(|stripe| stripe.0[answer as usize].load(Ordering::Relaxed))
            .sum()
    }

    /// The families of variants native or proved-only obtained by `route`.
    pub fn route(&self, route: VariantRoute) -> u64 {
        self.routes[route as usize].load(Ordering::Relaxed)
    }

    pub fn snapshot(&self) -> ProvenanceSnapshot {
        let read = |table: &[[AtomicU64; ORIGINS]; COMMANDS]| {
            let mut out = [[0; ORIGINS]; COMMANDS];
            for (row, cells) in out.iter_mut().zip(table) {
                for (cell, count) in row.iter_mut().zip(cells) {
                    *cell = count.load(Ordering::Relaxed);
                }
            }
            out
        };
        ProvenanceSnapshot {
            fresh: read(&self.fresh),
            cached: read(&self.cached),
        }
    }

    /// The solver's own answers, beside the handle's: one line, first, when
    /// it counted any. Its label says how to read it on `backend`; tests and
    /// scripts read the counts after the label's `): `.
    fn solver_report(&self, backend: crate::algebra_backend::AlgebraBackend) -> Option<String> {
        use SolverAnswer::*;
        let n = |answer| self.solver(answer);
        let all = [
            UnifyFree,
            UnifyContradiction,
            UnifySentOn,
            NormalFormStructural,
            NormalFormSentOn,
            SourceMatchLocal,
            SourceMatchSentOn,
            GuardMatchLocal,
            GuardMatchSentOn,
        ];
        if all.iter().all(|answer| n(*answer) == 0) {
            return None;
        }
        let label = if backend.may_settle_unification_in_rust() {
            "trusted Rust on maude and native, sent_on what went on to the backend"
        } else {
            "proved-only settles none in Rust, sent_on is every one; normal forms are under [NORMAL_FORMS]"
        };
        Some(format!(
            "[ALGEBRA_PROVENANCE] solver ({label}; the lines below count only what reached the backend): unify free_mgu={} contradiction={} sent_on={} | normal_form structural={} sent_on={} | source_match local={} sent_on={} | guard_match local={} sent_on={}",
            n(UnifyFree),
            n(UnifyContradiction),
            n(UnifySentOn),
            n(NormalFormStructural),
            n(NormalFormSentOn),
            n(SourceMatchLocal),
            n(SourceMatchSentOn),
            n(GuardMatchLocal),
            n(GuardMatchSentOn),
        ))
    }

    /// One line for the solver's own answers, then one line per command the
    /// handle answered anything of, for `TAM_MAUDE_CACHE_STATS` on `backend`.
    pub(crate) fn report(&self, backend: crate::algebra_backend::AlgebraBackend) -> Vec<String> {
        let snapshot = self.snapshot();
        let names = ["proved", "assumed", "native_rust", "shared_rust", "maude"];
        let row = |cells: &[u64; ORIGINS]| {
            names
                .iter()
                .zip(cells)
                .map(|(name, count)| format!("{name}={count}"))
                .collect::<Vec<_>>()
                .join(" ")
        };
        let handle = ["unify", "match", "reduce", "variants"]
            .iter()
            .enumerate()
            .filter(|(i, _)| {
                snapshot.fresh[*i]
                    .iter()
                    .chain(&snapshot.cached[*i])
                    .any(|n| *n != 0)
            })
            .map(|(i, command)| {
                format!(
                    "[ALGEBRA_PROVENANCE] {command} fresh: {} | cached: {}",
                    row(&snapshot.fresh[i]),
                    row(&snapshot.cached[i])
                )
            })
            .chain(
                self.routes
                    .iter()
                    .any(|n| n.load(Ordering::Relaxed) != 0)
                    .then(|| {
                        format!(
                            "[VARIANT_ROUTES] proposer={} checked_export={} general_export={} maude_listing={} proved_maude_listing={}",
                            self.route(VariantRoute::Proposer),
                            self.route(VariantRoute::CheckedExport),
                            self.route(VariantRoute::GeneralExport),
                            self.route(VariantRoute::MaudeListing),
                            self.route(VariantRoute::ProvedMaudeListing),
                        )
                    }),
            );
        self.solver_report(backend)
            .into_iter()
            .chain(handle)
            .collect()
    }
}
