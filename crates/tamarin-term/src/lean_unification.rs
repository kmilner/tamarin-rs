//! In-process interface to the verified Lean algebra library, for the native
//! and proved-only backends.
//!
//! `whole` holds the requests to and replies from the whole-command exports:
//! the total unifier for mixed free/C/AC conjunctions and its existence
//! decision, the total scoped matcher, the checked reducers and the
//! certifier of a rewrite table, the variant certificate checker, the check
//! of a proposed family of unifiers, the port of Maude's unification
//! algorithm and the contract export of Maude's variant listings. No Rust
//! code here lists a family of variants. Protocol sessions fall back to the full table under Tamarin's
//! canonical, finite-variant presentation assumptions for reduction and
//! variants. The Rust encoding and C/Lean runtime boundary remain trusted
//! code.

mod theory;
pub(crate) use theory::Theory;
mod whole;
pub(crate) use whole::{
    factored_unify, maude_unify, module_equations, propose_unifiers, proved_maude_variants,
    total_unify, total_unify_exists, unpack_conjunction, Conjunction, FactoredReply, FamilyCheck,
    GaveUp, Normality, PortReply, Proposal, Reduced, ReductionTable, Unifiers, UnifyCheck,
    UnifyReplies, VariantsReply, UNIFY_CHECK_ROWS,
};

use std::fmt;
use std::sync::{Arc, OnceLock};
use tamarin_algebra_sys::{
    tamarin_lean_initialize, tamarin_lean_thread_finalize, tamarin_lean_thread_initialize,
    InterruptWatch,
};
use tamarin_utils::cancellation::{self, CancellationToken};

use crate::lterm::{sort_compare, LNTerm, LSort, LVar};
use crate::rewriting::Equal;
use crate::term::Term;

/// Entry points that only tests call: the unifier, the matcher and the
/// reducer without a session. They are not a supported API; a session
/// answers through `AlgebraSession`.
#[doc(hidden)]
pub mod test_support {
    use std::sync::Arc;

    use super::{match_in, unpack_conjunction, whole, Error, Outcome, Theory};
    use crate::lterm::{LNTerm, LVar};
    use crate::rewriting::Equal;

    pub use super::whole::reduction_for_convergent_theory;

    /// Run ordinary order-sorted unification modulo declared commutative and AC
    /// attributes on the original conjunction. Rewrite equations are ignored.
    /// All returned bindings in one arm share its fresh-variable scope.
    pub fn unify_modulo_attributes(
        sig: &crate::maude_sig::MaudeSig,
        equations: &[Equal<LNTerm>],
    ) -> Result<Outcome, Error> {
        let Some(theory) = Theory::new(sig) else {
            return Ok(Outcome::Unsupported);
        };
        let theory = Arc::new(theory);
        unpack_conjunction(&theory, equations)?.solve(|rows| {
            match whole::total_unify(&theory, rows, None, 0)?.0 {
                Some(family) => family.named(None, None).map(Outcome::Complete),
                None => Ok(Outcome::Unsupported),
            }
        })
    }

    /// Match all patterns modulo the signature's declared commutative and AC attributes.
    /// Each row has its pattern on the left and its subject on the right. Only pattern
    /// variables selected by `bindable` may be assigned. Subject variables keep their
    /// original identities, including when they also occur in the pattern.
    ///
    /// An answer contains a binding for every selected pattern variable, including
    /// identity bindings. The family can contain duplicates and its order is unspecified.
    pub fn match_modulo_attributes(
        sig: &crate::maude_sig::MaudeSig,
        patterns_and_subjects: &[Equal<LNTerm>],
        bindable: impl Fn(&LVar) -> bool,
    ) -> Result<Outcome, Error> {
        match Theory::new(sig) {
            Some(theory) => match_in(&Arc::new(theory), patterns_and_subjects, bindable, None),
            None => Ok(Outcome::Unsupported),
        }
    }
}

/// [`test_support::match_modulo_attributes`] over the description of the signature, with
/// the replies of the export kept in `replies` where given.
pub(crate) fn match_in(
    theory: &Arc<Theory>,
    patterns_and_subjects: &[Equal<LNTerm>],
    bindable: impl Fn(&LVar) -> bool,
    replies: Option<&UnifyReplies>,
) -> Result<Outcome, Error> {
    unpack_conjunction(theory, patterns_and_subjects)?
        .solve(|rows| whole::total_match(theory, rows, bindable, replies))
}

/// Decide whether [`match_in`] would return an answer, without listing the
/// answers. `None` when the request is outside the module.
pub(crate) fn has_match_in(
    theory: &Arc<Theory>,
    patterns_and_subjects: &[Equal<LNTerm>],
    bindable: impl Fn(&LVar) -> bool,
    replies: Option<&UnifyReplies>,
) -> Result<Option<bool>, Error> {
    match unpack_conjunction(theory, patterns_and_subjects)? {
        Conjunction::Rows(rows) => whole::total_has_match(theory, &rows, bindable, replies),
        Conjunction::Clash => Ok(Some(false)),
        Conjunction::Unsupported => Ok(None),
    }
}

/// A request without tuple wrappers reaches its whole-command export directly.
/// Otherwise Rust first unpacks the tuples through a separate checked kernel.
pub(crate) fn is_single_export(equations: &[Equal<LNTerm>]) -> bool {
    !equations.iter().any(|e| {
        [&e.lhs, &e.rhs]
            .into_iter()
            .any(|t| matches!(t, Term::App(crate::function_symbols::FunSym::List, _)))
    })
}

/// Ordinary substitutions, before the caller converts them to `SubstVFresh`.
pub type Substitutions = Vec<Vec<(LVar, LNTerm)>>;

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Unsupported,
    Complete(Substitutions),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Cancelled,
    Initialization,
    InvalidStatus(u8),
    InvalidAtom(u64),
    InvalidVariable(u64),
    InvalidSubject(u64),
    FreshVariableOverflow,
    /// The certificate checker refused a proposed family of variants:
    /// `reason` is 1 when member `member` is not normal, 2 when no member
    /// subsumes the query, and 3 when a narrowing successor of member
    /// `member` is not covered.
    RejectedVariants {
        reason: u8,
        member: u64,
    },
    /// The certificate checker could not decode a proposed family of
    /// variants, for instance because an image lacks the sort of its variable.
    MalformedVariants,
    /// The certificate checker did not decide a proposed family of variants:
    /// the request is outside its domain.
    UncertifiedVariants,
    /// The certificate checker ran out of budget on a proposed family of
    /// variants: a rewrite path longer than `depth`, or more positions to
    /// narrow than `work` (zero for no bound).
    VariantCheckBudget {
        depth: u64,
        work: u64,
    },
    /// One call of an interruptible export asked more questions than its
    /// work bound allows and was stopped. Nothing was decided.
    SearchBudget {
        operation: &'static str,
        work: u64,
    },
}

/// One interruptible call of a Lean export.
///
/// The unifier, its existence decision, the single-path reducers and the
/// variant certificate checker ask
/// their caller before every step of a search whether to go on (Lean's
/// `TamarinAlgebra.Interrupt`). The bridge answers from this record: stop once the
/// current request is cancelled, or once the call has asked more than `work`
/// questions (zero for no bound). A stopped call returns no reply at all, so
/// [`Self::finish`] is the only way to learn its outcome, and a reply that is
/// read was computed without interruption. The number of questions a call
/// asks is a function of its request, so the bound is deterministic.
pub(crate) struct Watch {
    raw: InterruptWatch,
    operation: &'static str,
    /// Keeps the flag behind `raw.cancel` alive.
    _token: Option<CancellationToken>,
}

/// `TAM_RS_ALGEBRA_SEARCH_REPORT=<n>` prints to stderr every interruptible
/// call that asked at least `n` questions, to choose a work bound.
fn report_threshold() -> u64 {
    static THRESHOLD: OnceLock<u64> = OnceLock::new();
    *THRESHOLD.get_or_init(|| {
        std::env::var("TAM_RS_ALGEBRA_SEARCH_REPORT")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(u64::MAX)
    })
}

impl Watch {
    pub(crate) fn new(operation: &'static str, work: u64) -> Self {
        let token = cancellation::current();
        let cancel = token
            .as_ref()
            .map_or(std::ptr::null(), CancellationToken::flag_ptr);
        Self {
            raw: InterruptWatch {
                cancel,
                budget: work,
                asked: 0,
                stopped: 0,
            },
            operation,
            _token: token,
        }
    }

    /// The record the bridge reads and writes during the call.
    pub(crate) fn raw(&mut self) -> *mut InterruptWatch {
        &mut self.raw
    }

    /// The outcome of the call that just returned. On an error the call
    /// produced no reply.
    pub(crate) fn finish(&self) -> Result<(), Error> {
        if self.raw.asked >= report_threshold() {
            eprintln!(
                "algebra search: {} asked {} questions (stopped: {})",
                self.operation, self.raw.asked, self.raw.stopped
            );
        }
        match self.raw.stopped {
            0 => Ok(()),
            1 => Err(Error::Cancelled),
            _ => Err(Error::SearchBudget {
                operation: self.operation,
                work: self.raw.budget,
            }),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled => f.write_str("request cancelled"),
            Self::FreshVariableOverflow => f.write_str("Lean fresh variable index overflow"),
            Self::Initialization => f.write_str("Lean unification runtime initialization failed"),
            Self::InvalidStatus(status) => {
                write!(f, "Lean unification returned invalid status {status}")
            }
            Self::InvalidVariable(id) => {
                write!(f, "Lean returned an unknown variable ID {id}")
            }
            Self::InvalidSubject(id) => write!(f, "Lean returned an unknown subject ID {id}"),
            Self::InvalidAtom(atom) => write!(f, "Lean unification returned unknown atom {atom}"),
            Self::RejectedVariants { reason, member } => {
                f.write_str("the Lean variant checker rejected the proposed family of variants: ")?;
                match reason {
                    1 => write!(f, "member {member} is not normal (reason 1)"),
                    2 => write!(f, "no member subsumes the query (reason 2, index {member})"),
                    3 => write!(
                        f,
                        "a narrowing successor of member {member} is not covered (reason 3)"
                    ),
                    _ => write!(f, "reason {reason}, index {member}"),
                }
            }
            Self::MalformedVariants => f.write_str(
                "the Lean variant checker could not decode the proposed family of variants",
            ),
            Self::UncertifiedVariants => f.write_str(
                "variants not certified: the Lean variant checker did not decide the proposed \
                 family (outside its domain)",
            ),
            Self::VariantCheckBudget { depth, work } => {
                write!(
                    f,
                    "variants not certified: out of budget, the Lean variant checker did not \
                     decide the proposed family within rewrite depth {depth} and "
                )?;
                match work {
                    0 => f.write_str("without a work bound"),
                    _ => write!(
                        f,
                        "work bound {work} (TAM_RS_VARIANT_CHECK_WORK sets the bound, 0 removes it)"
                    ),
                }
            }
            Self::SearchBudget { operation, work } => {
                let variable = if matches!(*operation, "variant check" | "variant search") {
                    "TAM_RS_VARIANT_CHECK_SEARCH"
                } else {
                    "TAM_RS_ALGEBRA_SEARCH_WORK"
                };
                write!(
                    f,
                    "out of budget: one Lean {operation} was stopped after {work} search steps \
                     and decided nothing ({variable} sets the bound, 0 removes it)"
                )
            }
        }
    }
}

impl std::error::Error for Error {}

// Every declaration of the C bridge is generated from its definition by the
// build of `tamarin-algebra-sys`. None is written by hand in this crate (the
// test `bridge_declarations_are_generated` checks that), so a call that
// disagrees with the bridge does not compile.
use tamarin_algebra_sys::WholeWordSlice as WordSlice;

use tamarin_algebra_sys::{
    tamarin_lean_match_count, tamarin_lean_match_release, tamarin_lean_match_row,
    tamarin_lean_match_row_size, tamarin_lean_match_rows,
};

struct LeanThread;

impl LeanThread {
    fn initialize() -> Self {
        // SAFETY: runtime/module initialization completed under INIT first.
        // This TLS initializer runs once on each thread entering the backend.
        unsafe { tamarin_lean_thread_initialize() };
        Self
    }
}

impl Drop for LeanThread {
    fn drop(&mut self) {
        // SAFETY: all call-local Lean objects were consumed before returning;
        // this TLS destructor only releases resources belonging to its thread.
        unsafe { tamarin_lean_thread_finalize() };
    }
}

thread_local! {
    static LEAN_THREAD: LeanThread = LeanThread::initialize();
}

static INIT: OnceLock<Result<(), Error>> = OnceLock::new();

fn initialize() -> Result<(), Error> {
    *INIT.get_or_init(|| {
        // SAFETY: OnceLock serializes the module initializer. No Lean calls
        // occur on worker threads until initialization succeeds.
        match unsafe { tamarin_lean_initialize() } {
            0 => Ok(()),
            _ => Err(Error::Initialization),
        }
    })
}

fn sort_word(s: LSort) -> u64 {
    match s {
        LSort::Pub => 0,
        LSort::Fresh => 1,
        LSort::Msg => 2,
        LSort::Node => 3,
        LSort::Nat => 4,
    }
}

fn subsort(actual: LSort, expected: LSort) -> bool {
    matches!(
        sort_compare(actual, expected),
        Some(std::cmp::Ordering::Less | std::cmp::Ordering::Equal)
    )
}

struct MatchRows(*mut std::ffi::c_void);
impl MatchRows {
    fn new(raw: *mut std::ffi::c_void) -> Result<Self, Error> {
        if raw.is_null() {
            Err(Error::InvalidStatus(255))
        } else {
            Ok(Self(raw))
        }
    }

    fn count(&self) -> usize {
        // SAFETY: the owned array stays live until Drop.
        unsafe { tamarin_lean_match_count(self.0) }
    }

    fn rows(&self, arm: usize) -> usize {
        // SAFETY: C checks the index before accessing the live array.
        unsafe { tamarin_lean_match_rows(self.0, arm) }
    }

    fn row_size(&self, arm: usize, index: usize) -> Result<usize, Error> {
        match self.raw_row_size(arm, index) {
            0 | usize::MAX => Err(Error::InvalidStatus(255)),
            len => Ok(len),
        }
    }

    fn raw_row_size(&self, arm: usize, index: usize) -> usize {
        // SAFETY: C checks both indices and this guard owns the packet.
        unsafe { tamarin_lean_match_row_size(self.0, arm, index) }
    }

    fn copy_row(&self, arm: usize, var: usize, buf: &mut [u64]) -> Result<usize, Error> {
        let mut len = 0;
        // SAFETY: C checks both indices and capacity before copying to buf.
        let code = unsafe {
            tamarin_lean_match_row(self.0, arm, var, buf.as_mut_ptr(), buf.len(), &mut len)
        };
        if code != 0 || len == 0 || len > buf.len() {
            return Err(Error::InvalidStatus(255));
        }
        Ok(len)
    }
}
impl Drop for MatchRows {
    fn drop(&mut self) {
        // SAFETY: this owns the one result reference returned by the C shim.
        unsafe { tamarin_lean_match_release(self.0) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The declarations of the C bridge come from `tamarin-algebra-sys`,
    /// whose build generates them from the C definitions. One written in
    /// this crate would be compared with nothing.
    #[test]
    fn bridge_declarations_are_generated() {
        fn scan(dir: &std::path::Path, found: &mut Vec<String>) {
            // A block of declarations, not the type of a function pointer.
            let marker = concat!("extern ", "\"C\" {");
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    scan(&path, found);
                } else if path.extension().is_some_and(|e| e == "rs") {
                    let text = std::fs::read_to_string(&path).unwrap();
                    for (number, line) in text.lines().enumerate() {
                        if line.contains(marker) {
                            found.push(format!("{}:{}", path.display(), number + 1));
                        }
                    }
                }
            }
        }
        let mut found = Vec::new();
        scan(
            &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src"),
            &mut found,
        );
        assert!(
            found.is_empty(),
            "foreign declarations written by hand, import them from tamarin_algebra_sys: {found:?}"
        );
    }

    #[test]
    fn foreign_threads_can_enter_and_leave_runtime() {
        let sig = crate::maude_sig::pair_maude_sig();
        let x = Term::Lit(crate::vterm::Lit::Var(LVar::new("x", LSort::Msg, 0)));
        let a = crate::lterm::pub_term("a");
        let eqs = [Equal::new(x.clone(), a.clone())];
        let threads: Vec<_> = (0..8)
            .map(|_| {
                let (sig, eqs) = (sig.clone(), eqs.clone());
                std::thread::spawn(move || {
                    for _ in 0..100 {
                        let Ok(Outcome::Complete(family)) =
                            test_support::unify_modulo_attributes(&sig, &eqs)
                        else {
                            panic!("no family");
                        };
                        assert_eq!(family.len(), 1);
                    }
                })
            })
            .collect();
        for thread in threads {
            thread.join().unwrap();
        }
    }
}
