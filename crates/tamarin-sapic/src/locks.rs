// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of `Sapic.Locks` (`lib/sapic/src/Sapic/Locks.hs`) — the lock-annotation
//! pass.
//!
//! `annotateLocks` (Locks.hs) assigns each `lock` a fresh lock variable
//! (`freshLVar "lock" LSortMsg`, minted from a SINGLE fast fresh counter that
//! starts after reserved source/equation variables named `lock`) and, via
//! `annotateEachClosestUnlock` (Locks.hs), matches that lock variable onto
//! each closest enclosing-scope `unlock` (and `insert`/`lookup`) that shares the
//! lock's term.
//!
//! The pass runs LAST in the annotation pipeline (sapic/src/Sapic.hs), after
//! `propagateNames` / `annotateSecretChannels` / `annotatePureStates`.
//!
//! NOTE on the fresh counter: HS `annotateLocks` runs in the *Fast* `FreshT`
//! monad, where `freshIdent _name = freshIdents 1` ignores the name and
//! returns the global counter. Without reserved lock variables the first
//! lock gets index 0, the second index 1, etc. This counter is
//! independent of the per-name `renameUnique` counter.

use tamarin_utils::fresh::{FastFreshState, MonadFresh};

use tamarin_term::lterm::{LSort, LVar};
use tamarin_theory::sapic::{
    process_contains, PlainProcess, Process, ProcessCombinator, SapicAction, SapicTerm,
};

use crate::annotation::{to_annotated, AnnotatedProcess, ProcessAnnotation};
use crate::exceptions::{process_not_wellformed, WfError, WfLockTag};

type AnnotatedProc = AnnotatedProcess<LVar>;

/// `annotateEachClosestUnlock t v p` (Locks.hs): annotate the closest
/// occurrence of `unlock` (and `insert t _` / `lookup t _`) that has term `t`
/// with the variable `v`.  Errors (HS `LocalException`) on `Rep`/`Parallel`
/// below the lock.
///
/// Annotates `p` in place: on an error the caller reports `p`, which it
/// renders without annotations, so a partial annotation does not show.
fn annotate_each_closest_unlock(
    t: &SapicTerm,
    v: &LVar,
    p: &mut AnnotatedProc,
) -> Result<(), WfLockTag> {
    let ann_unlock = |a: &mut ProcessAnnotation<LVar>| {
        *a = std::mem::take(a).append(ProcessAnnotation::with_unlock(*v));
    };
    match p {
        // ProcessNull a' -> return $ ProcessNull a'
        Process::Null(_) => Ok(()),
        Process::Action(ac, a, body) => match ac {
            // (Unlock t') | t == t' -> annUnlock here, STOP (closest match).
            //              | otherwise -> recurse into body.
            SapicAction::Unlock(t_prime) if t == t_prime => {
                ann_unlock(a);
                Ok(())
            }
            // (Insert t1 t2) | t1 == t -> annUnlock here AND recurse into body.
            //  (otherwise falls through to the generic action case below.)
            SapicAction::Insert(t1, _t2) if t1 == t => {
                annotate_each_closest_unlock(t, v, body)?;
                ann_unlock(a);
                Ok(())
            }
            // (Rep) -> Left WFRep
            SapicAction::Rep => Err(WfLockTag::Rep),
            // generic action: recurse into body.
            _ => annotate_each_closest_unlock(t, v, body),
        },
        // (ProcessComb Parallel _ _ _) -> Left WFPar
        Process::Comb(ProcessCombinator::Parallel, _, _, _) => Err(WfLockTag::Par),
        Process::Comb(c, a, pl, pr) => {
            annotate_each_closest_unlock(t, v, pl)?;
            annotate_each_closest_unlock(t, v, pr)?;
            // (Lookup st vt) | st == t -> annUnlock here AND recurse into
            // BOTH children; a generic combinator only recurses.
            if matches!(c, ProcessCombinator::Lookup(st, _) if st == t) {
                ann_unlock(a);
            }
            Ok(())
        }
    }
}

/// `annotateLocks'` (Locks.hs). Keep the offending body for translation
/// diagnostics. The pre-typing check reports just the lock error.
fn annotate_locks_go<'a>(
    fresh: &mut FastFreshState,
    p: &'a mut AnnotatedProc,
) -> Result<(), (WfLockTag, &'a AnnotatedProc)> {
    match p {
        Process::Null(_) => Ok(()),
        Process::Action(action, ann, body) => {
            if let SapicAction::Lock(t) = action {
                let v = LVar::new("lock", LSort::Msg, fresh.fresh_ident(""));
                if let Err(tag) = annotate_each_closest_unlock(t, &v, body) {
                    return Err((tag, body));
                }
                *ann = std::mem::take(ann).append(ProcessAnnotation::with_lock(v));
            }
            annotate_locks_go(fresh, body)
        }
        Process::Comb(_, _, left, right) => {
            annotate_locks_go(fresh, left)?;
            annotate_locks_go(fresh, right)
        }
    }
}

/// `checkLocks` checks the parsed keys before typing can change them.
pub(crate) fn check_locks(p: &PlainProcess) -> Option<WfError> {
    if !process_contains(p, |node| {
        matches!(
            node,
            Process::Action(SapicAction::Lock(_) | SapicAction::Unlock(_), _, _)
        )
    }) {
        return None;
    }
    let mut annotated = to_annotated(p);
    if let Err((tag, _)) = annotate_locks_go(&mut FastFreshState::nothing_used(), &mut annotated) {
        return Some(WfError::Lock(tag));
    }
    process_contains(&annotated, |node| {
        matches!(node, Process::Action(SapicAction::Unlock(_), ann, _) if ann.unlock.is_none())
    }).then_some(WfError::UnmatchedUnlock)
}

/// `annotateLocks` reserves the lock variables used by the translation.
pub(crate) fn annotate_locks(mut p: AnnotatedProc) -> Result<AnnotatedProc, String> {
    let reserved: Vec<_> = crate::annotation::translation_vars(&p)
        .into_iter()
        .filter(|v| v.name == "lock")
        .collect();
    let mut fresh = tamarin_term::lterm::avoid(&reserved);
    annotate_locks_go(&mut fresh, &mut p)
        .map_err(|(tag, body)| process_not_wellformed(&WfError::Lock(tag), body))?;
    Ok(p)
}
