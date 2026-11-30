// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of `Control.Monad.Fresh` and friends.
//!
//! The Haskell originals are monad transformers (`FreshT`) layered over user
//! state. Rust callers just thread a `FreshState` value (or `&mut FreshState`)
//! explicitly — no transformer stack required. We provide both the *fast*
//! flavour (single counter) and the *precise* flavour (per-name counter),
//! and the [`MonadFresh`] trait that abstracts over them.

use crate::FastMap;

// =============================================================================
// The MonadFresh class
// =============================================================================

const EXHAUSTED: &str = "variable index space exhausted";

/// Shift a variable index without reusing a name when the result cannot be
/// represented. Haskell uses unbounded integers for this arithmetic.
#[inline]
pub fn shift_index(index: u64, by: impl Into<i128>) -> u64 {
    u64::try_from(i128::from(index) + by.into()).expect(EXHAUSTED)
}

/// First index above an occupied variable.
#[inline]
pub fn after_index(index: u64) -> u64 {
    index.checked_add(1).expect(EXHAUSTED)
}

/// Supplies of fresh identifiers (`class MonadFresh`,
/// Control/Monad/Fresh/Class.hs).
///
/// `scopeFreshness` (Control/Monad/Fresh/Class.hs) is not a trait
/// method: `PreciseFreshState::scope_freshness` takes the scoped work as a
/// closure.
pub trait MonadFresh {
    /// `freshIdent name` (Control/Monad/Fresh/Class.hs): the next fresh
    /// identifier for this name.
    fn fresh_ident(&mut self, name: &str) -> u64;

    /// `freshIdents k` (Control/Monad/Fresh/Class.hs): reserve `k`
    /// identifiers across all names and return the first one.
    fn fresh_idents(&mut self, k: u64) -> u64;
}

// =============================================================================
// Fast: single global counter.
// =============================================================================

/// Single-counter fresh-name supply (`Control.Monad.Trans.FastFresh`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FastFreshState {
    next: u64,
}

impl FastFreshState {
    /// Empty supply.
    pub fn nothing_used() -> Self {
        FastFreshState { next: 0 }
    }

    /// Supply seeded so the first `fresh_ident` yields `seed` (HS
    /// `evalFresh action seed` over the `FastFresh` `FreshState = Integer`).
    /// Used by `Sapic.States.addStatesChannels`, which seeds the counter at
    /// `initStateChan` (the next free `StateChannel` index).
    pub fn seeded(seed: u64) -> Self {
        FastFreshState { next: seed }
    }

    /// Next index that will be allocated.
    pub fn next_index(&self) -> u64 {
        self.next
    }

    /// Reserve all indices below `floor`.
    pub fn advance_to(&mut self, floor: u64) {
        self.next = self.next.max(floor);
    }

    /// Allocate `k` consecutive identifiers and return the first one.
    pub fn fresh_idents(&mut self, k: u64) -> u64 {
        let i = self.next;
        self.next = i.checked_add(k).expect(EXHAUSTED);
        i
    }
}

/// `instance MonadFresh (Fast.FreshT m)`
/// (Control/Monad/Fresh/Class.hs): the name is ignored,
/// `freshIdent _name = freshIdents 1`.
impl MonadFresh for FastFreshState {
    fn fresh_ident(&mut self, _name: &str) -> u64 {
        FastFreshState::fresh_idents(self, 1)
    }

    fn fresh_idents(&mut self, k: u64) -> u64 {
        FastFreshState::fresh_idents(self, k)
    }
}

// =============================================================================
// Precise: per-name counters.
// =============================================================================

/// Per-name fresh-name supply (`Control.Monad.Trans.PreciseFresh`).
///
/// Tracks the largest occupied index for each *name hint*. The empty-string slot
/// is reserved by `fresh_idents` for storing the maximum index, mirroring the
/// Haskell implementation.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PreciseFreshState {
    map: FastMap<String, u64>,
}

impl PreciseFreshState {
    pub fn nothing_used() -> Self {
        PreciseFreshState {
            map: FastMap::default(),
        }
    }

    /// Port of HS `avoidPreciseVars` (Term/LTerm.hs):
    /// `foldl' (\m (name, idx) -> insertWith max name (idx+1) m) empty`.
    /// Seeds the per-name counters so the next `fresh_ident name` yields an
    /// index strictly greater than every avoided `(name, idx)`.  Used by
    /// `Sapic.Typing.renameUnique` to avoid colliding with the process's
    /// existing variables.
    pub fn avoid_precise<I: IntoIterator<Item = (String, u64)>>(vars: I) -> Self {
        let mut map: FastMap<String, u64> = FastMap::default();
        for (name, idx) in vars {
            map.entry(name)
                .and_modify(|cur| *cur = (*cur).max(idx))
                .or_insert(idx);
        }
        PreciseFreshState { map }
    }

    /// Get a fresh identifier for `name`. The next call with the same name
    /// yields the next sequential index.
    pub fn fresh_ident(&mut self, name: &str) -> u64 {
        // Avoid allocating a `String` key on the common cache-hit path; only
        // allocate when inserting a genuinely new name.
        if let Some(entry) = self.map.get_mut(name) {
            *entry = after_index(*entry);
            *entry
        } else {
            self.map.insert(name.to_string(), 0);
            0
        }
    }

    /// Reserve `k` identifiers across *all* names. Returns the first reserved
    /// index. After this call, every existing name's counter (and "") is set
    /// to `prev_max + k`.
    pub fn fresh_idents(&mut self, k: u64) -> u64 {
        let max = self.map.values().copied().max();
        let first = max.map_or(0, after_index);
        if let Some(last) = k.checked_sub(1).map(|n| shift_index(first, n)).or(max) {
            for v in self.map.values_mut() {
                *v = last;
            }
            self.map.insert(String::new(), last);
        }
        first
    }

    /// Run `f` and roll the state back afterwards.
    pub fn scope_freshness<R, F: FnOnce(&mut Self) -> R>(&mut self, f: F) -> R {
        let saved = self.map.clone();
        let r = f(self);
        self.map = saved;
        r
    }
}

/// `instance MonadFresh (Precise.FreshT m)`
/// (Control/Monad/Fresh/Class.hs): both methods are the per-name
/// supply's own.
impl MonadFresh for PreciseFreshState {
    fn fresh_ident(&mut self, name: &str) -> u64 {
        PreciseFreshState::fresh_ident(self, name)
    }

    fn fresh_idents(&mut self, k: u64) -> u64 {
        PreciseFreshState::fresh_idents(self, k)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fast_increments() {
        let mut s = FastFreshState::nothing_used();
        assert_eq!(s.fresh_ident(""), 0);
        assert_eq!(s.fresh_ident(""), 1);
        assert_eq!(s.fresh_idents(3), 2);
        assert_eq!(s.fresh_ident(""), 5);
    }

    #[test]
    fn fast_fresh_ident_ignores_the_name() {
        // `freshIdent _name = freshIdents 1`
        // (Control/Monad/Fresh/Class.hs): the single counter advances by
        // one whatever name is asked for, so two different names never share
        // an index.
        let mut s = FastFreshState::nothing_used();
        assert_eq!(s.fresh_ident("x"), 0);
        assert_eq!(s.fresh_ident("y"), 1);
        assert_eq!(s.fresh_ident("x"), 2);
        assert_eq!(s.fresh_ident(""), 3);
    }

    #[test]
    fn fast_seeded_starts_at_the_seed() {
        // In HS `evalFresh action seed`, the seed is the first identifier that
        // the state gives out.  It is not the identifier before that one.
        // `Sapic.States` passes the next free `StateChannel` index, and it
        // expects to get exactly that index back.
        let mut s = FastFreshState::seeded(7);
        assert_eq!(s.fresh_ident(""), 7);
        assert_eq!(s.fresh_idents(2), 8);
        assert_eq!(s.fresh_ident(""), 10);

        let mut s = FastFreshState::seeded(u64::MAX - 1);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| s.fresh_idents(2))).is_err()
        );
        assert_eq!(s.fresh_ident(""), u64::MAX - 1);
    }

    #[test]
    fn precise_per_name_counters() {
        let mut s = PreciseFreshState::nothing_used();
        assert_eq!(s.fresh_ident("x"), 0);
        assert_eq!(s.fresh_ident("y"), 0);
        assert_eq!(s.fresh_ident("x"), 1);
        assert_eq!(s.fresh_ident("y"), 1);
    }

    #[test]
    fn avoid_precise_seeds_past_every_avoided_index() {
        // HS `avoidPreciseVars` does `insertWith max name (idx+1)`.  The seed
        // is the largest avoided index plus one.  The combine function is
        // `max`, so a later entry does not simply win.  A smaller index that
        // arrives later must not lower the counter.  If it did, then
        // `Sapic.Typing.renameUnique` could issue a name that already exists.
        let mut s = PreciseFreshState::avoid_precise([
            ("x".to_string(), 3),
            ("x".to_string(), 1),
            ("y".to_string(), 0),
            ("full".to_string(), u64::MAX),
        ]);
        assert_eq!(s.fresh_ident("x"), 4);
        assert_eq!(s.fresh_ident("x"), 5);
        assert_eq!(s.fresh_ident("y"), 1);
        // A name that nobody avoids still starts at 0.
        assert_eq!(s.fresh_ident("z"), 0);
        assert!(std::panic::catch_unwind(move || s.fresh_ident("full")).is_err());
    }

    #[test]
    fn precise_fresh_idents_advances_all() {
        let mut s = PreciseFreshState::nothing_used();
        s.fresh_ident("x");
        s.fresh_ident("x"); // x counter = 2
        assert_eq!(s.fresh_idents(5), 2);
        // After fresh_idents, every counter is at 2 + 5 = 7.
        assert_eq!(s.fresh_ident("x"), 7);
        assert_eq!(s.fresh_ident(""), 7);
    }

    #[test]
    fn precise_scope_rolls_back() {
        let mut s = PreciseFreshState::nothing_used();
        s.fresh_ident("x");
        s.scope_freshness(|s| {
            s.fresh_ident("x");
            s.fresh_ident("y");
        });
        // Outside the scope only the "x" allocation remains.
        assert_eq!(s.fresh_ident("x"), 1);
        assert_eq!(s.fresh_ident("y"), 0);
    }
}
