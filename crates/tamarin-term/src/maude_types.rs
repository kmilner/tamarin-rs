// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of `Term.Maude.Types`.
//!
//! Converts between our `LNTerm` (logical-named term over `LVar`/`Name`)
//! and an `MTerm` (term over `MaudeLit`) used as the wire format with the
//! Maude subprocess.

use std::collections::BTreeMap;

use crate::lterm::{LNTerm, LSort, LVar, Name};
use crate::term::Term;
use crate::vterm::Lit;

/// One literal in a Maude term — either an interned variable, a fresh
/// variable produced by Maude in a substitution, or an interned constant.
///
/// HS `data MaudeLit = MaudeVar Integer LSort | FreshVar Integer LSort |
/// MaudeConst Integer LSort` derives `Ord` in that variant and field order
/// (Term/Maude/Types.hs); it orders the `ConvCtx` maps and the AC
/// arguments of the terms sent over the Maude wire.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MaudeLit {
    MaudeVar(u64, LSort),
    FreshVar(u64, LSort),
    MaudeConst(u64, LSort),
}

/// An "MTerm" — a `Term` over `MaudeLit`.
pub type MTerm = Term<MaudeLit>;

/// A Maude substitution — list of `((sort, idx), term)` pairs.
pub type MSubst = Vec<((LSort, u64), MTerm)>;

// =============================================================================
// Conversion context
// =============================================================================

/// Two-way binding map between our `LNTerm` literals and `MaudeLit`s. We
/// generate fresh integer ids the first time we see a literal, and remember
/// the assignment so subsequent uses of the same literal share an id (so
/// Maude can recognise variable equality).
#[derive(Debug, Default, Clone)]
pub struct ConvCtx {
    /// Forward: `Lit<Name, LVar> -> MaudeLit`.
    forward: BTreeMap<Lit<Name, LVar>, MaudeLit>,
    /// Inverse map (built when we want to translate back).
    inverse: BTreeMap<MaudeLit, Lit<Name, LVar>>,
    /// Single shared fresh-id counter for ALL variables and constants,
    /// allocated in first-encounter (term-walk) order.
    ///
    /// HS-faithful: HS's `runConversion` (Term/Maude/Types.hs) runs the
    /// `lTermToMTerm` BindT computation under the *global* `FastFresh`
    /// monad (`type FreshState = Integer`), so `freshIdent "x"` (vars) and
    /// `freshIdent "a"` (constants) BOTH draw from ONE Integer counter that
    /// ignores the name hint.  Variables and constants therefore share a
    /// single 0,1,2,… encounter-order numbering (`x2:Fresh`, `p(3)`, `x4:Msg`,
    /// …).  Do NOT split into per-sort counters: Maude's AC-unifier
    /// enumeration is sensitive to variable names, so per-sort numbering
    /// flips the order of the 2 symmetric unifiers on AC-symmetric problems
    /// (e.g. the UM_three_pass `CK_secure_UM3` `R_Complete_case_1↔case_2`
    /// arm swap).
    counter: u64,
    /// Exclusive upper bound on exported variable ids (constants share the
    /// counter, but do not themselves require Maude variable names).
    variable_bound: u64,
}

impl ConvCtx {
    pub fn new() -> Self {
        Self::default()
    }

    /// A context in which the name constants of the equations, `names`
    /// ([`equation_names`]), are already bound: the `i`-th to
    /// `MaudeConst(i, sort)`, and the shared counter starts after them.
    ///
    /// Native and proved-only convert with it every term they hand to the
    /// contract export of Maude's variant listings together with the
    /// session's rewrite table (the query and the module's equations), so
    /// that a name is one constant in the table, the module and the query,
    /// and a name the reply mentions that only the equations have reads
    /// back as that name. The rewrite table numbers its names in the same
    /// way ([`crate::lean_unification::ReductionTable`]). Without names in
    /// the equations it is [`Self::new`], so the numbering of every other
    /// theory is HS's.
    #[cfg(feature = "lean-unification")]
    pub(crate) fn with_names(names: &[Name]) -> Self {
        let mut ctx = Self::new();
        for name in names {
            let lit = Lit::Con(*name);
            if ctx.forward.contains_key(&lit) {
                continue;
            }
            let m = MaudeLit::MaudeConst(ctx.fresh_id(), crate::lterm::sort_of_name(name));
            ctx.forward.insert(lit, m.clone());
            ctx.inverse.insert(m, lit);
        }
        ctx
    }

    /// Allocate the next id from the single shared encounter-order counter.
    /// Both variables and constants draw from this counter (sort is
    /// ignored), matching HS's global `FreshState = Integer` (see the
    /// `counter` field doc above).
    pub fn fresh_id(&mut self) -> u64 {
        let id = self.counter;
        self.counter += 1;
        id
    }

    pub fn bindings(&self) -> &BTreeMap<MaudeLit, Lit<Name, LVar>> {
        &self.inverse
    }

    /// The Maude literal a literal was converted to, if it was.
    #[cfg(feature = "lean-unification")]
    pub(crate) fn code(&self, l: &Lit<Name, LVar>) -> Option<&MaudeLit> {
        self.forward.get(l)
    }

    pub(crate) fn variable_bound(&self) -> u64 {
        self.variable_bound
    }
}

/// The name constants of the equations of `sig` (`rrules`, each left side
/// then right side), each once, in the order of their first occurrence in a
/// left-to-right walk: the numbering [`ConvCtx::with_names`] and the rewrite
/// table of the in-process backends share. Empty for almost every theory:
/// only a user equation can have a name, and only a fresh one (`~'c'`).
pub(crate) fn equation_names(sig: &crate::maude_sig::MaudeSig) -> Vec<Name> {
    fn walk(t: &LNTerm, names: &mut Vec<Name>) {
        match t {
            Term::Lit(Lit::Con(n)) => {
                if !names.contains(n) {
                    names.push(*n);
                }
            }
            Term::Lit(Lit::Var(_)) => {}
            Term::App(_, args) => {
                for a in args.iter() {
                    walk(a, names);
                }
            }
        }
    }
    let mut names = Vec::new();
    for rule in sig.rrules() {
        walk(&rule.lhs, &mut names);
        walk(&rule.rhs, &mut names);
    }
    names
}

// =============================================================================
// LNTerm -> MTerm (forward)
// =============================================================================

/// Convert an `LNTerm` to an `MTerm`. Allocates fresh ids in `ctx` for
/// any new literals encountered.
pub fn lterm_to_mterm_global(t: &LNTerm, ctx: &mut ConvCtx) -> MTerm {
    // `map_lits` rebuilds through `f_app`, so AC args are flattened+sorted
    // and C/EMap args sorted by MaudeLit order after the left-to-right literal
    // imports.  This is HS `lTermToMTerm`'s `fApp o <$> mapM go as`
    // (Term/Maude/Types.hs, Raw.hs).
    crate::term::map_lits(t, &mut |lit| import_lit(lit, ctx))
}

fn import_lit(l: &Lit<Name, LVar>, ctx: &mut ConvCtx) -> MaudeLit {
    if let Some(m) = ctx.forward.get(l) {
        return m.clone();
    }
    let m = match l {
        Lit::Var(lv) => {
            let id = ctx.fresh_id();
            ctx.variable_bound = id + 1;
            MaudeLit::MaudeVar(id, lv.sort)
        }
        Lit::Con(n) => {
            let s = crate::lterm::sort_of_name(n);
            let id = ctx.fresh_id();
            MaudeLit::MaudeConst(id, s)
        }
    };
    ctx.forward.insert(*l, m.clone());
    ctx.inverse.insert(m.clone(), *l);
    m
}

// =============================================================================
// MTerm -> LNTerm (backward)
// =============================================================================

/// Convert an `MTerm` back to an `LNTerm` using the inverse bindings stored
/// in `ctx`. Variables introduced by Maude (`FreshVar`) get fresh `LVar`s
/// with names from `name_hint`. `MaudeConst`s must already be in the
/// bindings; otherwise we panic, mirroring the Haskell behaviour.
pub fn mterm_to_lnterm(
    t: &MTerm,
    ctx: &mut ConvCtx,
    name_hint: &str,
    next_idx: &mut u64,
) -> LNTerm {
    // `map_lits` mirrors HS's `fApp o <$> mapM (go . viewTerm) as`: the leaf
    // imports happen left-to-right, then AC/C applications are reconstructed
    // and sorted under the canonical LVar order.
    crate::term::map_lits(t, &mut |ml| import_mlit(ml, ctx, name_hint, next_idx))
}

fn import_mlit(
    ml: &MaudeLit,
    ctx: &mut ConvCtx,
    name_hint: &str,
    next_idx: &mut u64,
) -> Lit<Name, LVar> {
    // A literal already in the inverse map is one we sent to Maude.
    if let Some(orig) = ctx.inverse.get(ml).copied() {
        return orig;
    }
    // Sort-tolerant fallback: Maude can return a var with the same idx but a
    // widened sort.  This Rust-side compensation is intentionally stricter
    // than minting a second logical variable; TESLA Scheme1/2 are sensitive.
    if let MaudeLit::MaudeVar(idx, sort) = ml
        && let Some(orig) = lookup_canonical_var_lit(ctx, *sort, *idx)
    {
        return orig;
    }
    match ml {
        MaudeLit::FreshVar(_, sort) | MaudeLit::MaudeVar(_, sort) => {
            let idx = if let Some(next) = next_idx.checked_add(1) {
                std::mem::replace(next_idx, next)
            } else {
                // At the upper bound the counter stays at MAX. The inverse
                // table includes caller variables and all witnesses already
                // minted in this arm, including any previous use of MAX.
                let used: std::collections::BTreeSet<_> = ctx
                    .inverse
                    .values()
                    .filter_map(|lit| match lit {
                        Lit::Var(v) => Some(v.idx),
                        Lit::Con(_) => None,
                    })
                    .collect();
                std::iter::once(u64::MAX)
                    .chain(0..u64::MAX)
                    .find(|i| !used.contains(i))
                    .expect("finite Maude reply exhausted all u64 indices")
            };
            let lit = Lit::Var(LVar::new(name_hint, *sort, idx));
            ctx.inverse.insert(ml.clone(), lit);
            lit
        }
        MaudeLit::MaudeConst(_, _) => panic!("mterm_to_lnterm: unknown constant {:?}", ml),
    }
}

// =============================================================================
// Substitution conversion helpers (vfresh / vfree variants)
// =============================================================================

/// Information needed to translate a Maude substitution back to an LNSubst.
/// The Haskell uses `BindT` to share the variable map. We thread `ConvCtx`
/// explicitly.
pub fn substitute_lookup_var(ctx: &ConvCtx, sort: LSort, idx: u64) -> Option<LVar> {
    // Delegates to `lookup_canonical_var_lit` (identical strict lookup +
    // sort-tolerant fallback over the same candidate array) and projects the
    // hit to its `LVar`.  Every `MaudeVar(idx, sort)` key in `ctx.inverse` is
    // inserted only against a `Lit::Var` (`import_lit` maps Var->MaudeVar /
    // Con->MaudeConst, and the fresh-witness path at `mterm_to_lnterm` inserts
    // `Lit::Var`), so a `MaudeVar` key never resolves to a `Lit::Con`; the
    // per-candidate `Lit::Var` filter can therefore never skip a Con to find a
    // later Var, and the delegated form returns the same LVar for every input.
    //
    // The sort-tolerant fallback in `lookup_canonical_var_lit` is a known
    // Rust-side compensation, NOT yet traced to its upstream cause.  It
    // diverges from HS `msubstToLSubstVFresh`/`VFree`'s `lookupVar s i =
    // lookupBinding (MaudeVar i s)` (Term/Maude/Types.hs), which is
    // strict in the full `MaudeLit` sort and `error`s on a miss — there is no
    // any-sort fallback.  Kept to preserve current corpus parity until the
    // upstream cause is traced; do not change the fallback without a full
    // HS-parity corpus diff (TESLA Scheme1/2 are sensitive, per project
    // memory).
    match lookup_canonical_var_lit(ctx, sort, idx) {
        Some(Lit::Var(lv)) => Some(lv),
        _ => None,
    }
}

/// Like `substitute_lookup_var` but for term-reconstruction: returns
/// the matched literal (not just the LVar) so that callers in
/// `mterm_to_lnterm` can reuse the canonical original LVar instead of
/// fabricating a sort-mismatched fresh one.
pub fn lookup_canonical_var_lit(ctx: &ConvCtx, sort: LSort, idx: u64) -> Option<Lit<Name, LVar>> {
    if let Some(l) = ctx.inverse.get(&MaudeLit::MaudeVar(idx, sort)).cloned() {
        return Some(l);
    }
    for sort_candidate in &[
        LSort::Pub,
        LSort::Fresh,
        LSort::Nat,
        LSort::Msg,
        LSort::Node,
    ] {
        if *sort_candidate == sort {
            continue;
        }
        if let Some(l) = ctx
            .inverse
            .get(&MaudeLit::MaudeVar(idx, *sort_candidate))
            .cloned()
        {
            return Some(l);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lterm::{NameId, NameTag};

    /// The variant order `MaudeVar < FreshVar < MaudeConst`, and inside a
    /// variant the index before the sort, as HS's `MaudeLit` declares them.
    /// It orders the `ConvCtx` maps and the AC arguments of a wire term.
    #[test]
    fn maude_lit_ord_follows_the_haskell_declaration_order() {
        assert!(MaudeLit::MaudeVar(9, LSort::Msg) < MaudeLit::FreshVar(0, LSort::Msg));
        assert!(MaudeLit::FreshVar(9, LSort::Msg) < MaudeLit::MaudeConst(0, LSort::Msg));
        assert!(MaudeLit::MaudeVar(0, LSort::Node) < MaudeLit::MaudeVar(1, LSort::Pub));
        assert!(MaudeLit::MaudeVar(0, LSort::Pub) < MaudeLit::MaudeVar(0, LSort::Fresh));
    }

    /// HS sends a constant with `sortOfSkol` (Guarded.hs): a skolem keeps its
    /// variable's sort, here `Msg` (`c`), while a real public name is `Pub`
    /// (`p`) whatever its id.
    #[test]
    fn skolem_constant_keeps_its_variable_sort() {
        let msg_skol = Name {
            tag: NameTag::Skolem {
                idx: 7,
                sort: LSort::Msg,
            },
            id: NameId::new("x"),
        };
        let user_pub = Name::new(NameTag::Pub, "__skMSG__ordinary");
        let mut ctx = ConvCtx::new();
        let wire = |n: Name, ctx: &mut ConvCtx| {
            let mt = lterm_to_mterm_global(&Term::Lit(Lit::Con(n)), ctx);
            String::from_utf8(crate::maude_print::pp_mterm(&mt)).unwrap()
        };
        assert_eq!(wire(msg_skol, &mut ctx), "c(0)");
        assert_eq!(wire(user_pub, &mut ctx), "p(1)");
    }

    /// A variable survives the `LNTerm -> MTerm -> LNTerm` round trip and
    /// keeps its identity.  The forward pass registers the inverse binding,
    /// and the backward pass reads that binding.  The code therefore mints no
    /// new `name_hint` variable, and it leaves `next` unchanged.
    #[test]
    fn round_trip_var() {
        let v = LVar::new("x", LSort::Msg, 0);
        let t: LNTerm = Term::Lit(Lit::Var(v));
        let mut ctx = ConvCtx::new();
        let mt = lterm_to_mterm_global(&t, &mut ctx);
        assert_eq!(mt, Term::Lit(MaudeLit::MaudeVar(0, LSort::Msg)));
        let mut next = 0;
        let back = mterm_to_lnterm(&mt, &mut ctx, "z", &mut next);
        assert_eq!(t, back);
        assert_eq!(next, 0, "the binding was reused, not re-minted");
    }

    #[test]
    fn variable_bound_tracks_sparse_ids_and_ignores_trailing_constants() {
        let mut ctx = ConvCtx::new();
        let constant = |name| Term::Lit(Lit::Con(Name::new(NameTag::Pub, name)));
        let var = Term::Lit(Lit::Var(LVar::new("v", LSort::Msg, 0)));
        lterm_to_mterm_global(&constant("a"), &mut ctx);
        assert_eq!(ctx.variable_bound(), 0);
        assert_eq!(
            lterm_to_mterm_global(&var, &mut ctx),
            Term::Lit(MaudeLit::MaudeVar(1, LSort::Msg))
        );
        assert_eq!(ctx.variable_bound(), 2);
        lterm_to_mterm_global(&constant("b"), &mut ctx);
        lterm_to_mterm_global(&var, &mut ctx);
        assert_eq!(ctx.variable_bound(), 2);
    }

    /// `mterm_to_lnterm` sorts `em` (C/EMap) args by the FINAL `LVar`
    /// order, not Maude's back-conversion order.  An MTerm `em(<id for x.10>, <id for x.9>)` whose args map
    /// back to `x.10` and `x.9` must come back as `em(x.9, x.10)` (idx-first
    /// `LVar` order), matching HS `mTermToLNTerm`'s `fApp o`/`fAppC EMap`.
    #[test]
    fn back_conversion_sorts_c_arguments_by_final_lvar_order() {
        use crate::function_symbols::{CSym, FunSym};
        // Build the MaudeVar ids in the REVERSE-of-sorted order: id 0 binds
        // to the larger var (x.10), id 1 to the smaller (x.9).  So the raw
        // MTerm `em(x0, x1)` is em(x.10, x.9) — unsorted.
        let x10 = LVar::new("x", LSort::Msg, 10);
        let x9 = LVar::new("x", LSort::Msg, 9);
        let mut ctx = ConvCtx::new();
        let m0 = MaudeLit::MaudeVar(0, LSort::Msg);
        let m1 = MaudeLit::MaudeVar(1, LSort::Msg);
        ctx.inverse.insert(m0.clone(), Lit::Var(x10));
        ctx.inverse.insert(m1.clone(), Lit::Var(x9));

        let mt: MTerm = Term::App(
            FunSym::C(CSym::EMap),
            vec![Term::Lit(m0), Term::Lit(m1)].into(),
        );
        let mut next = 100;
        let back = mterm_to_lnterm(&mt, &mut ctx, "x", &mut next);

        // Expected: em(x.9, x.10), with the arguments sorted by index first.
        // The expectation uses the raw constructor and not `f_app_c`.  It
        // therefore cannot inherit the same argument sorting that this test
        // checks.
        assert_eq!(
            back,
            crate::term::unsafe_f_app(
                FunSym::C(CSym::EMap),
                vec![Term::Lit(Lit::Var(x9)), Term::Lit(Lit::Var(x10))],
            )
        );
    }
}
