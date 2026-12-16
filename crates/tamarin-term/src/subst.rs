// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of `Term.Substitution.SubstVFree` from
//! `lib/term/src/Term/Substitution/SubstVFree.hs`.
//!
//! We model a substitution as a `BTreeMap<V, VTerm<C, V>>` and apply it via
//! [`apply_vterm`], which preserves AC normal form by routing through the
//! smart constructors in [`crate::term`].  The locally-nameless counterparts
//! [`apply_bvterm`] and [`apply_bvar`] apply one to a term whose variables
//! are [`BVar`]s.
//!
//! The Haskell `Apply` typeclass is [`crate::apply`]; the `LSubst`/`LNSubst`
//! aliases live in later modules that depend on `LTerm`.

use std::collections::BTreeMap;

use crate::apply::Apply;
use crate::lterm::{lift_free, BVar, HasFrees, LVar};
use crate::term::{f_app, Term};
use crate::vterm::{Lit, VTerm};

/// A substitution mapping variables of type `V` to terms of type
/// `VTerm<C, V>`. The Haskell newtype is kept transparent here — callers
/// usually want to inspect or build the mapping.
///
/// HS `newtype Subst c v = Subst { sMap :: Map v (VTerm c v) }` derives
/// `Eq`/`Ord` over the one map field (SubstVFree.hs); `BTreeMap`'s `Ord`
/// compares ascending entries, as `Data.Map`'s does.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Subst<C, V> {
    map: BTreeMap<V, VTerm<C, V>>,
}

impl<C, V> Default for Subst<C, V> {
    fn default() -> Self {
        Subst {
            map: BTreeMap::new(),
        }
    }
}

impl<C, V> Subst<C, V>
where
    C: Ord + Clone,
    V: Ord + Clone,
{
    pub fn empty() -> Self {
        Subst::default()
    }

    /// `substFromList`: drop trivial `x ~> x` mappings, then build.
    pub fn from_list(pairs: impl IntoIterator<Item = (V, VTerm<C, V>)>) -> Self {
        let mut m = BTreeMap::new();
        for (v, t) in pairs {
            if !equal_to_var(&t, &v) {
                m.insert(v, t);
            }
        }
        Subst { map: m }
    }

    /// `substFromMap`: drop trivial `x ~> x` mappings.
    pub fn from_map(mut m: BTreeMap<V, VTerm<C, V>>) -> Self {
        m.retain(|v, t| !equal_to_var(t, v));
        Subst { map: m }
    }

    /// Take the underlying mapping out of the (invariant-checked) `Subst`.
    /// Crate-internal: lets pure re-tagging conversions (`free_to_fresh_raw`
    /// and the `compose_vfresh` no-range-var collapse) move/clone the map
    /// wholesale instead of round-tripping through `to_list`/`from_list`.
    pub(crate) fn into_map(self) -> BTreeMap<V, VTerm<C, V>> {
        self.map
    }

    pub fn dom(&self) -> impl Iterator<Item = &V> {
        self.map.keys()
    }
    pub fn range(&self) -> impl Iterator<Item = &VTerm<C, V>> {
        self.map.values()
    }
    /// Borrowing iterator over the `(var, term)` mappings in domain (key)
    /// order.  The non-cloning counterpart of [`to_list`]: callers that only
    /// need to read `v.idx` / walk the term avoid cloning every entry.
    pub fn iter(&self) -> impl Iterator<Item = (&V, &VTerm<C, V>)> {
        self.map.iter()
    }
    pub fn image_of(&self, v: &V) -> Option<&VTerm<C, V>> {
        self.map.get(v)
    }
    pub fn to_list(&self) -> Vec<(V, VTerm<C, V>)> {
        self.map
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect()
    }
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }
    pub fn len(&self) -> usize {
        self.map.len()
    }

    /// `restrict vars`: keep only mappings whose key is in `vars`.
    pub fn restrict(&self, vars: &[V]) -> Self
    where
        V: PartialEq,
    {
        let map = self
            .map
            .iter()
            .filter(|(v, _)| vars.contains(v))
            .map(|(v, t)| (v.clone(), t.clone()))
            .collect();
        Subst { map }
    }

    /// `mapRange f`: rewrite every range element with `f`, dropping any
    /// resulting trivial `x ~> x` entries.
    pub fn map_range<F: FnMut(VTerm<C, V>) -> VTerm<C, V>>(&self, mut f: F) -> Self {
        let map = self
            .map
            .iter()
            .filter_map(|(v, t)| {
                let t2 = f(t.clone());
                if equal_to_var(&t2, v) {
                    None
                } else {
                    Some((v.clone(), t2))
                }
            })
            .collect();
        Subst { map }
    }

    /// `applySubst self other` = apply `self` to the range of `other`.
    pub fn apply_subst(&self, other: &Self) -> Self {
        other.map_range(|t| apply_vterm(self, t))
    }

    /// `compose s1 s2` = `s1 . s2`. Effect: applying the result is the same
    /// as applying `s2` then `s1`.
    pub fn compose(&self, other: &Self) -> Self {
        let mut composed = self.apply_subst(other).map;
        // Add bindings from `self` whose domain is not already in `other`.
        for (v, t) in &self.map {
            if !other.map.contains_key(v) {
                composed.insert(v.clone(), t.clone());
            }
        }
        Subst { map: composed }
    }

    /// `self = factor.compose(self)` without rebuilding the map: the result,
    /// entry for entry, is the one `compose` returns. Only the images that
    /// mention `factor`'s domain are rewritten, in place; an entry that
    /// becomes trivial is dropped, and each binding of `factor` is added
    /// unless `self` already bound its variable.
    pub fn compose_into(&mut self, factor: &Self) {
        if factor.is_empty() {
            // `compose` maps every image through the empty substitution,
            // which keeps it, and adds nothing.
            return;
        }
        self.compose_bindings(factor, factor.map.iter());
    }

    /// `self = from_list([(v, image)]).compose(self)` without rebuilding the
    /// map: the result, entry for entry, is the one `compose` returns.
    /// `self`'s images are rewritten in place, an entry that becomes trivial
    /// is dropped, and `v ↦ image` is added unless `v` was already bound.
    pub fn compose_binding(&mut self, v: V, image: VTerm<C, V>) {
        let Some(binding) = SingleBinding::new(&v, &image) else {
            // `from_list` drops the trivial binding, and composing with the
            // empty substitution keeps every entry of `self`.
            return;
        };
        self.compose_bindings(&binding, std::iter::once((&v, &image)));
    }

    /// The shared body of [`compose_into`](Self::compose_into) and
    /// [`compose_binding`](Self::compose_binding): `factor` is a nonempty
    /// substitution whose non-trivial entries are `bindings`. Membership is
    /// decided against `self`'s domain before any entry is dropped, as
    /// `compose` decides it against its untouched right operand.
    fn compose_bindings<'a, S>(
        &mut self,
        factor: &S,
        bindings: impl Iterator<Item = (&'a V, &'a VTerm<C, V>)>,
    ) where
        S: crate::apply::LeafSubst<Const = C, Var = V>,
        C: 'a,
        V: 'a,
    {
        let unbound: Vec<(&V, &VTerm<C, V>)> = bindings
            .filter(|(v, _)| !self.map.contains_key(v))
            .collect();
        self.map.retain(|k, t| {
            if let Some(changed) = t.apply_changed(factor) {
                *t = changed;
            }
            !equal_to_var(t, k)
        });
        for (v, t) in unbound {
            self.map.insert(v.clone(), t.clone());
        }
    }
}

/// The substitution of one variable by a term that is not that variable,
/// with the lookups of the one-entry [`Subst`] built from it.
pub struct SingleBinding<'a, C, V> {
    var: &'a V,
    image: &'a VTerm<C, V>,
}

impl<'a, C, V: PartialEq> SingleBinding<'a, C, V> {
    /// `None` when `image` is `var` itself, which `Subst::from_list` drops.
    pub fn new(var: &'a V, image: &'a VTerm<C, V>) -> Option<Self> {
        (!equal_to_var(image, var)).then_some(SingleBinding { var, image })
    }
}

impl<C, V: Ord> crate::apply::LeafSubst for SingleBinding<'_, C, V> {
    type Const = C;
    type Var = V;

    fn image_of(&self, v: &V) -> Option<&VTerm<C, V>> {
        // `Ord`, as the map lookup of `Subst::image_of` compares.
        (v.cmp(self.var) == std::cmp::Ordering::Equal).then_some(self.image)
    }

    fn is_empty(&self) -> bool {
        false
    }
}

/// `instance Ord c => HasFrees (LSubst c)` (SubstVFree.hs).
///
/// The walk is the `M.Map` instance (LTerm.hs): each entry's key
/// before its value, in ascending key order.  The map rebuilds every entry as
/// a pair — key then value (LTerm.hs) — and goes back through
/// `substFromList`, which drops any binding the map turned into `x ~> x`.
impl<C: Ord + Clone> HasFrees for Subst<C, LVar> {
    fn for_each_free(&self, f: &mut dyn FnMut(&LVar)) {
        for (v, t) in self.map.iter() {
            v.for_each_free(f);
            t.for_each_free(f);
        }
    }

    fn map_free_with(self, f: &mut dyn FnMut(LVar) -> LVar, monotone: bool) -> Self {
        let mut pairs = Vec::with_capacity(self.map.len());
        for (v, t) in self.map {
            let v = v.map_free_with(f, monotone);
            let t = t.map_free_with(f, monotone);
            pairs.push((v, t));
        }
        Subst::from_list(pairs)
    }
}

/// Whether `t` is just the literal variable `v`.
fn equal_to_var<C, V: PartialEq>(t: &VTerm<C, V>, v: &V) -> bool {
    matches!(t, Term::Lit(Lit::Var(w)) if w == v)
}

/// `applyVTerm`: substitute through a whole term, re-AC-normalising.
pub fn apply_vterm<C: Ord + Clone, V: Ord + Clone>(s: &Subst<C, V>, t: VTerm<C, V>) -> VTerm<C, V> {
    t.apply(s)
}

/// `applyVTerm` against a raw substitution map — the entry point the
/// unification accumulator and the variant-subst walks use, where the mapping
/// exists only as a `BTreeMap`.
pub fn apply_vterm_map<C: Ord + Clone, V: Ord + Clone>(
    map: &BTreeMap<V, VTerm<C, V>>,
    t: VTerm<C, V>,
) -> VTerm<C, V> {
    t.apply(map)
}

/// HS's overlappable `Apply s (BVar v)` (SubstVFree.hs): a bound De
/// Bruijn index is left alone, and a free variable is rewritten by the
/// `Apply s v` instance the caller passes in — `Apply (Subst c v) v`
/// (SubstVFree.hs) for a plain variable, `Apply (Subst Name LVar)
/// SapicLVar` (Theory/Sapic/Term.hs) for a variable that carries a
/// type tag the rewrite preserves.
pub fn apply_bvar<V>(v: &BVar<V>, apply_free: &mut dyn FnMut(&V) -> V) -> BVar<V> {
    match v {
        BVar::Bound(i) => BVar::Bound(*i),
        BVar::Free(v) => BVar::Free(apply_free(v)),
    }
}

/// HS's overlapping `Apply (Subst c v) (VTerm c (BVar v))`
/// (SubstVFree.hs): replace every free literal in the substitution's
/// domain by its image, lifted back into `BVar` form with `fmapTerm (fmap
/// Free)`.  A bound index is not in the domain, so a binder cannot capture an
/// image variable.  The rebuild goes through [`f_app`], as HS's `bindTerm`
/// (Term/Term/Raw.hs) does, so AC argument lists are flattened and
/// re-sorted under the images.
pub fn apply_bvterm<C: Ord + Clone, V: Ord + Clone>(
    s: &Subst<C, V>,
    t: &VTerm<C, BVar<V>>,
) -> VTerm<C, BVar<V>> {
    match t {
        Term::Lit(Lit::Var(BVar::Free(v))) => match s.image_of(v) {
            Some(image) => lift_free(image),
            None => t.clone(),
        },
        Term::Lit(_) => t.clone(),
        Term::App(fsym, args) => f_app(
            *fsym,
            args.iter().map(|a| apply_bvterm(s, a)).collect::<Vec<_>>(),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::function_symbols::{pair_sym, AcSym};
    use crate::term::{f_app_ac, f_app_no_eq};
    use crate::vterm::{const_term, var_term};

    type C = u32;
    type V = &'static str;

    #[test]
    fn empty_substitution_is_identity() {
        let s: Subst<C, V> = Subst::empty();
        let t: VTerm<C, V> = f_app_no_eq(pair_sym(), vec![var_term("x"), const_term(1)]);
        assert_eq!(apply_vterm(&s, t.clone()), t);
    }

    /// `foldFrees f = foldFrees f . sMap` (SubstVFree.hs) through the
    /// `M.Map` instance (LTerm.hs): ascending key order, and inside an
    /// entry the key before its value.
    #[test]
    fn subst_folds_key_then_value_ascending() {
        use crate::lterm::{frees_list, LSort};
        let v = |n: &'static str, i: u64| LVar::new(n, LSort::Msg, i);
        // `Ord LVar` compares the index first (LTerm.hs), so `b.0` is
        // the smaller key even though `a` sorts before `b` by name.
        let s: Subst<C, LVar> = Subst::from_list(vec![
            (v("a", 1), var_term(v("x", 4))),
            (v("b", 0), var_term(v("y", 3))),
        ]);
        assert_eq!(
            frees_list(&s),
            vec![v("b", 0), v("y", 3), v("a", 1), v("x", 4)]
        );
    }

    /// `mapFrees f = (substFromList <$>) . mapFrees f . substToList`
    /// (SubstVFree.hs): the rebuild goes back through `substFromList`, so
    /// an entry the map turned into `x ~> x` disappears.
    #[test]
    fn subst_map_drops_identity_bindings() {
        use crate::lterm::LSort;
        let v = |n: &'static str, i: u64| LVar::new(n, LSort::Msg, i);
        let s: Subst<C, LVar> = Subst::from_list(vec![
            (v("x", 0), var_term(v("y", 1))),
            (v("z", 2), const_term(7)),
        ]);
        // Every variable goes to `y.1`, which makes the first entry
        // `y.1 ~> y.1` and leaves the second one `y.1 ~> 7`.
        let mapped = s.map_free(&mut |_| v("y", 1));
        assert_eq!(mapped.to_list(), vec![(v("y", 1), const_term(7))]);
    }

    #[test]
    fn from_list_drops_trivial() {
        let s: Subst<C, V> = Subst::from_list(vec![("x", var_term("x")), ("y", const_term(1))]);
        // `x ~> x` is dropped, only `y ~> 1` remains.
        assert_eq!(s.dom().copied().collect::<Vec<_>>(), vec!["y"]);
    }

    #[test]
    fn apply_replaces_variables() {
        let s: Subst<C, V> = Subst::from_list(vec![("x", const_term(7))]);
        let t: VTerm<C, V> = f_app_no_eq(pair_sym(), vec![var_term("x"), var_term("y")]);
        let out = apply_vterm(&s, t);
        assert_eq!(
            out,
            f_app_no_eq(pair_sym(), vec![const_term(7), var_term("y")])
        );
    }

    #[test]
    fn apply_preserves_ac_normalization() {
        // mult(x, 3) with {x ~> 1} should become mult(1, 3) — sorted.
        let t: VTerm<C, V> = f_app_ac(AcSym::Mult, vec![var_term("x"), const_term(3)]);
        let s: Subst<C, V> = Subst::from_list(vec![("x", const_term(1))]);
        let out = apply_vterm(&s, t);
        // Substitution may reorder; arguments must be sorted.
        if let Term::App(_, ts) = out {
            assert_eq!(&*ts, &[const_term(1), const_term(3)][..]);
        } else {
            panic!("expected AC application");
        }
    }

    /// `applyBLLit` (SubstVFree.hs) replaces a `Free` literal in the
    /// domain by its image, lifted back into `BVar` form; a `Bound` index and
    /// a constant are literals it hands back untouched.
    #[test]
    fn apply_bvterm_replaces_free_lits_and_keeps_bound_indices() {
        let s: Subst<C, V> = Subst::from_list(vec![(
            "x",
            f_app_no_eq(pair_sym(), vec![var_term("a"), const_term(2)]),
        )]);
        let inner: VTerm<C, BVar<V>> = f_app_no_eq(
            pair_sym(),
            vec![var_term(BVar::Bound(0)), var_term(BVar::Free("y"))],
        );
        let t: VTerm<C, BVar<V>> =
            f_app_no_eq(pair_sym(), vec![var_term(BVar::Free("x")), inner.clone()]);
        let image: VTerm<C, BVar<V>> =
            f_app_no_eq(pair_sym(), vec![var_term(BVar::Free("a")), const_term(2)]);
        assert_eq!(
            apply_bvterm(&s, &t),
            f_app_no_eq(pair_sym(), vec![image, inner])
        );
    }

    /// `bindTerm` rebuilds every application through `fApp`
    /// (Term/Term/Raw.hs), so an AC argument list is re-sorted under
    /// the images instead of keeping the positions of the original arguments.
    #[test]
    fn apply_bvterm_resorts_ac_arguments_after_a_rewrite() {
        // Stored AC-sorted as [Con 3, Var (Free "x")]; the image `Con 1` sorts
        // in front of `Con 3`.
        let t: VTerm<C, BVar<V>> =
            f_app_ac(AcSym::Mult, vec![var_term(BVar::Free("x")), const_term(3)]);
        let s: Subst<C, V> = Subst::from_list(vec![("x", const_term(1))]);
        let Term::App(_, args) = apply_bvterm(&s, &t) else {
            panic!("expected the AC application");
        };
        assert_eq!(&*args, &[const_term(1), const_term(3)][..]);
    }

    #[test]
    fn compose_applies_right_then_left() {
        // `compose s1 s2` applied to t == s1(s2(t)) (Haskell convention:
        // s1 *after* s2).
        // s1 = {x ~> y}, s2 = {y ~> 1}.
        let s1: Subst<C, V> = Subst::from_list(vec![("x", var_term("y"))]);
        let s2: Subst<C, V> = Subst::from_list(vec![("y", const_term(1))]);
        let composed = s1.compose(&s2);
        let t: VTerm<C, V> = var_term("x");
        // composed(x) = s1(s2(x)) = s1(x) = y.
        assert_eq!(apply_vterm(&composed, t), var_term("y"));
        // And for y: s2(y) = 1, s1(1) = 1.
        let t: VTerm<C, V> = var_term("y");
        assert_eq!(apply_vterm(&composed, t), const_term(1));
    }

    #[test]
    fn restrict_filters_domain() {
        let s: Subst<C, V> = Subst::from_list(vec![
            ("x", const_term(1)),
            ("y", const_term(2)),
            ("z", const_term(3)),
        ]);
        let r = s.restrict(&["x", "z"]);
        let dom: Vec<&V> = r.dom().collect();
        assert_eq!(dom, vec![&"x", &"z"]);
    }

    // =============================================================================
    // Haskell-faithfulness invariants
    // =============================================================================
    //
    // These tests pin semantic choices that were easy to miss.  See
    // `unification::haskell_invariants_tests` for the rationale section.

    /// `restrict` is a PURE KEY-FILTER (no chain-chase).
    ///
    /// Haskell `Theory.Tools.EquationStore.restrict` calls
    /// `Subst.restrict` (SubstVFree.hs):
    /// ```haskell
    /// restrict :: IsVar v => [v] -> Subst c v -> Subst c v
    /// restrict vs (Subst smap) = Subst (M.filterWithKey (\v _ -> v `elem` vs) smap)
    /// ```
    /// Nothing else: a kept binding keeps its value literally, never chased
    /// through the substitution to a fixed point.
    #[test]
    fn restrict_does_not_chain_chase() {
        // Build a subst with a chain: y → z, z → 1.
        // If restrict ⊇ {y}: should keep `y → z` LITERALLY, not collapse
        // to `y → 1`.  The dangling z is fine — Haskell falls back to
        // identity for unbound vars.
        let s: Subst<C, V> = Subst::from_list(vec![("y", var_term("z")), ("z", const_term(1))]);
        let r = s.restrict(&["y"]);
        // y must map to z (the var), NOT to 1 (the chain-chased value).
        assert_eq!(
            r.image_of(&"y"),
            Some(&var_term("z")),
            "restrict must not chain-chase: y → z stays y → z"
        );
        // z is filtered out entirely.
        assert_eq!(r.image_of(&"z"), None);
    }

    /// `compose` preserves `s1`'s domain when `s2` doesn't bind it.
    ///
    /// `compose(s1, s2)` should include bindings from s1 that aren't
    /// shadowed by s2.  Specifically: s1 = {x → 1}, s2 = {y → 2};
    /// composed should have BOTH x → 1 and y → 2.
    #[test]
    fn compose_merges_disjoint_domains() {
        let s1: Subst<C, V> = Subst::from_list(vec![("x", const_term(1))]);
        let s2: Subst<C, V> = Subst::from_list(vec![("y", const_term(2))]);
        let composed = s1.compose(&s2);
        assert_eq!(composed.image_of(&"x"), Some(&const_term(1)));
        assert_eq!(composed.image_of(&"y"), Some(&const_term(2)));
    }

    /// `compose` `s1` shadows `s2` for overlapping domain.
    ///
    /// If both bind `x`, the s1 binding wins in the final compose
    /// because compose iterates s2's bindings first (applying s1 into
    /// their values), then adds s1's own bindings that s2 doesn't
    /// already bind.  The Rust impl adds *s1*'s own binding for x ONLY
    /// IF s2 doesn't have x; this test pins that.
    #[test]
    fn compose_overlapping_domain_s2_takes_precedence_via_apply_subst() {
        // s1 = {x → 1}; s2 = {x → 99}.
        // compose first applies s1 to s2's range (no x in range, so
        // s2 unchanged); then adds s1's bindings whose domain isn't in
        // s2.  s2 has x, so s1's x → 1 is DROPPED.  Result: {x → 99}.
        //
        // This matches Haskell's `compose s1 s2` semantics: when s2
        // already binds v, s1's v-binding is shadowed by s2's.  Applying
        // composed to v gives s2(v) = 99.
        let s1: Subst<C, V> = Subst::from_list(vec![("x", const_term(1))]);
        let s2: Subst<C, V> = Subst::from_list(vec![("x", const_term(99))]);
        let composed = s1.compose(&s2);
        assert_eq!(
            composed.image_of(&"x"),
            Some(&const_term(99)),
            "compose: s2's binding wins when domains overlap and \
                    s1 doesn't transform s2's value."
        );
        assert_eq!(apply_vterm(&composed, var_term("x")), const_term(99));
    }

    /// `apply_subst` rewrites the RANGE of `other` only.
    ///
    /// `s1.apply_subst(s2)` rewrites every VALUE in s2 by applying s1.
    /// It does NOT touch s2's keys (which would change the domain).
    /// This is a building block of `compose`; getting it wrong
    /// silently corrupts every composition.
    #[test]
    fn apply_subst_rewrites_range_only_not_keys() {
        // s1 = {x → 1}; s2 = {y → x}.
        // s1.apply_subst(s2) = {y → 1}.  Key y unchanged, range x → 1.
        let s1: Subst<C, V> = Subst::from_list(vec![("x", const_term(1))]);
        let s2: Subst<C, V> = Subst::from_list(vec![("y", var_term("x"))]);
        let result = s1.apply_subst(&s2);
        assert_eq!(
            result.image_of(&"y"),
            Some(&const_term(1)),
            "apply_subst rewrites s2's range"
        );
        assert_eq!(
            result.image_of(&"x"),
            None,
            "apply_subst must NOT add new keys"
        );
    }

    /// `compose_binding` keeps exactly the entries, in the same map, that
    /// `compose` with the one-entry substitution returns: rewritten images,
    /// an entry that becomes trivial dropped, the binding added only for an
    /// unbound variable, and nothing for a trivial binding.
    #[test]
    fn compose_binding_is_compose_with_a_one_entry_substitution() {
        let pair = |a, b| f_app_no_eq(pair_sym(), vec![a, b]);
        let mult = |xs: Vec<VTerm<C, V>>| f_app_ac(AcSym::Mult, xs);
        let others: Vec<Subst<C, V>> = vec![
            Subst::empty(),
            Subst::from_list(vec![("y", var_term("x"))]),
            Subst::from_list(vec![
                ("y", mult(vec![var_term("x"), var_term("z")])),
                ("w", pair(var_term("x"), const_term(3))),
                ("u", const_term(4)),
            ]),
            Subst::from_list(vec![("x", const_term(5)), ("y", var_term("x"))]),
            Subst::from_list(vec![("y", var_term("z"))]),
        ];
        let images: Vec<VTerm<C, V>> = vec![
            const_term(1),
            var_term("x"),
            var_term("y"),
            var_term("z"),
            mult(vec![var_term("z"), var_term("u")]),
            pair(var_term("y"), mult(vec![var_term("y"), var_term("y")])),
        ];
        for other in &others {
            for v in ["x", "y", "z"] {
                for image in &images {
                    let expected = Subst::from_list([(v, image.clone())]).compose(other);
                    let mut composed = other.clone();
                    composed.compose_binding(v, image.clone());
                    assert_eq!(composed, expected, "{v} -> {image:?} after {other:?}");
                }
            }
        }
    }

    /// `compose_into` keeps exactly the entries `compose` returns, for every
    /// factor of up to three bindings over a small pool of variables and
    /// images (chains, cycles, AC images, bindings shadowed by the right
    /// operand, images that become trivial) composed into every right
    /// operand built the same way.
    #[test]
    fn compose_into_is_compose() {
        let pair = |a, b| f_app_no_eq(pair_sym(), vec![a, b]);
        let mult = |xs: Vec<VTerm<C, V>>| f_app_ac(AcSym::Mult, xs);
        let vars = ["x", "y", "z", "u"];
        let images: Vec<VTerm<C, V>> = vec![
            const_term(1),
            var_term("x"),
            var_term("y"),
            var_term("z"),
            var_term("w"),
            mult(vec![var_term("z"), var_term("u")]),
            pair(var_term("y"), mult(vec![var_term("y"), var_term("x")])),
        ];
        // Every substitution with at most `n` bindings over distinct
        // variables in `vars` order.
        let substs = |n: usize| -> Vec<Subst<C, V>> {
            let mut out: Vec<Vec<(V, VTerm<C, V>)>> = vec![Vec::new()];
            for v in vars {
                let mut next = out.clone();
                for s in &out {
                    if s.len() < n {
                        for image in &images {
                            let mut s = s.clone();
                            s.push((v, image.clone()));
                            next.push(s);
                        }
                    }
                }
                out = next;
            }
            out.into_iter().map(Subst::from_list).collect()
        };
        let factors = substs(3);
        let others = substs(2);
        let mut checked = 0usize;
        for factor in &factors {
            for other in &others {
                let expected = factor.compose(other);
                let mut composed = other.clone();
                composed.compose_into(factor);
                assert_eq!(composed, expected, "{factor:?} after {other:?}");
                checked += 1;
            }
        }
        assert!(checked > 100_000, "{checked}");
    }
}
