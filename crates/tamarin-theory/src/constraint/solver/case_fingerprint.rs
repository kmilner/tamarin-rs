// Currently GPL 3.0; see README.md for licensing details.

//! A cheap pre-check for [`remove_redundant_cases`]: a per-case fingerprint
//! that every pair of cases the full deduplication could merge shares.
//!
//! The full path normalises every case (`norm_sys_for_compare`) and sorts
//! the normalised systems with `compare_systems_up_to_new_vars`, dropping a
//! case only when that comparison answers `Equal` for it and another case.
//! When every fingerprint differs, no pair can compare `Equal`, so nothing is
//! dropped and the full path returns its input in input order (it restores
//! input order after the sort); the caller then skips it.
//!
//! # Soundness
//!
//! Required: `compare_systems_up_to_new_vars(norm(a), norm(b)) == Equal`
//! implies `fingerprint(a) == fingerprint(b)`.  It follows from two facts
//! about every field the fingerprint reads:
//!
//! 1. Normalisation does not change the fingerprint:
//!    `fingerprint(norm(a)) == fingerprint(a)`.
//! 2. Two normalised systems that compare `Equal` hold structurally identical
//!    values in every field read, so they have the same fingerprint.
//!
//! Normalisation (`norm_sys_for_compare`) does four things to the fields read
//! here:
//!
//! * It maps every free variable through an injective, sort-preserving
//!   rename `ρ` that fixes each stable variable and sends every other one to
//!   a fresh, empty-named variable above every stable index (or leaves it as
//!   it is when the rename has no binding for it), so a non-stable variable
//!   never becomes a stable one.  A stable variable is fingerprinted as
//!   itself.  A non-stable variable is fingerprinted as its colour
//!   ([`Colours`]): its sort and the multiset of the contexts of its
//!   occurrences in the fields read.  An occurrence's context is built from
//!   the shape of the enclosing node (its fingerprint with every non-stable
//!   variable read as its sort), the fact's list, index and tag, and the
//!   path to the occurrence, none of which names a non-stable variable, so
//!   `v` in the input and `ρ(v)` in the normalised system have the same
//!   occurrences in the same contexts and the same colour.
//! * The rename is a `map_free` in its `Arbitrary` form, which rebuilds each
//!   application holding a renamed variable through `f_app`: AC arguments are
//!   flattened one level and sorted, a one-argument AC application collapses
//!   to its argument, and C arguments are sorted.  [`term_fp`] reads an AC
//!   application as the multiset of its fully flattened arguments (a single
//!   one standing for itself) and a C application as the multiset of its
//!   arguments; the occurrence paths step through AC and C applications
//!   without an argument position, and through a nested application of the
//!   same AC symbol or a one-argument AC application without a step.  None
//!   of those rebuilds changes either.
//! * It sorts the nodes by id without removing any, so the nodes are read as
//!   a multiset, and so are the occurrences that make up a colour.
//! * It sorts and deduplicates the other set-like stores and the goals, none
//!   of which is read here, and each equation-store disjunction after
//!   rewriting every substitution in it with `drop_name_hints`.  A
//!   disjunction is read as the set of its substitutions' fingerprints, so
//!   neither the order nor the duplicates change it.
//! * The equation store's free substitution is renamed on both sides of
//!   every binding and rebuilt by `Subst::from_list`, which drops a binding
//!   the rename turned into `x ~> x`.  The rename is injective, so only a
//!   binding of `x` to `x` itself or to one-argument AC applications around
//!   it can go, and whether it goes depends on whether the rename moves `x`
//!   (`map_free` rebuilds, and so collapses, only applications holding a
//!   moved variable).  Every such binding is skipped here, before and after
//!   normalisation alike.  A disjunction substitution is renamed on its domain only
//!   (its range variables count as fresh), and `drop_name_hints` then renames
//!   its range variables to fresh empty-named ones of the same sorts; a
//!   range variable is read as its sort alone.
//!
//! The fields read, and why each satisfies (2):
//!
//! * nodes: the comparison zips the two sorted node lists, comparing ids with
//!   `Ord LVar` (index, sort, name: structural) and rules with
//!   `compare_rules_up_to_new_vars`, then compares the lengths.  The rule
//!   comparison reads the info (derived `Ord`), premises, conclusions and
//!   actions (`Ord Fact` reads the tag and the terms, `Ord Term` is
//!   structural); it skips `new_vars`, and `Ord Fact` skips the annotations,
//!   so neither is read here.  Of the info only the rule name, the loop
//!   breakers and the intruder-rule info are read; the protocol rule
//!   attributes are left out (reading less keeps the argument intact).
//! * the equation store: derived `Ord` over the free substitution (a map:
//!   structural), the conjunction (a list of disjunctions, each a split id
//!   and a list of substitutions) and the next split id.
//! * `last_atom`, `next_goal_nr`, `source_kind`, and whether `side` is set:
//!   compared directly.  The rename maps `last_atom` like any variable;
//!   the other three it does not touch.
//!
//! The colours are computed from these same fields, so (2) holds for them
//! too.  Every other field (edges, less atoms, subterm store, formulas,
//! goals) is left out: a fingerprint of a subset of the compared
//! fields is still sound, only less discriminating.
//!
//! Distinct cases with equal fingerprints just take the full path.
//!
//! [`remove_redundant_cases`]: super::sources::remove_redundant_cases

use std::collections::BTreeSet;

use tamarin_term::function_symbols::FunSym;
use tamarin_term::lterm::{LNTerm, LVar};
use tamarin_term::term::Term;
use tamarin_term::vterm::Lit;
use tamarin_utils::{fx_hash_one, FastMap};

use crate::constraint::system::System;
use crate::fact::LNFact;
use crate::rule::{RuleACInst, RuleInfo};
use crate::tools::equation_store::EquationStore;

/// The splitmix64 finaliser: a bijective mix, so distinct inputs stay
/// distinct and a multiset sum of mixed values does not cancel structure.
fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Append `x` to the ordered sequence hashed so far in `acc`.
fn seq(acc: u64, x: u64) -> u64 {
    mix(acc.rotate_left(17) ^ x).wrapping_add(0x9e37_79b9_7f4a_7c15)
}

/// The fingerprint of an order-free collection: the wrapping sum of its
/// mixed elements and their count, which depend only on the multiset.
#[derive(Default, Clone, Copy)]
struct Bag {
    sum: u64,
    len: u64,
}

impl Bag {
    fn add(&mut self, x: u64) {
        self.sum = self.sum.wrapping_add(mix(x));
        self.len += 1;
    }

    fn fp(self, tag: u64) -> u64 {
        seq(seq(tag, self.len), self.sum)
    }
}

const TAG_STABLE: u64 = 1;
const TAG_RENAMED: u64 = 2;
const TAG_CONST: u64 = 3;
const TAG_AC: u64 = 4;
const TAG_C: u64 = 5;
const TAG_ORDERED: u64 = 6;
const TAG_NODE_ID: u64 = 7;
const TAG_LAST: u64 = 8;
const TAG_OCCURRENCE: u64 = 9;
const TAG_RANGE: u64 = 10;
const TAG_FREE_SUBST: u64 = 11;
const TAG_FRESH_SUBST: u64 = 12;

/// Visit the fully flattened arguments of an application of the AC symbol
/// `sym`: an argument that is itself an application of `sym` contributes its
/// own arguments.
fn for_each_ac_arg<'t>(sym: FunSym, args: &'t [LNTerm], visit: &mut impl FnMut(&'t LNTerm)) {
    for arg in args {
        match arg {
            Term::App(inner, inner_args) if *inner == sym => {
                for_each_ac_arg(sym, inner_args, visit)
            }
            _ => visit(arg),
        }
    }
}

/// The one flattened argument of an AC application, when it has exactly one
/// (`f_app_ac` then returns that argument itself).
fn single_ac_arg(sym: FunSym, args: &[LNTerm]) -> Option<&LNTerm> {
    let mut single = None;
    let mut count = 0;
    for_each_ac_arg(sym, args, &mut |arg| {
        single = Some(arg);
        count += 1;
    });
    (count == 1).then_some(single).flatten()
}

/// A term's fingerprint, with each variable read through `var`.  Unchanged
/// by `f_app`'s AC and C normalisation (see the module docs).
pub(crate) fn term_fp(t: &LNTerm, var: &impl Fn(&LVar) -> u64) -> u64 {
    match t {
        Term::Lit(Lit::Var(v)) => var(v),
        Term::Lit(Lit::Con(name)) => seq(TAG_CONST, fx_hash_one(name)),
        Term::App(sym @ FunSym::Ac(_), args) => {
            if let Some(arg) = single_ac_arg(*sym, args) {
                return term_fp(arg, var);
            }
            let mut bag = Bag::default();
            for_each_ac_arg(*sym, args, &mut |arg| bag.add(term_fp(arg, var)));
            bag.fp(seq(TAG_AC, fx_hash_one(sym)))
        }
        Term::App(sym @ FunSym::C(_), args) => {
            let mut bag = Bag::default();
            for arg in args.iter() {
                bag.add(term_fp(arg, var));
            }
            bag.fp(seq(TAG_C, fx_hash_one(sym)))
        }
        Term::App(sym @ (FunSym::NoEq(_) | FunSym::List), args) => {
            let mut acc = seq(seq(TAG_ORDERED, fx_hash_one(sym)), args.len() as u64);
            for arg in args.iter() {
                acc = seq(acc, term_fp(arg, var));
            }
            acc
        }
    }
}

/// Call `visit(v, path)` on every occurrence of a variable in `t`, where
/// `path` extends `at` by the steps to the occurrence: an argument position
/// under a free symbol, the symbol alone under an AC or C symbol, and no
/// step into a nested application of the same AC symbol or through a
/// one-argument AC application (see the module docs).
fn for_each_occurrence(t: &LNTerm, at: u64, visit: &mut impl FnMut(&LVar, u64)) {
    match t {
        Term::Lit(Lit::Var(v)) => visit(v, at),
        Term::Lit(Lit::Con(_)) => {}
        Term::App(sym @ FunSym::Ac(_), args) => {
            if let Some(arg) = single_ac_arg(*sym, args) {
                return for_each_occurrence(arg, at, visit);
            }
            let step = seq(at, seq(TAG_AC, fx_hash_one(sym)));
            for_each_ac_arg(*sym, args, &mut |arg| for_each_occurrence(arg, step, visit));
        }
        Term::App(sym @ FunSym::C(_), args) => {
            let step = seq(at, seq(TAG_C, fx_hash_one(sym)));
            for arg in args.iter() {
                for_each_occurrence(arg, step, visit);
            }
        }
        Term::App(sym @ (FunSym::NoEq(_) | FunSym::List), args) => {
            let step = seq(at, seq(TAG_ORDERED, fx_hash_one(sym)));
            for (i, arg) in args.iter().enumerate() {
                for_each_occurrence(arg, seq(step, i as u64), visit);
            }
        }
    }
}

fn info_fp(rule: &RuleACInst) -> u64 {
    match &rule.info {
        RuleInfo::Proto(p) => fx_hash_one(&(0u8, &p.name, &p.loop_breakers)),
        RuleInfo::Intr(i) => fx_hash_one(&(1u8, i)),
    }
}

fn fact_fp(fact: &LNFact, var: &impl Fn(&LVar) -> u64) -> u64 {
    let terms = fact.terms();
    let mut acc = seq(fx_hash_one(&fact.tag), terms.len() as u64);
    for t in terms.iter() {
        acc = seq(acc, term_fp(t, var));
    }
    acc
}

/// The three fact lists `compare_rules_up_to_new_vars` reads, in its order.
fn fact_lists(rule: &RuleACInst) -> [&[LNFact]; 3] {
    [&rule.premises, &rule.conclusions, &rule.actions]
}

/// The rule fields `compare_rules_up_to_new_vars` reads, less the protocol
/// rule attributes.
fn rule_fp(rule: &RuleACInst, var: &impl Fn(&LVar) -> u64) -> u64 {
    let mut acc = info_fp(rule);
    for facts in fact_lists(rule) {
        acc = seq(acc, facts.len() as u64);
        for fact in facts {
            acc = seq(acc, fact_fp(fact, var));
        }
    }
    acc
}

/// The variable `t` is, read through one-argument AC applications.
fn as_var(t: &LNTerm) -> Option<&LVar> {
    match t {
        Term::Lit(Lit::Var(v)) => Some(v),
        Term::App(sym @ FunSym::Ac(_), args) => single_ac_arg(*sym, args).and_then(as_var),
        _ => None,
    }
}

/// The equation store's fingerprint, with each free variable read through
/// `var` (see the module docs).
fn eq_store_fp(store: &EquationStore, var: &impl Fn(&LVar) -> u64) -> u64 {
    let mut free = Bag::default();
    for (v, t) in store.subst.iter() {
        // Skip a binding the rename may turn into `x ~> x`, which
        // `Subst::from_list` drops (see the module docs).
        if as_var(t) != Some(v) {
            free.add(seq(var(v), term_fp(t, var)));
        }
    }
    let mut acc = seq(free.fp(TAG_FREE_SUBST), store.conj.len() as u64);
    // Range variables count as fresh: the rename leaves them alone and
    // `drop_name_hints` renames them, so only their sort is read.
    let range_var = |v: &LVar| seq(TAG_RANGE, fx_hash_one(&v.sort));
    let mut substs: Vec<u64> = Vec::new();
    for disj in &store.conj {
        substs.clear();
        substs.extend(disj.substs.iter().map(|subst| {
            let mut bindings = Bag::default();
            for (v, t) in subst.iter() {
                bindings.add(seq(var(v), term_fp(t, &range_var)));
            }
            bindings.fp(TAG_FRESH_SUBST)
        }));
        // Normalisation sorts and deduplicates each disjunction.
        substs.sort_unstable();
        substs.dedup();
        acc = seq(seq(acc, fx_hash_one(&disj.split_id)), substs.len() as u64);
        for subst in &substs {
            acc = seq(acc, *subst);
        }
    }
    seq(acc, fx_hash_one(&store.next_split))
}

/// The colour of every non-stable variable of a system: its sort and the
/// multiset of the contexts of its occurrences in the nodes and the last
/// atom (see the module docs).  A variable with no such occurrence has its
/// sort alone.
struct Colours<'a> {
    stable: &'a BTreeSet<LVar>,
    occurrences: FastMap<LVar, Bag>,
}

impl<'a> Colours<'a> {
    fn of(sys: &System, stable: &'a BTreeSet<LVar>) -> Self {
        let mut occurrences: FastMap<LVar, Bag> = FastMap::default();
        let shape_var = |v: &LVar| Self::sort_only(stable, v);
        let mut add = |v: &LVar, context: u64| {
            if !stable.contains(v) {
                occurrences.entry(*v).or_default().add(context);
            }
        };
        for (id, rule) in sys.nodes.iter() {
            let shape = rule_fp(rule, &shape_var);
            add(id, seq(TAG_NODE_ID, shape));
            let at = seq(TAG_OCCURRENCE, shape);
            for (list, facts) in fact_lists(rule).into_iter().enumerate() {
                for (index, fact) in facts.iter().enumerate() {
                    let at = seq(
                        seq(seq(at, list as u64), index as u64),
                        fx_hash_one(&fact.tag),
                    );
                    for (position, t) in fact.terms().iter().enumerate() {
                        for_each_occurrence(t, seq(at, position as u64), &mut add);
                    }
                }
            }
        }
        if let Some(last) = &sys.last_atom {
            add(last, TAG_LAST);
        }
        Colours {
            stable,
            occurrences,
        }
    }

    /// A variable read as itself when stable and as its sort otherwise.
    fn sort_only(stable: &BTreeSet<LVar>, v: &LVar) -> u64 {
        if stable.contains(v) {
            seq(TAG_STABLE, fx_hash_one(v))
        } else {
            seq(TAG_RENAMED, fx_hash_one(&v.sort))
        }
    }

    /// A variable read as itself when stable and as its colour otherwise.
    fn colour(&self, v: &LVar) -> u64 {
        let base = Self::sort_only(self.stable, v);
        match self.occurrences.get(v) {
            Some(bag) => bag.fp(base),
            None => base,
        }
    }
}

/// The fingerprint of `sys` against the stable variables of a
/// `remove_redundant_cases` call (see the module docs).
pub(crate) fn system_fp(sys: &System, stable: &BTreeSet<LVar>) -> u64 {
    let colours = Colours::of(sys, stable);
    let var = |v: &LVar| colours.colour(v);
    let mut nodes = Bag::default();
    for (id, rule) in sys.nodes.iter() {
        nodes.add(seq(var(id), rule_fp(rule, &var)));
    }
    let mut acc = nodes.fp(0);
    acc = seq(acc, sys.last_atom.as_ref().map_or(0, var));
    acc = seq(acc, eq_store_fp(sys.eq_store(), &var));
    acc = seq(acc, sys.next_goal_nr);
    acc = seq(acc, fx_hash_one(&sys.source_kind));
    seq(acc, u64::from(sys.side.is_some()))
}

/// A coarse fingerprint that reads no variable: the multiset of the nodes'
/// rule shapes (the info as [`info_fp`] reads it, and the tag and arity of
/// every premise, conclusion and action), the number of equation-store
/// disjunctions, whether `last_atom` is set, `next_goal_nr`, `source_kind`
/// and whether `side` is set.
///
/// Sound in the sense of the module docs: normalisation renames variables,
/// sorts the nodes without removing any and sorts each disjunction's
/// substitutions, none of which changes a value read here, and two
/// normalised systems that compare `Equal` hold equal node lists (so equal
/// rule infos, fact tags and fact counts), equally many disjunctions and
/// equal values in the other fields read.  So cases with different shapes
/// never compare `Equal`.
pub(crate) fn shape_fp(sys: &System) -> u64 {
    let mut nodes = Bag::default();
    for (_, rule) in sys.nodes.iter() {
        let mut acc = info_fp(rule);
        for facts in fact_lists(rule) {
            acc = seq(acc, facts.len() as u64);
            for fact in facts {
                acc = seq(seq(acc, fx_hash_one(&fact.tag)), fact.terms().len() as u64);
            }
        }
        nodes.add(acc);
    }
    let mut acc = nodes.fp(0);
    acc = seq(acc, sys.eq_store().conj.len() as u64);
    acc = seq(acc, u64::from(sys.last_atom.is_some()));
    acc = seq(acc, sys.next_goal_nr);
    acc = seq(acc, fx_hash_one(&sys.source_kind));
    seq(acc, u64::from(sys.side.is_some()))
}

/// Whether no two of `systems` can compare `Equal` after normalisation.
///
/// Cases of different shapes ([`shape_fp`]) never do, so only cases that
/// share a shape need the full fingerprint, and those must be pairwise
/// distinct within each shape.  This holds whenever all full fingerprints
/// are pairwise distinct, so it answers `true` at least as often as
/// comparing them all.
pub(crate) fn fingerprints_distinct<'a>(
    systems: impl IntoIterator<Item = &'a System>,
    stable: &BTreeSet<LVar>,
) -> bool {
    let systems: Vec<&System> = systems.into_iter().collect();
    let mut shapes: Vec<(u64, usize)> = systems
        .iter()
        .enumerate()
        .map(|(i, s)| (shape_fp(s), i))
        .collect();
    shapes.sort_unstable();
    let mut fps: Vec<u64> = Vec::new();
    shapes.chunk_by(|a, b| a.0 == b.0).all(|group| {
        if group.len() < 2 {
            return true;
        }
        fps.clear();
        fps.extend(group.iter().map(|&(_, i)| system_fp(systems[i], stable)));
        fps.sort_unstable();
        fps.windows(2).all(|w| w[0] != w[1])
    })
}

#[cfg(test)]
#[path = "case_fingerprint_tests.rs"]
mod tests;
