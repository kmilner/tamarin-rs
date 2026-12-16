// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Scoped SAPIC binders and renaming, from Theory.Sapic.Process.

use crate::formula::formula_frees;
use crate::sapic::*;
use std::collections::{BTreeMap, BTreeSet};
use tamarin_term::lterm::LVar;

pub(crate) fn collect_vars(
    out: &mut BTreeSet<SapicLVar>,
) -> impl FnMut(ProcessField<'_, SapicLVar>) {
    |field| match field {
        ProcessField::Variable(v) => {
            out.insert(v.clone());
        }
        ProcessField::MatchVariables(vs) => out.extend(vs.iter().cloned()),
        ProcessField::Term(t) => out.extend(frees_sapic_term(t)),
        ProcessField::Formula(f) => out.extend(formula_frees(f)),
    }
}

fn renaming(ren: &BTreeMap<LVar, LVar>) -> impl Fn(&SapicLVar) -> Option<SapicTerm> + '_ {
    |v| {
        ren.get(&v.var)
            .map(|id| tamarin_term::vterm::var_term(SapicLVar::new(*id, v.stype.clone())))
    }
}

pub fn rename_action(
    ren: &BTreeMap<LVar, LVar>,
    action: &SapicAction<SapicLVar>,
) -> SapicAction<SapicLVar> {
    apply_action(&renaming(ren), action)
}

pub fn rename_comb(
    ren: &BTreeMap<LVar, LVar>,
    comb: &ProcessCombinator<SapicLVar>,
) -> ProcessCombinator<SapicLVar> {
    apply_comb(&renaming(ren), comb)
}

fn process_vars<A>(
    p: &Process<A, SapicLVar>,
    annotations: impl Fn(&A, &mut BTreeSet<SapicLVar>),
) -> Vec<SapicLVar> {
    let mut vars = BTreeSet::new();
    for_each_process(p, &mut |node| {
        node.for_each_field(collect_vars(&mut vars));
        annotations(node.annotation(), &mut vars);
    });
    vars.into_iter().collect()
}

pub fn vars_proc<A>(p: &Process<A, SapicLVar>) -> Vec<SapicLVar> {
    process_vars(p, |_, _| {})
}

pub fn vars_proc_with_annotations<A: GoodAnnotation>(p: &Process<A, SapicLVar>) -> Vec<SapicLVar> {
    process_vars(p, |ann, vars| {
        let ann = ann.parsed();
        if let Some(loc) = &ann.location {
            vars.extend(frees_sapic_term(loc));
        }
        vars.extend(ann.generated_binders.iter().cloned());
    })
}

fn pattern_declarations(vars: Vec<SapicLVar>, matches: &BTreeSet<SapicLVar>) -> Vec<SapicLVar> {
    let ids: BTreeSet<_> = matches.iter().map(|v| v.var).collect();
    vars.into_iter().filter(|v| !ids.contains(&v.var)).collect()
}

pub fn action_binder_declarations(a: &SapicAction<SapicLVar>) -> Vec<SapicLVar> {
    match a {
        SapicAction::New(v) => vec![v.clone()],
        SapicAction::ChIn {
            msg, match_vars, ..
        } => pattern_declarations(frees_sapic_term(msg), match_vars),
        SapicAction::Msr {
            prems, match_vars, ..
        } => pattern_declarations(
            prems.iter().flat_map(frees_sapic_fact).collect(),
            match_vars,
        ),
        _ => vec![],
    }
}

pub fn combinator_binder_declarations(c: &ProcessCombinator<SapicLVar>) -> Vec<SapicLVar> {
    match c {
        ProcessCombinator::Lookup(_, v) => vec![v.clone()],
        ProcessCombinator::Let {
            left, match_vars, ..
        } => pattern_declarations(frees_sapic_term(left), match_vars),
        _ => vec![],
    }
}

fn unique_identities(vars: Vec<SapicLVar>) -> Vec<SapicLVar> {
    let mut seen = BTreeSet::new();
    vars.into_iter().filter(|v| seen.insert(v.var)).collect()
}

pub fn action_binders(a: &SapicAction<SapicLVar>) -> Vec<SapicLVar> {
    unique_identities(action_binder_declarations(a))
}

pub fn combinator_binders(c: &ProcessCombinator<SapicLVar>) -> Vec<SapicLVar> {
    unique_identities(combinator_binder_declarations(c))
}

pub fn rename_action_binders(
    ren: &BTreeMap<LVar, LVar>,
    a: &SapicAction<SapicLVar>,
) -> SapicAction<SapicLVar> {
    match a {
        SapicAction::ChIn {
            chan,
            msg,
            match_vars,
        } => SapicAction::ChIn {
            chan: chan.clone(),
            msg: apply_term(&renaming(ren), msg),
            match_vars: match_vars.clone(),
        },
        _ => rename_action(ren, a),
    }
}

pub fn rename_combinator_binders(
    ren: &BTreeMap<LVar, LVar>,
    c: &ProcessCombinator<SapicLVar>,
) -> ProcessCombinator<SapicLVar> {
    match c {
        ProcessCombinator::Lookup(key, v) => {
            ProcessCombinator::Lookup(key.clone(), apply_var(&renaming(ren), v))
        }
        ProcessCombinator::Let {
            left,
            right,
            match_vars,
        } => ProcessCombinator::Let {
            left: apply_term(&renaming(ren), left),
            right: right.clone(),
            match_vars: match_vars.clone(),
        },
        _ => c.clone(),
    }
}

/// Apply a composition for one subtree. Only images changed by the
/// composition and newly introduced keys need restoring on return.
pub fn with_renaming<T>(
    env: &mut BTreeMap<LVar, LVar>,
    new: &BTreeMap<LVar, LVar>,
    visit: impl FnOnce(&mut BTreeMap<LVar, LVar>) -> T,
) -> T {
    if new.is_empty() {
        return visit(env);
    }
    let mut changed = Vec::new();
    for (&key, image) in env.iter_mut() {
        if let Some(next) = new.get(image) {
            changed.push((key, *image));
            *image = *next;
        }
    }
    let mut added = Vec::new();
    for (&key, &value) in new {
        if let std::collections::btree_map::Entry::Vacant(slot) = env.entry(key) {
            slot.insert(value);
            added.push(key);
        }
    }
    let result = visit(env);
    for key in added {
        env.remove(&key);
    }
    env.extend(changed);
    result
}

pub fn rename_annotation(
    ren: &BTreeMap<LVar, LVar>,
    ann: &ProcessParsedAnnotation,
) -> ProcessParsedAnnotation {
    ann.clone().map_terms(|t| apply_term(&renaming(ren), &t))
}
