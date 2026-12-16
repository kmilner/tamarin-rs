// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Process-call inlining.
//!
//! HS inlines process definitions at PARSE TIME: when the parser
//! (`actionprocess`, `Theory/Text/Parser/Sapic.hs`) reads an identifier
//! `P(t1,..,tn)`, it looks the definition up (`checkProcess`), builds the
//! parameter substitution `params -> args`, freshens local binders before
//! applying that substitution, and emits
//!
//! ```text
//! ProcessAction (ProcessCall name args) mempty
//!     (processAddAnnotation substitutedBody (mempty {processnames = [name]}))
//! ```
//!
//! The `ProcessCall` action node is a pure marker — its base translation is a
//! trivial pass-through (`Basetranslation.hs`); the real behaviour comes
//! from the substituted body that follows it as the action's continuation.
//!
//! The RS parser does NOT inline (it produces a `p::Process::Call { name, args }`
//! node), so we reproduce HS's inlining here, on the way from the parser AST to
//! the theory AST.  [`convert_process_with_defs`] resolves every `Call` against
//! the already-elaborated definitions that precede the call and substitutes the
//! parameters. Keeping resolved internal bodies in the environment is important:
//! a definition cannot acquire visibility of a later definition retroactively,
//! and recursive cycles cannot send conversion into unbounded recursion.
//!
//! Call expansion uses type-independent variable identities and freshens local
//! binders within their scopes before substituting the actual arguments.

use std::collections::{BTreeMap, BTreeSet};
use tamarin_term::lterm::LVar;

use tamarin_parser::ast as p;
use tamarin_term::maude_sig::MaudeSig;
use tamarin_utils::fresh::{after_index, FastFreshState, MonadFresh};

use crate::process_convert::{
    add_root_annotation, convert_process_with, term as convert_term, ConvertError,
};
use crate::sapic::{
    apply_m_action, apply_m_comb, apply_term, Captured, GoodAnnotation, PlainProcess, Process,
    SapicAction, SapicLVar, SapicSubst, SapicTerm,
};
use crate::sapic_scope::*;
use crate::theory::ProcessDef;

/// Definitions visible at the current source position (HS `lookupProcessDef`,
/// `TheoryObject.hs`). Each body was elaborated when its declaration
/// was encountered, against the environment that existed immediately before
/// it. The item walk inserts a definition only after elaborating its body.
pub type ProcessDefMap = BTreeMap<String, ProcessDef>;

/// `convert_process` with process-definition resolution.  Identical to
/// `convert_process` for every node except `Call`, which is inlined here.
pub fn convert_process_with_defs(
    proc: &p::Process,
    defs: &ProcessDefMap,
    sig: &MaudeSig,
) -> Result<PlainProcess, ConvertError> {
    convert_process_avoiding(proc, defs, sig, &[])
}

pub(crate) fn convert_process_avoiding(
    proc: &p::Process,
    defs: &ProcessDefMap,
    sig: &MaudeSig,
    used: &[LVar],
) -> Result<PlainProcess, ConvertError> {
    let mut body = convert_process_with(
        proc,
        sig,
        &mut used.to_vec(),
        &mut |name, args, sig, reserved| inline_call(name, args, defs, sig, reserved),
    )?;
    match_bound_msr_variables(&mut body, &mut used.iter().copied().collect());
    Ok(body)
}

fn with_vars<T>(
    scope: &mut BTreeSet<LVar>,
    vars: impl IntoIterator<Item = SapicLVar>,
    visit: impl FnOnce(&mut BTreeSet<LVar>) -> T,
) -> T {
    let added: Vec<_> = vars
        .into_iter()
        .map(|v| v.var)
        .filter(|&v| scope.insert(v))
        .collect();
    let result = visit(scope);
    for var in added {
        scope.remove(&var);
    }
    result
}

fn match_bound_msr_variables(p: &mut PlainProcess, bound: &mut BTreeSet<LVar>) {
    match p {
        Process::Null(_) | Process::Action(SapicAction::ProcessCall(..), _, _) => {}
        Process::Action(ac, _, body) => {
            if let SapicAction::Msr {
                prems, match_vars, ..
            } = ac
            {
                match_vars.extend(
                    prems
                        .iter()
                        .flat_map(crate::sapic::frees_sapic_fact)
                        .filter(|v| bound.contains(&v.var)),
                );
            }
            with_vars(bound, action_binders(ac), |bound| {
                match_bound_msr_variables(body, bound)
            });
        }
        Process::Comb(c, _, l, r) => {
            with_vars(bound, combinator_binders(c), |bound| {
                match_bound_msr_variables(l, bound)
            });
            match_bound_msr_variables(r, bound);
        }
    }
}

pub(crate) fn parameter_binder(p: &PlainProcess, params: &[LVar]) -> Option<SapicLVar> {
    let clash = |vars: Vec<SapicLVar>| {
        vars.into_iter()
            .find(|v| params.contains(&v.var) && !v.var.name.starts_with("pat_"))
    };
    match p {
        Process::Null(_) => None,
        Process::Action(ac, _, rest) => {
            clash(action_binders(ac)).or_else(|| parameter_binder(rest, params))
        }
        Process::Comb(c, _, l, r) => clash(combinator_binders(c))
            .or_else(|| parameter_binder(l, params))
            .or_else(|| parameter_binder(r, params)),
    }
}

/// Inline one `P(args)` call (HS `actionprocess` identifier branch,
/// `Theory/Text/Parser/Sapic.hs`).
fn inline_call(
    name: &str,
    args: &[p::Term],
    defs: &ProcessDefMap,
    sig: &MaudeSig,
    reserved: &[LVar],
) -> Result<PlainProcess, ConvertError> {
    use crate::sapic::ProcessParsedAnnotation;

    // `checkProcess` (Theory/Text/Parser/Sapic.hs): fail if the
    // process is undefined.
    let def = defs
        .get(name)
        .ok_or_else(|| ConvertError::new(format!("process not defined: {name}")))?;

    // Convert the actual argument terms.
    let sapic_args: Vec<SapicTerm> = args
        .iter()
        .map(|a| convert_term(a, sig))
        .collect::<Result<_, _>>()?;

    // Process calls pair formals and actuals in order (Parser/Sapic.hs).
    let params = def.vars.as_deref().unwrap_or_default();
    let subst = SapicSubst::from_list(params.iter().cloned().zip(sapic_args.iter().cloned()));
    let substituted = expand_process_call(def.vars.as_deref(), reserved, &subst, def.body.clone())
        .map_err(|e| ConvertError::new(e.to_string()))?;

    // `processAddAnnotation substP (mempty {processnames = [name]})`: tag the
    // body's root node with the call name (drives `role=` / colour).
    let mut name_ann = ProcessParsedAnnotation::empty();
    name_ann.process_names = vec![name.to_string()];
    let annotated = add_root_annotation(substituted, name_ann);

    // Wrap in the `ProcessCall` marker action
    // (Theory/Text/Parser/Sapic.hs).
    Ok(Process::Action(
        SapicAction::ProcessCall(name.to_string(), sapic_args),
        ProcessParsedAnnotation::empty(),
        Box::new(annotated),
    ))
}

/// Capture-avoiding process-call expansion with a scoped alpha-renaming environment.
pub(crate) fn expand_process_call<A: GoodAnnotation + Clone>(
    parameters: Option<&[SapicLVar]>,
    reserved: &[LVar],
    original: &SapicSubst,
    mut p: Process<A, SapicLVar>,
) -> Result<Process<A, SapicLVar>, Captured> {
    let proc_vars = vars_proc_with_annotations(&p);
    let images: BTreeMap<_, _> = original.iter().map(|(v, t)| (v.var, t.clone())).collect();
    let subst = SapicSubst::from_list(
        proc_vars
            .iter()
            .chain(original.dom())
            .filter_map(|v| images.get(&v.var).map(|t| (v.clone(), t.clone()))),
    );
    let incoming: BTreeSet<_> = subst
        .range()
        .flat_map(crate::sapic::frees_sapic_term)
        .map(|v| v.var)
        .collect();
    let max_index = reserved
        .iter()
        .copied()
        .chain(proc_vars.iter().map(|v| v.var))
        .chain(subst.dom().map(|v| v.var))
        .chain(incoming.iter().copied())
        .map(|v| v.idx)
        .max();
    let caller = reserved.iter().copied().collect();
    let mut expansion = Expansion {
        closed: parameters.is_some(),
        // Identity substitutions are omitted, so keep the explicit formals
        // too: nested P(pat_x) must not freshen P's own pattern parameter away.
        pattern_parameters: parameters
            .into_iter()
            .flatten()
            .map(|v| v.var)
            .chain(images.keys().copied())
            .filter(|v| v.name.starts_with("pat_"))
            .collect(),
        caller: &caller,
        incoming,
        subst,
        fresh: FastFreshState::seeded(max_index.map_or(0, after_index)),
    };
    expansion.go(
        &mut p,
        CallScope {
            used: &mut caller.clone(),
            local: &mut BTreeSet::new(),
            renaming: &mut BTreeMap::new(),
        },
    )?;
    Ok(p)
}

/// Each binder extends the continuation or success branch only.
struct CallScope<'a> {
    used: &'a mut BTreeSet<LVar>,
    local: &'a mut BTreeSet<LVar>,
    renaming: &'a mut BTreeMap<LVar, LVar>,
}

impl CallScope<'_> {
    fn with_binders<T>(
        &mut self,
        vars: BTreeSet<SapicLVar>,
        bound: Vec<SapicLVar>,
        ren: &BTreeMap<LVar, LVar>,
        visit: impl FnOnce(CallScope<'_>) -> T,
    ) -> T {
        with_vars(self.used, vars, |used| {
            with_vars(self.local, bound, |local| {
                with_renaming(self.renaming, ren, |renaming| {
                    visit(CallScope {
                        used,
                        local,
                        renaming,
                    })
                })
            })
        })
    }
}

struct Expansion<'a> {
    closed: bool,
    pattern_parameters: BTreeSet<LVar>,
    caller: &'a BTreeSet<LVar>,
    incoming: BTreeSet<LVar>,
    subst: SapicSubst,
    fresh: FastFreshState,
}

impl Expansion<'_> {
    fn freshening(
        &mut self,
        used: &BTreeSet<LVar>,
        ann: &crate::sapic::ProcessParsedAnnotation,
        bound: &[SapicLVar],
    ) -> BTreeMap<LVar, LVar> {
        let generated: BTreeSet<_> = ann.generated_binders.iter().map(|v| v.var).collect();
        bound
            .iter()
            .map(|v| v.var)
            .filter(|v| {
                // Pattern formals stand for the caller's supplied syntax,
                // not a local binding to rename before substitution.
                !self.pattern_parameters.contains(v)
                    && (self.incoming.contains(v)
                        || (self.closed && self.caller.contains(v))
                        || (generated.contains(v) && used.contains(v)))
            })
            .map(|v| (v, LVar::new(v.name, v.sort, self.fresh.fresh_ident(v.name))))
            .collect()
    }

    fn annotation(
        &self,
        local: &BTreeSet<LVar>,
        bound: &[SapicLVar],
        ren: &BTreeMap<LVar, LVar>,
        mut ann: crate::sapic::ProcessParsedAnnotation,
    ) -> crate::sapic::ProcessParsedAnnotation {
        // Closed calls own local binders even before a collision occurs.
        // Preserve that ownership through open wrappers, but do not mark a
        // repeated local declaration: it must still fail rebinding checks.
        let owned = bound
            .iter()
            .map(|v| v.var)
            .filter(|v| self.closed && !local.contains(v) && !self.pattern_parameters.contains(v));
        for v in ren.keys().copied().chain(owned) {
            let sv = SapicLVar::untyped(v);
            if !ann.generated_binders.contains(&sv) {
                ann.generated_binders.push(sv);
            }
        }
        apply_annotation(&self.subst, rename_annotation(ren, &ann))
    }

    fn go<A: GoodAnnotation + Clone>(
        &mut self,
        p: &mut Process<A, SapicLVar>,
        mut scope: CallScope<'_>,
    ) -> Result<(), Captured> {
        let env = &*scope.renaming;
        match p {
            Process::Null(ann) => {
                let parsed = apply_annotation(&self.subst, rename_annotation(env, ann.parsed()));
                *ann = ann.clone().set_parsed(parsed);
            }
            Process::Action(ac, ann, rest) => {
                let renamed = rename_action(env, ac);
                let parsed = rename_annotation(env, ann.parsed());
                let bound = action_binders(&renamed);
                let ren = self.freshening(scope.used, &parsed, &bound);
                *ac = apply_m_action(&self.subst, &rename_action_binders(&ren, &renamed))?;
                *ann = ann
                    .clone()
                    .set_parsed(self.annotation(scope.local, &bound, &ren, parsed));
                let mut vars = BTreeSet::new();
                ac.for_each_field(collect_vars(&mut vars));
                scope.with_binders(vars, action_binders(ac), &ren, |scope| self.go(rest, scope))?;
            }
            Process::Comb(c, ann, l, r) => {
                let renamed = rename_comb(env, c);
                let parsed = rename_annotation(env, ann.parsed());
                let bound = combinator_binders(&renamed);
                let ren = self.freshening(scope.used, &parsed, &bound);
                *c = apply_m_comb(&self.subst, &rename_combinator_binders(&ren, &renamed))?;
                *ann = ann
                    .clone()
                    .set_parsed(self.annotation(scope.local, &bound, &ren, parsed));
                let mut vars = BTreeSet::new();
                c.for_each_field(collect_vars(&mut vars));
                scope.with_binders(vars, combinator_binders(c), &ren, |scope| self.go(l, scope))?;
                self.go(r, scope)?;
            }
        }
        Ok(())
    }
}

/// Upstream #922's `applyMProcessParsedAnnotation`: locations are ordinary
/// terms, so substitution may replace a location variable by any term (not
/// merely another variable). Process names and the back-substitution are
/// deliberately left untouched.
fn apply_annotation(
    subst: &SapicSubst,
    ann: crate::sapic::ProcessParsedAnnotation,
) -> crate::sapic::ProcessParsedAnnotation {
    ann.map_terms(|loc| apply_term(&|v| subst.image_of(v).cloned(), &loc))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sapic::{apply_action, apply_comb, ProcessCombinator};

    use std::collections::BTreeSet;
    use tamarin_term::lterm::LSort;

    #[test]
    fn both_process_converters_mark_bound_msr_premises_as_matches() {
        let parsed =
            tamarin_parser::parse_theory("theory T begin process: new x; [A(x)] --> [] end", &[])
                .unwrap();
        let proc = parsed
            .items
            .iter()
            .find_map(|item| match item {
                p::TheoryItem::TopLevelProcess(proc) => Some(proc),
                _ => None,
            })
            .unwrap();
        let sig = tamarin_term::maude_sig::pair_maude_sig();
        let plain = crate::process_convert::convert_process(proc, &sig).unwrap();
        assert_eq!(
            plain,
            convert_process_with_defs(proc, &ProcessDefMap::new(), &sig).unwrap()
        );
        let Process::Action(SapicAction::New(x), _, body) = plain else {
            panic!()
        };
        let Process::Action(SapicAction::Msr { match_vars, .. }, _, _) = *body else {
            panic!()
        };
        assert_eq!(match_vars, BTreeSet::from([x]));
    }

    #[test]
    fn closed_call_ownership_does_not_leak_into_failure_branches() {
        for prefix in ["lookup 'key' as x", "let x = 'a'"] {
            let source = format!(
                "theory ClosedBranches begin
                 let C() = {prefix} in event Seen(x) else in(x); event Seen(x)
                 let O = C()
                 let W(x) = O
                 process: W('caller')
                 end"
            );
            let parsed = tamarin_parser::parse_theory(&source, &[]).unwrap();
            let theory = crate::elaborate::elaborate(&parsed).unwrap();
            let mut binders = Vec::new();
            crate::sapic::for_each_process(theory.processes().next().unwrap(), &mut |p| {
                let (bound, ann) = match p {
                    Process::Action(ac, ann, _) => (action_binders(ac), ann),
                    Process::Comb(c, ann, _, _) => (combinator_binders(c), ann),
                    Process::Null(_) => return,
                };
                for v in bound {
                    assert!(ann.generated_binders.iter().any(|owned| owned.var == v.var));
                    binders.push(v.var);
                }
            });
            assert_eq!(binders.len(), 2, "{prefix}");
            assert_ne!(binders[0], binders[1], "{prefix}");
        }
    }

    #[test]
    fn pattern_formals_survive_caller_collisions_and_nested_identity_calls() {
        let inputs = |binder| {
            let source = format!(
                "theory PatternFormal begin
                 let P(pat_x) = in(pat_x); event Seen(pat_x)
                 let Nested(pat_x) = P(pat_x)
                 process: new {binder}; (P(<'a','b'>) | Nested('c'))
                 end"
            );
            let parsed = tamarin_parser::parse_theory(&source, &[]).unwrap();
            let theory = crate::elaborate::elaborate(&parsed).unwrap();
            let mut inputs = Vec::new();
            crate::sapic::for_each_process(theory.processes().next().unwrap(), &mut |p| {
                if let Process::Action(SapicAction::ChIn { msg, .. }, _, _) = p {
                    inputs.push(msg.clone());
                }
            });
            assert_eq!(inputs.len(), 2);
            assert!(inputs
                .iter()
                .all(|t| crate::sapic::frees_sapic_term(t).is_empty()));
            inputs
        };
        assert_eq!(inputs("pat_x"), inputs("unused"));
    }

    #[test]
    fn call_substitution_rewrites_let_and_msr_match_vars() {
        let x = SapicLVar::untyped(tamarin_term::lterm::LVar::new("x", LSort::Msg, 0));
        let a = SapicLVar::untyped(tamarin_term::lterm::LVar::new("a", LSort::Msg, 0));
        let image = tamarin_term::builtin::pair(
            tamarin_term::vterm::var_term(a.clone()),
            tamarin_term::lterm::pub_term("tag"),
        );
        let subst = SapicSubst::from_list(vec![(x.clone(), image)]);
        let match_vars = BTreeSet::from([x.clone()]);

        let comb = ProcessCombinator::Let {
            left: tamarin_term::vterm::var_term(x.clone()),
            right: tamarin_term::lterm::pub_term("message"),
            match_vars: match_vars.clone(),
        };
        let ProcessCombinator::Let { match_vars, .. } =
            apply_comb(&|v| subst.image_of(v).cloned(), &comb)
        else {
            panic!("expected Let")
        };
        assert_eq!(match_vars, BTreeSet::from([a.clone()]));

        let action = SapicAction::Msr {
            prems: Vec::new(),
            acts: Vec::new(),
            concs: Vec::new(),
            rest: Vec::new(),
            match_vars: BTreeSet::from([x]),
        };
        let SapicAction::Msr { match_vars, .. } =
            apply_action(&|v| subst.image_of(v).cloned(), &action)
        else {
            panic!("expected MSR")
        };
        assert_eq!(match_vars, BTreeSet::from([a]));
    }
}
