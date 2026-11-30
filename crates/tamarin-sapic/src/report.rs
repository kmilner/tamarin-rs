// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of `Sapic.Report` (`lib/sapic/src/Sapic/Report.hs`) — the
//! `locations-report` (`builtins: locations-report`) translation, gated on
//! `_transReport` (`OpenTheory` option set from the `locations-report` builtin).
//!
//! Two passes, both run only when `_transReport` is set:
//!
//!   1. `translateTermsReport` (Report.hs): `reportMapTerms subst
//!      Nothing` — propagate the per-process `@location` annotation down the
//!      tree and, where a `Just loc` is in scope, rewrite every `report(t)`
//!      term to `rep(subst loc t, loc)` (`subst`, Report.hs). This also
//!      reaches condition and embedded-MSR formulas, matching upstream #922.
//!
//!   2. `reportInit` (Report.hs): prepend the fixed `ReportRule`
//!         [ In( <x, loc> ) ] --[ <Report(x,loc) predicate restriction> ]->
//!         [ Out( rep(x, loc) ) ]
//!      to the initial rules.  Its embedded restriction is the syntactic
//!      predicate atom `Pred (Report x loc)`, which `liftedAddProtoRule`
//!      (`apply.rs`) binds to the user-defined `Report` predicate, producing
//!      the `Restr_ReportRule_1` restriction and the `Restr_ReportRule_1(...)`
//!      action.
//!
//! `x` and `loc` are HS `LVar s LSortMsg 0` (Report.hs).

use std::collections::BTreeSet;

use tamarin_term::lterm::{lift_free, BVar, LNTerm, LSort, LVar, Name};
use tamarin_term::vterm::{var_term, VTerm};

use tamarin_theory::atom::{map_atom, ProtoAtom, SyntacticSugar};
use tamarin_theory::fact::{Fact, FactTag, Multiplicity};
use tamarin_theory::formula::{map_atoms, ProtoFormula};
use tamarin_theory::sapic::{
    map_terms_action, map_terms_comb, Process, SapicAction, SapicFormula, SapicLVar, SapicTerm,
};

use crate::annotation::ProcessAnnotation;
use crate::facts::{AnnotatedRule, RulePosition, SpecialPosition, TransFact};

type AnnProc = Process<ProcessAnnotation<LVar>, SapicLVar>;

/// `reportInit` (Report.hs): prepend the `ReportRule` to the initial
/// rules.  `init_tx` is threaded unchanged.
///
///   reportrule = AnnotatedRule (Just "ReportRule") anP (Right NoPosition)
///                  [In $ fAppPair (varTerm x, varTerm loc)]   -- prem
///                  []                                          -- acts
///                  [Out $ fAppNoEq repSym [varTerm x, varTerm loc]]  -- concl
///                  [Ato protFact]                              -- restr
///                  0
///   protFact = Syntactic . Pred $ protoFact Linear "Report" [varTerm x, varTerm loc]
pub(crate) fn report_init(
    an_proc: &AnnProc,
    init_rules: Vec<AnnotatedRule<ProcessAnnotation<LVar>>>,
    init_tx: BTreeSet<LVar>,
) -> (Vec<AnnotatedRule<ProcessAnnotation<LVar>>>, BTreeSet<LVar>) {
    // `x`, `loc` :: LVar _ LSortMsg 0.
    let x = LVar::new("x", LSort::Msg, 0);
    let loc = LVar::new("loc", LSort::Msg, 0);
    let xt: LNTerm = var_term(x);
    let loct: LNTerm = var_term(loc);

    // prem: In( <x, loc> )
    let prem = TransFact::In(tamarin_term::builtin::pair(xt.clone(), loct.clone()));
    // concl: Out( rep(x, loc) )  (rep = private constructor)
    let rep = tamarin_term::term::f_app_no_eq(tamarin_term::builtin::rep_sym(), vec![xt, loct]);
    let concl = TransFact::Out(rep);

    // restr: `Syntactic . Pred $ protoFact Linear "Report" [varTerm (Free x),
    // varTerm (Free loc)]` (Report.hs).  The `_restrict` expansion
    // (`apply.rs`) binds it to the user `Report` predicate.
    let report_pred = ProtoFormula::Atom(ProtoAtom::Syntactic(SyntacticSugar::Pred(Fact::new(
        FactTag::Proto(Multiplicity::Linear, "Report", 2),
        vec![var_term(BVar::Free(x)), var_term(BVar::Free(loc))],
    ))));

    let report_rule = AnnotatedRule {
        process_name: Some("ReportRule".to_string()),
        process: an_proc.clone(),
        position: RulePosition::Special(SpecialPosition::NoPosition),
        prems: vec![prem],
        acts: vec![],
        concs: vec![concl],
        restr: vec![report_pred],
        index: 0,
        matches_destructor_equation: false,
    };

    // `reportrule : initrules` — prepend.
    let mut out = Vec::with_capacity(init_rules.len() + 1);
    out.push(report_rule);
    out.extend(init_rules);
    (out, init_tx)
}

// =============================================================================
// translateTermsReport (Report.hs)
// =============================================================================

/// `translateTermsReport = reportMapTerms subst Nothing` (Report.hs):
/// walk the process, threading the in-scope `@location` annotation down via
/// `opt_loc`, and rewrite `report(t)` terms in actions / combinators to
/// `rep(subst loc t, loc)` wherever a `Just loc` is in scope.
pub(crate) fn translate_terms_report(p: AnnProc) -> AnnProc {
    report_map_terms(None, p)
}

/// `opt_loc loc ann` (Report.hs): the location at this node — the node's
/// own parsed `location` if set, otherwise the inherited `loc`.
fn opt_loc(loc: &Option<SapicTerm>, ann: &ProcessAnnotation<LVar>) -> Option<SapicTerm> {
    match &ann.parsing_ann.location {
        Some(x) => Some(x.clone()),
        None => loc.clone(),
    }
}

/// `reportMapTerms loc` (Report.hs).
fn report_map_terms(loc: Option<SapicTerm>, p: AnnProc) -> AnnProc {
    match p {
        Process::Null(ann) => Process::Null(ann),
        Process::Action(ac, ann, body) => {
            let here = opt_loc(&loc, &ann);
            // Report.hs leaves process-call arguments as written.
            let ac2 = match &here {
                Some(loc) if !matches!(ac, SapicAction::ProcessCall(..)) => map_terms_action(
                    |t| subst_at(loc, t),
                    |f| subst_formula(loc, f),
                    Clone::clone,
                    &ac,
                ),
                _ => ac,
            };
            Process::Action(ac2, ann, Box::new(report_map_terms(here, *body)))
        }
        Process::Comb(c, ann, l, r) => {
            let here = opt_loc(&loc, &ann);
            let c2 = match &here {
                Some(loc) => map_terms_comb(
                    |t| subst_at(loc, t),
                    |f| subst_formula(loc, f),
                    Clone::clone,
                    &c,
                ),
                None => c,
            };
            Process::Comb(
                c2,
                ann,
                Box::new(report_map_terms(here.clone(), *l)),
                Box::new(report_map_terms(here, *r)),
            )
        }
    }
}

/// Upstream #922's `substFormula`: lift the location's free variables into
/// the formula term representation, then rewrite every atom term.
fn subst_formula(loc: &SapicTerm, formula: &SapicFormula) -> SapicFormula {
    let formula_loc = lift_free(loc);
    map_atoms(formula.clone(), &mut |_, atom| {
        map_atom(atom, &mut |term| subst_at(&formula_loc, term))
    })
}

/// The `subst (Just loc)` arm (Report.hs).
fn subst_at<V: Clone + Ord>(loc: &VTerm<Name, V>, t: &VTerm<Name, V>) -> VTerm<Name, V> {
    use tamarin_term::function_symbols::FunSym;
    match t {
        // `Lit _ -> t`.
        VTerm::Lit(_) => t.clone(),
        // Upstream #922 makes only the actual report symbol special; another
        // unary application falls through to generic recursion.
        VTerm::App(FunSym::NoEq(s), args) if args.len() == 1 && s.name == b"report" => {
            tamarin_term::term::f_app_no_eq(
                tamarin_term::builtin::rep_sym(),
                vec![subst_at(loc, &args[0]), loc.clone()],
            )
        }
        // `FApp k as -> fApp k (map (subst loc) as)`: use smart constructors
        // so rewriting below an AC symbol leaves its arguments normalised.
        VTerm::App(sym, args) => {
            let new_args = args.iter().map(|a| subst_at(loc, a)).collect();
            tamarin_term::term::f_app(*sym, new_args)
        }
    }
}
