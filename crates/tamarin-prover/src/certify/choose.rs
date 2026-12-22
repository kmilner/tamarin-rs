//! Plan: the evidence of a lemma (`Evidence`) and the tests from which
//! `plan` chooses it: whether a formula uses internal knowledge facts, the
//! formula shapes of direct proofs, and the evidence of a complete proof
//! (`completed`).
use super::{rule_bodies, Restrictions};
use crate::run::ClosedOutcome;
use std::collections::BTreeMap;
use std::path::PathBuf;
use tamarin_theory::theory::{Lemma, Theory};

pub(super) enum Evidence {
    Vacuous {
        refuted: bool,
    },
    NaturalProof(Vec<Vec<String>>),
    Proof {
        /// The lemma's proof record and the theory file it refers to.
        path: PathBuf,
        theory: PathBuf,
        deps: Vec<String>,
        induction: bool,
        kind: ProofKind,
    },
    Construction {
        rows: String,
        exists: bool,
    },
    Trace {
        execution: String,
        conclusion: String,
        kind: TraceKind,
    },
}

/// A closed search proves a universal statement. Its polarity and
/// whether it mentions internal actions are independent.
pub(super) struct ProofKind {
    pub(super) trace_reuse: bool,
    pub(super) annotated: bool,
    pub(super) refuted: bool,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum TraceKind {
    Witness,
    AnnotatedWitness,
    Attack,
}

/// An internal knowledge fact, `KU` or `KD`, however it was written.
pub(super) fn knowledge_tag(tag: &tamarin_theory::fact::FactTag) -> bool {
    use tamarin_theory::fact::FactTag;
    matches!(
        tag,
        FactTag::Ku | FactTag::Kd | FactTag::Proto(_, "KU" | "KD", _)
    )
}

pub(super) fn internal_knowledge(f: &tamarin_theory::formula::LNFormula) -> bool {
    tamarin_theory::formula::formula_facts(f)
        .iter()
        .any(|a| knowledge_tag(&a.tag))
}

/// Premise paths describe firing dependencies. Keep the constraints for
/// comparison hypotheses and arithmetic conclusions. Existential witnesses
/// have their own replay check below.
pub(super) fn comparison_constraints(f: &tamarin_theory::formula::LNFormula) -> bool {
    use tamarin_term::lterm::{sort_of_lnterm, LSort};
    use tamarin_theory::{
        atom::ProtoAtom::{EqE, Subterm},
        formula::{open_formula_prefix, Connective, LNFormula, ProtoFormula::*, Quantifier},
        guarded::bterm_to_lterm,
    };
    fn visit(f: &LNFormula, guard: bool) -> bool {
        match f {
            Atom(EqE(a, b) | Subterm(a, b)) => {
                // All enclosing binders have been opened.
                guard
                    || [a, b]
                        .into_iter()
                        .any(|t| sort_of_lnterm(&bterm_to_lterm(t)) == LSort::Nat)
            }
            Atom(_) | Tf(_) | Qua(Quantifier::Ex, ..) => false,
            Qua(Quantifier::All, ..) => {
                let mut fresh = tamarin_utils::fresh::PreciseFreshState::nothing_used();
                let (_, _, body) = open_formula_prefix(f, &mut fresh);
                visit(&body, guard)
            }
            Not(p) => visit(p, true),
            Conn(c, p, q) => {
                visit(p, guard || matches!(c, Connective::Imp | Connective::Iff))
                    || visit(q, guard || *c == Connective::Iff)
            }
        }
    }
    visit(f, false)
}

/// Premise paths check witnesses at a single firing. A witness can
/// instead come from a reusable lemma, or a proof can require two
/// simultaneous time bindings. Keep the proof log in those cases.
pub(super) fn nonlocal_witness(f: &tamarin_theory::formula::LNFormula, reuse: bool) -> bool {
    use tamarin_term::lterm::LSort;
    use tamarin_theory::formula::{LNFormula, ProtoFormula::*, Quantifier::Ex};
    fn visit(f: &LNFormula, reuse: bool, time: bool) -> bool {
        match f {
            Qua(Ex, (_, sort), p) => {
                let node = *sort == LSort::Node;
                reuse || (time && node) || visit(p, reuse, time || node)
            }
            Qua(_, _, p) | Not(p) => visit(p, reuse, time),
            Conn(_, p, q) => visit(p, reuse, time) || visit(q, reuse, time),
            Atom(_) | Tf(_) => false,
        }
    }
    visit(f, reuse, false)
}

/// Propose the stronger trace statement only for guards with a candidate
/// blocker of the shape checked by Lean's Theory.blockedBy.
pub(super) fn restrictions(theory: &Theory) -> Restrictions {
    use tamarin_theory::{
        atom::ProtoAtom::Action,
        fact::fact_tag_name,
        formula::{Connective::Imp, LNFormula, ProtoFormula::*, Quantifier::All},
    };
    fn blocks(theory: &Theory, p: &LNFormula, q: &LNFormula) -> bool {
        match (p, q) {
            (Qua(All, x, p), Qua(All, y, q)) if x == y => blocks(theory, p, q),
            (Conn(Imp, a, _), Conn(Imp, c, b)) if a == c => {
                let (Atom(Action(i, f)), Atom(Action(j, g))) = (&**a, &**b) else {
                    return false;
                };
                let (x, y) = (fact_tag_name(&f.tag), fact_tag_name(&g.tag));
                i == j
                    && x != y
                    && !theory.rules().any(|entry| {
                        rule_bodies(entry).any(|r| {
                            let emits = |name: &str| {
                                r.actions.iter().any(|a| fact_tag_name(&a.tag) == name)
                            };
                            emits(&x) && emits(&y)
                        })
                    })
            }
            _ => false,
        }
    }
    let mut scope = Restrictions::Ordinary;
    for r in theory
        .restrictions()
        .filter(|r| internal_knowledge(&r.formula))
    {
        if !theory
            .restrictions()
            .any(|q| !internal_knowledge(&q.formula) && blocks(theory, &r.formula, &q.formula))
        {
            return Restrictions::Graph;
        }
        scope = Restrictions::Redundant;
    }
    scope
}

// Mirror Annotated.witnessPattern. Open the existential prefix so that
// occurrences of its timepoints remain comparable under nested binders.
pub(super) fn knowledge_witness(f: &tamarin_theory::formula::LNFormula) -> bool {
    use tamarin_term::lterm::LVar;
    use tamarin_term::{lterm::BVar, lterm::LSort, vterm::var_term};
    use tamarin_theory::{
        atom::ProtoAtom,
        fact::FactTag,
        formula::{
            formula_frees, open_formula_prefix, Connective, LNFormula, ProtoFormula, Quantifier,
        },
    };
    fn movable(f: &LNFormula, i: &LVar) -> bool {
        let independent = |p: &LNFormula| !internal_knowledge(p) && !formula_frees(p).contains(i);
        match f {
            ProtoFormula::Qua(Quantifier::Ex, _, p) => movable(p, i),
            ProtoFormula::Conn(Connective::And, p, q) => {
                (movable(p, i) && independent(q)) || (movable(q, i) && independent(p))
            }
            ProtoFormula::Atom(ProtoAtom::Action(time, a)) => {
                a.tag == FactTag::Ku && a.arity() == 1 && *time == var_term(BVar::Free(*i))
            }
            _ => false,
        }
    }
    if !matches!(f, ProtoFormula::Qua(Quantifier::Ex, ..)) {
        return false;
    }
    let mut fresh = tamarin_utils::fresh::PreciseFreshState::nothing_used();
    let (vars, _, body) = open_formula_prefix(f, &mut fresh);
    vars.iter()
        .any(|i| i.sort == LSort::Node && movable(&body, i))
}

// A guard may mention an action that no protocol rule can emit under
// the active preprocessor settings. This is just a hint for a direct
// proof. Lean checks absence against the actual protocol AND deduction
// rules and proves the original formula without a rewrite assumption.
pub(super) fn impossible_guard(
    theory: &Theory,
    formula: &tamarin_theory::formula::LNFormula,
    exists: bool,
) -> bool {
    use tamarin_theory::{
        atom::ProtoAtom,
        fact::FactTag,
        formula::{Connective, ProtoFormula, Quantifier},
    };
    match (exists, formula) {
        (false, ProtoFormula::Qua(Quantifier::All, _, p))
        | (true, ProtoFormula::Qua(Quantifier::Ex, _, p)) => impossible_guard(theory, p, exists),
        (false, ProtoFormula::Conn(Connective::Imp, p, _)) => impossible_guard(theory, p, true),
        (true, ProtoFormula::Conn(Connective::And, p, q)) => {
            impossible_guard(theory, p, true) || impossible_guard(theory, q, true)
        }
        (true, ProtoFormula::Atom(ProtoAtom::Action(_, a))) => {
            let FactTag::Proto(_, name, _) = a.tag else {
                return false;
            };
            !matches!(name, "K" | "In" | "Out" | "Fr" | "KU" | "KD")
                && !theory.rules().any(|rule| {
                    rule_bodies(rule)
                        .flat_map(|r| &r.actions)
                        .any(|f| matches!(f.tag, FactTag::Proto(_, other, _) if name == other))
                })
        }
        _ => false,
    }
}

/// A completed search excludes every matching execution. The quantifier
/// decides whether that proves the claim or rules out an existential.
pub(super) fn completed(
    theory: &Theory,
    closed: &ClosedOutcome,
    selected: &BTreeMap<String, Vec<String>>,
    lemma: &Lemma,
    restrictions: Restrictions,
    vacuous: bool,
    reuse: bool,
) -> Result<Evidence, String> {
    let name = &lemma.name;
    let exists = lemma.trace_quantifier == tamarin_theory::theory::TraceQuantifier::ExistsTrace;
    if vacuous {
        eprintln!(
            "note: {name}: no active rule emits an action that its guard requires; proposing a vacuity proof"
        );
        return Ok(Evidence::Vacuous { refuted: exists });
    }
    let annotated = restrictions == Restrictions::Graph || internal_knowledge(&lemma.formula);
    let direct = !annotated && restrictions == Restrictions::Ordinary;
    let export = closed
        .exports
        .get(name)
        .ok_or("its proof could not be exported (see the warning above)")?;
    use tamarin_theory::constraint::solver::cert::CertificateSummary;
    let (file, induction, trace_reuse) = match &export.summary {
        CertificateSummary::Proof {
            numeric: Some(ev), ..
        } if !exists && (!reuse || !ev.source_free) => {
            return Ok(Evidence::NaturalProof(ev.paths.clone()));
        }
        CertificateSummary::Natural(paths) => {
            if !theory.signature.enable_nat || !direct || exists {
                return Err("natural-number replay requires an ordinary all-traces claim".into());
            }
            return Ok(Evidence::NaturalProof(paths.clone()));
        }
        CertificateSummary::Outside { reasons } => {
            return Err(format!(
                "its proof is outside the checker's fragment: {reasons}"
            ));
        }
        CertificateSummary::Proof {
            theory_file,
            induction,
            numeric,
        } => (theory_file, *induction, numeric.is_some()),
    };
    Ok(Evidence::Proof {
        path: export.path.clone(),
        theory: export.path.with_file_name(file),
        induction,
        deps: selected[name].clone(),
        kind: ProofKind {
            trace_reuse,
            annotated,
            refuted: exists,
        },
    })
}

/// The graph evaluator ranges over trace times and compares ground terms.
pub(super) fn ground_actions(f: &tamarin_theory::formula::LNFormula) -> bool {
    use tamarin_term::lterm::LSort;
    use tamarin_theory::{atom::ProtoAtom, formula::ProtoFormula::*};
    match f {
        Qua(_, (_, LSort::Node), p) | Not(p) => ground_actions(p),
        Conn(_, p, q) => ground_actions(p) && ground_actions(q),
        Qua(..) | Atom(ProtoAtom::Subterm(..) | ProtoAtom::Last(_) | ProtoAtom::Syntactic(_)) => {
            false
        }
        _ => true,
    }
}
