//! Plan: the evidence of a lemma (`Evidence`) and the tests from which
//! `plan` chooses it: whether a formula uses internal knowledge facts, the
//! formula shapes of direct proofs, and the evidence of a complete proof
//! (`completed`).
use super::rule_bodies;
use crate::run::ClosedOutcome;
use std::collections::BTreeMap;
use std::path::PathBuf;
use tamarin_theory::constraint::solver::search::ProofStatus;
use tamarin_theory::theory::{Lemma, Theory};

pub(super) enum Evidence {
    Vacuous {
        refuted: bool,
    },
    NaturalOrder,
    ActionOrigin,
    Freshness {
        refuted: bool,
    },
    Proof {
        /// The lemma's proof record and the theory file it refers to.
        path: PathBuf,
        theory: PathBuf,
        deps: Vec<String>,
        induction: bool,
        kind: ProofKind,
    },
    Trace {
        code: String,
        kind: TraceKind,
    },
}

#[derive(PartialEq)]
pub(super) enum ProofKind {
    Holds,
    NoTrace,
    Graph,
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

// The shapes for which an action-origin proof is proposed: a single
// action at an existential time, or two actions on the same message at
// two existential times. The shape is necessary, not sufficient: the
// Lean tactic `certify_origin_no_trace` closes only a lemma that names a
// public constant other than the one the rule emits, or whose natural-
// number order restriction is contradictory. For another lemma of this
// shape the export succeeds and Lean rejects the module.
fn origin_pattern(f: &tamarin_theory::formula::LNFormula) -> bool {
    use tamarin_term::lterm::LSort;
    use tamarin_theory::{
        atom::ProtoAtom::Action,
        formula::{Connective::And, ProtoFormula::*, Quantifier::Ex},
    };
    match f {
        Qua(Ex, (_, LSort::Node), p) => matches!(**p, Atom(Action(..))),
        Qua(Ex, (_, LSort::Msg), p) => {
            let Qua(Ex, (_, LSort::Node), q) = &**p else {
                return false;
            };
            let Qua(Ex, (_, LSort::Node), body) = &**q else {
                return false;
            };
            let Conn(And, a, b) = &**body else {
                return false;
            };
            let (Atom(Action(_, x)), Atom(Action(_, y))) = (&**a, &**b) else {
                return false;
            };
            x.arity() == 1 && x.terms() == y.terms()
        }
        _ => false,
    }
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

/// Why a lemma with this proof status has no evidence.
pub(super) fn status_reason(status: ProofStatus) -> &'static str {
    match status {
        ProofStatus::Undetermined => "it has no proof",
        ProofStatus::Incomplete => "the proof search stopped before a verdict (incomplete)",
        ProofStatus::Unfinishable => {
            "Tamarin could not finish the analysis (unfinishable) and no independent Lean proof applies"
        }
        ProofStatus::Invalidated => "its proof was invalidated",
        ProofStatus::Complete | ProofStatus::TraceFound => "its evidence is not supported",
    }
}

/// A completed search excludes every matching execution. The quantifier
/// decides whether that proves the claim or rules out an existential.
pub(super) fn completed(
    theory: &Theory,
    closed: &ClosedOutcome,
    selected: &BTreeMap<String, Vec<String>>,
    lemma: &Lemma,
    redundant_ku: bool,
    vacuous: bool,
) -> Result<Evidence, String> {
    let name = &lemma.name;
    let exists = lemma.trace_quantifier == tamarin_theory::theory::TraceQuantifier::ExistsTrace;
    if vacuous {
        eprintln!(
            "note: {name}: no active rule emits an action that its guard requires; proposing a vacuity proof"
        );
        return Ok(Evidence::Vacuous { refuted: exists });
    }
    let annotated = internal_knowledge(&lemma.formula);
    if exists && annotated {
        return Err(
            "Lean states the absence of its traces only with internal knowledge annotations, which an exists-trace lemma does not have".into(),
        );
    }
    let direct = !annotated && !redundant_ku;
    if exists && direct && theory.signature.enable_nat {
        if !origin_pattern(&lemma.formula) {
            return Err("no supported natural-number action-origin proof".into());
        }
        return Ok(Evidence::ActionOrigin);
    }

    let export = closed
        .exports
        .get(name)
        .ok_or("its proof could not be exported (see the warning above)")?;
    let h = &export.header;
    if h["fragment"] == false && h["forced"] != true {
        if direct
            && !exists
            && h["reasons"]
                .as_array()
                .is_some_and(|rs| rs.iter().any(|r| r == "variable of sort nat"))
        {
            return Ok(Evidence::NaturalOrder);
        }
        return Err(format!(
            "its proof is outside the checker's fragment: {}",
            h["reasons"]
        ));
    }
    if theory.signature.enable_nat {
        return Err("a proof log does not support the natural-numbers signature".into());
    }
    Ok(Evidence::Proof {
        path: export.path.clone(),
        theory: export
            .theory_file()
            .ok_or("its proof record names no theory file")?,
        induction: h["proof"]["method"] == "induction",
        deps: selected[name].clone(),
        kind: if annotated {
            ProofKind::Graph
        } else if exists {
            ProofKind::NoTrace
        } else {
            ProofKind::Holds
        },
    })
}
