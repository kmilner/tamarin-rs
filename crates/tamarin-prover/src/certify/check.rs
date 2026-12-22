//! Request checks, in the order the run meets the inputs: the command
//! line, the options, the parsed input, then (from `prepare`) the closed
//! theory and its lemmas.
use super::choose::knowledge_tag;
use super::rule_bodies;
use crate::Args;
use tamarin_theory::theory::Theory;

/// Check the command line of `--cert`: one input theory in batch mode and
/// exact lemma names. The caller reports the message as a usage error.
pub(crate) fn check_command_line<'a>(
    subcommand: bool,
    inputs: usize,
    mut lemmas: impl Iterator<Item = &'a String>,
) -> Result<(), &'static str> {
    if subcommand || inputs != 1 {
        return Err("--cert requires exactly one input theory in batch mode");
    }
    if lemmas.any(|s| s.ends_with('*')) {
        return Err("--cert accepts exact lemma names or the whole theory");
    }
    Ok(())
}

/// The Lean DSL splits flag lists on commas and spaces. Never serialize one
/// Rust flag as several different Lean flags.
pub(crate) fn check_request(args: &Args) -> Result<(), String> {
    if args
        .defines
        .iter()
        .any(|f| f.contains([',', ' ']) || f.contains(char::is_control))
    {
        return Err("--cert needs a separate -D=NAME for each flag (no spaces, commas or control characters)".into());
    }
    Ok(())
}

/// Translated obligations have different names and statements from the
/// input. The Lean DSL currently reads multiset rewriting only.
pub(crate) fn check_parsed(parsed: &tamarin_parser::Theory) -> Result<(), String> {
    use tamarin_parser::TheoryItem::*;
    if parsed.items.iter().any(|i| {
        matches!(
            i,
            EquivLemma(_, _)
                | DiffEquivLemma(_)
                | DiffLemma(_)
                | TopLevelProcess(_)
                | ProcessDef(_)
        )
    }) {
        return Err("--cert requires a multiset rewriting theory with trace lemmas".into());
    }
    Ok(())
}

// KD and last have no declaration in the semantics DSL. Check only
// requested lemmas and their dependencies, but always check restrictions.
pub(super) fn check_formula(
    f: &tamarin_theory::formula::LNFormula,
    kind: &str,
    name: &str,
) -> Result<(), String> {
    use tamarin_theory::{atom::ProtoAtom, fact::FactTag, formula};
    let mut unsupported = None;
    formula::for_each_formula_atom(f, &mut |a| match a {
        ProtoAtom::Last(_) => unsupported = Some("last"),
        ProtoAtom::Action(_, a) if matches!(a.tag, FactTag::Kd | FactTag::Proto(_, "KD", _)) => {
            unsupported = Some("KD")
        }
        _ => (),
    });
    if let Some(atom) = unsupported {
        return Err(format!("Lean cannot translate {atom} in {kind} {name}"));
    }
    Ok(())
}

pub(super) fn check_model(theory: &Theory) -> Result<(), String> {
    // --prove selects claims, but the DSL reads the whole theory. It omits
    // unsupported formulas and gives KU lemmas only a data declaration.
    // Rules have their own disambiguation policy.
    let restrictions: std::collections::BTreeSet<_> =
        theory.restrictions().map(|r| r.name.as_str()).collect();
    for lemma in theory.lemmas() {
        let name = lemma.name.as_str();
        let reserved = matches!(name, "deep" | "sig");
        if !(reserved || restrictions.contains(name))
            || check_formula(&lemma.formula, "lemma", name).is_err()
        {
            continue;
        }
        if reserved && !super::choose::internal_knowledge(&lemma.formula) {
            return Err(format!(
                "--cert: lemma {name} conflicts with the Lean theory declaration {}.{name}",
                theory.name
            ));
        }
        if restrictions.contains(name) {
            return Err(format!(
                "--cert: lemma {name} and restriction {name} both declare {}.{name}.deep in Lean",
                theory.name
            ));
        }
    }
    for r in theory.restrictions() {
        check_formula(&r.formula, "restriction", &r.name)?;
    }
    for entry in theory.rules() {
        for r in rule_bodies(entry) {
            if r.premises
                .iter()
                .chain(&r.conclusions)
                .chain(&r.actions)
                .any(|f| knowledge_tag(&f.tag))
            {
                return Err(
                    "Lean cannot translate internal KU or KD facts in protocol rules".into(),
                );
            }
        }
    }
    Ok(())
}
