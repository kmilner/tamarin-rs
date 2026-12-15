//! `--cert OUT.lean`: produce a Lean module from one ordinary search. Lean
//! independently checks the embedded theory and each exported proof or
//! concrete execution.  This is the assembly half; the recording half, which
//! replays a found proof and writes its proof record, is
//! `tamarin_theory::constraint::solver::cert`.  The layout of the module is
//! described in `docs/certificate-lean-module.md`.
//!
//! # Stages, in the order a run meets them
//!
//! 1. Request checks (`check`): [`check_command_line`] (from `cli.rs`
//!    `parse_args`), [`check_request`] (from `run.rs` `run`) and
//!    [`check_parsed`] (from `run.rs` `run_batch`, before the theory is
//!    closed).
//! 2. Prepare: [`prepare`] (from `run_batch`, after the theory is closed and
//!    before the search) checks the destination and the model, embeds the
//!    model and fixes the targets: the selected lemmas and their transitive
//!    proof dependencies.  An unsupported input fails here, without a search.
//! 3. The search: `run.rs` `prove_theory` proves the targets.  For each
//!    complete proof the recording half writes a proof record to the scratch
//!    directory of [`Prepared`]; a found trace is kept as a solved system.
//! 4. Plan: `plan` chooses the evidence of each claim (`Claim`, with an
//!    `Evidence` from `choose`) from the search's verdicts, records and
//!    traces, and the theory-wide options of the module (`Plan`).
//! 5. Assemble: `Plan::assemble` streams the module from the plan.
//! 6. Publish: [`publish`] (from `run_batch`, after the search) runs 4 and 5
//!    into a temporary file, replaces the destination with it and prints
//!    the Lean declarations.
//!
//! # Submodules
//!
//! - `check`: (request checks, prepare) whether the request, the input and
//!   the selected lemmas can be certified.
//! - `model`: (prepare) embeds the input text with its flags and active
//!   includes.
//! - `accountability`: (prepare, plan) embeds the translated trace model of
//!   an accountability theory and names the obligation a lemma comes from.
//! - `renames`: (plan) the renaming of user functions that clash with a
//!   builtin's name, as the Lean DSL plans it.
//! - `choose`: (plan) the `Evidence` type and the tests from which `plan`
//!   chooses it, including the evidence of a complete proof.
//! - `trace`: (plan) the Lean replay block of a found trace.
//! - `lean`: Lean names and text shared by the plan and the assembly.
//! - `assemble`: (assemble) the module from the header to the public
//!   theorems, with `assemble/evidence` (the theory-wide evidence block) and
//!   `assemble/proofs` (the proof logs and their single checked batch).
use crate::run::ClosedOutcome;
use crate::Args;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use tamarin_server::theory_loader::lemma_matches;
use tamarin_theory::constraint::solver::search::ProofStatus;
use tamarin_theory::constraint::system::SourceKind;
use tamarin_theory::theory::Theory;

mod accountability;
mod assemble;
mod check;
mod choose;
mod lean;
mod model;
mod renames;
mod trace;

pub(crate) use check::{check_command_line, check_parsed, check_request};
use check::{check_formula, check_model};
use choose::{
    completed, impossible_guard, internal_knowledge, knowledge_witness, status_reason, Evidence,
    ProofKind, TraceKind,
};

const AUTO: &str = "AUTO_typing";
/// Prove that a lemma belongs to the embedded theory's lemma list.
const MEMBER: &str = "(by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))";

struct Plan {
    ns: String,
    model: String,
    claims: Vec<Claim>,
    /// Holds the proof records until the module has been written.
    _scratch: tempfile::TempDir,
    renames: BTreeMap<String, String>,
    source_formula: Option<String>,
    labelled: bool,
    family: Family,
    native_variants: bool,
    bilinear: bool,
    redundant_ku: bool,
}

#[derive(PartialEq, Clone, Copy)]
enum Family {
    Fragment,
    Ac,
    Dh,
}

struct Claim {
    name: String,
    ident: String,
    via: Evidence,
    /// The accountability lemma whose translation generated this lemma.
    obligation: Option<String>,
    /// The auto-sources lemma, stated in the generated sources theory.
    generated: bool,
    verdict: Verdict,
}

/// The public declaration that states a claim.
#[derive(Clone, Copy, PartialEq)]
enum Verdict {
    /// `«T».«L».certified`: the lemma holds.
    Certified,
    /// `«T».«L».attack`: a trace refutes an all-traces lemma.
    Attack,
    /// `«T».«L».noTrace`: no trace satisfies an exists-trace lemma.
    NoTrace,
    /// `«T».Certified.«L».annotated`: a statement on annotated normal graphs.
    Annotated,
    /// `«T».Certified.«L».no`: the generated source lemma, which supports
    /// the other proofs on the labelled rules.
    Source,
}

impl Claim {
    fn verdict(via: &Evidence, generated: bool) -> Verdict {
        match via {
            Evidence::Proof { .. } if generated => Verdict::Source,
            Evidence::Proof {
                kind: ProofKind::Graph,
                ..
            }
            | Evidence::Trace {
                kind: TraceKind::AnnotatedWitness,
                ..
            } => Verdict::Annotated,
            Evidence::Trace {
                kind: TraceKind::Attack,
                ..
            } => Verdict::Attack,
            Evidence::Proof {
                kind: ProofKind::NoTrace,
                ..
            }
            | Evidence::ActionOrigin
            | Evidence::Vacuous { refuted: true }
            | Evidence::Freshness { refuted: true } => Verdict::NoTrace,
            _ => Verdict::Certified,
        }
    }

    /// The Lean name of the declaration that states the claim.
    fn public_decl(&self, names: lean::Names) -> String {
        let (ns, ident) = (names.theory(), &self.ident);
        let evidence = names.certified_lemma(ident);
        match self.verdict {
            Verdict::Certified => format!("{ns}.{ident}.certified"),
            Verdict::Attack => format!("{ns}.{ident}.attack"),
            Verdict::NoTrace => format!("{ns}.{ident}.noTrace"),
            Verdict::Annotated => format!("{evidence}.annotated"),
            Verdict::Source => format!("{evidence}.no"),
        }
    }

    /// The embedded lemma that the claim is about.
    fn target(&self, names: lean::Names) -> String {
        if self.generated {
            let sources = format!("{}.GeneratedSources.{AUTO}.deep", names.certified());
            lean::root(&sources)
        } else {
            format!("{}.deep", names.item(&self.ident))
        }
    }
}

// Lean permits quoted components even for keywords and numeric names. The
// spthy grammar excludes guillemets and newlines from identifiers.
fn lean_ident(s: &str) -> String {
    format!("«{s}»")
}

/// A Lean string literal. Lean accepts any character between the quotes
/// except `"` and `\`; escape those and control characters other than
/// newline and tab with the escapes Lean reads (`\\`, `\"`, `\xHH`).
/// Rust's `{:?}` is not a substitute: it prints `\0` and `\u{..}`.
fn lean_string(s: &str) -> String {
    use std::fmt::Write;
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\\' | '"' => {
                out.push('\\');
                out.push(c);
            }
            '\n' | '\t' => out.push(c),
            '\0'..='\x1f' | '\x7f' => write!(out, "\\x{:02x}", c as u32).unwrap(),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

fn assumptions(theory: &Theory) -> BTreeMap<String, Vec<String>> {
    let lemmas = theory.lemmas().collect::<Vec<_>>();
    lemmas
        .iter()
        .enumerate()
        .map(|(i, l)| {
            let refined = l.source_kind() == SourceKind::RefinedSources;
            let deps = lemmas
                .iter()
                .enumerate()
                .filter(|(j, d)| {
                    (refined && d.is_source_assumption()) || (*j < i && l.can_reuse(d))
                })
                .map(|(_, d)| d.name.clone())
                .collect();
            (l.name.clone(), deps)
        })
        .collect()
}

/// Include the transitive proof dependencies without reordering the search.
fn targets(theory: &Theory, filter: &[String]) -> Result<BTreeMap<String, Vec<String>>, String> {
    let mut deps = assumptions(theory);
    for name in filter.iter().filter(|f| !f.is_empty()) {
        if !deps.contains_key(name) {
            return Err(format!("unknown lemma {name} selected for --cert"));
        }
    }
    let mut todo = deps
        .keys()
        .filter(|n| lemma_matches(filter, n))
        .cloned()
        .collect::<Vec<_>>();
    if todo.is_empty() {
        return Err("no lemma is selected for certification".into());
    }
    let mut names = BTreeSet::new();
    while let Some(name) = todo.pop() {
        if names.insert(name.clone()) {
            todo.extend(deps[&name].iter().cloned());
        }
    }
    deps.retain(|key, _| names.contains(key));
    for l in theory.lemmas().filter(|l| deps.contains_key(&l.name)) {
        check_formula(&l.formula, "lemma", &l.name)?;
    }
    Ok(deps)
}

/// A rule declaration and its explicit `variants (modulo AC)` members.
fn rule_bodies(
    r: &tamarin_theory::theory::OpenProtoRule,
) -> impl Iterator<Item = &tamarin_theory::rule::ProtoRuleE> {
    std::iter::once(&r.rule).chain(&r.rule_ac)
}

/// What the module needs from the input alone. Preparing it before the
/// search makes an unsupported input fail without a proof search.
pub(super) struct Prepared {
    /// Where the module goes.
    dest: std::path::PathBuf,
    /// The Lean names of user functions ([`renames::renames`]).
    renames: BTreeMap<String, String>,
    model: String,
    redundant_ku: bool,
    /// The selected lemmas and their transitive proof dependencies, each
    /// with the lemmas its proof may use.
    pub(super) targets: BTreeMap<String, Vec<String>>,
    /// Proof records are written here during the search. Scratch files keep
    /// the peak memory bounded by the largest proof.
    scratch: tempfile::TempDir,
}

impl Prepared {
    pub(super) fn scratch(&self) -> &Path {
        self.scratch.path()
    }
}

/// Check the destination, the model and the selected lemmas, and embed the
/// model.
pub(super) fn prepare(
    dest: &str,
    src: &str,
    args: &Args,
    theory: &Theory,
    includes: &[tamarin_parser::IncludedFile],
    source_theory: Option<&Theory>,
) -> Result<Prepared, String> {
    if let Ok(path) = Path::new(dest).canonicalize() {
        let root = Path::new(&args.in_files[0]);
        let dir = root.parent().unwrap_or(Path::new("."));
        let mut inputs =
            std::iter::once(root.to_owned()).chain(includes.iter().map(|f| dir.join(&f.path)));
        if inputs.any(|f| f.canonicalize().is_ok_and(|p| p == path)) {
            return Err("--cert cannot overwrite an input file".into());
        }
    }
    let input = source_theory.unwrap_or(theory);
    let sig = &theory.signature;
    if sig.enable_xor || !sig.st_ac_fun_syms.is_empty() {
        return Err("--cert does not support XOR or user-defined AC operators".into());
    }
    check_model(input)?;
    let mut flags = args.defines.iter().map(String::as_str).collect::<Vec<_>>();
    if args.quit_on_warning {
        flags.push("quit-on-warning");
    }
    let redundant_ku = theory
        .restrictions()
        .any(|r| internal_knowledge(&r.formula));
    let model = accountability::embed(input, src, &flags, includes, redundant_ku)?;
    Ok(Prepared {
        dest: dest.into(),
        renames: renames::renames(theory, src),
        model,
        redundant_ku,
        targets: targets(theory, &args.lemma_names)?,
        scratch: tempfile::tempdir()
            .map_err(|e| format!("cannot create a scratch directory for --cert: {e}"))?,
    })
}

/// Keep the destination untouched until the complete module has been written.
pub(super) fn publish(
    prepared: Prepared,
    theory: &Theory,
    closed: &ClosedOutcome,
    source_theory: Option<&Theory>,
) -> Result<(), String> {
    let dest = prepared.dest.clone();
    let plan = plan(prepared, theory, closed, source_theory)?;
    let parent = dest.parent().unwrap_or(Path::new("."));
    let error = |e| format!("cannot write {}: {e}", dest.display());
    let temp = crate::run::replacement_in(parent).map_err(error)?;
    plan.assemble(temp.reopen().map_err(error)?)
        .map_err(error)?;
    crate::run::replace(temp, &dest).map_err(error)?;
    eprintln!(
        "Wrote {}. Verify with lake env lean in TamarinDyLean.",
        dest.display()
    );
    eprint!("{}", plan.summary());
    Ok(())
}

impl Plan {
    /// Name the Lean declaration of each claim. Say what an annotated or
    /// accountability claim states, since the console verdict says more.
    fn summary(&self) -> String {
        use std::fmt::Write;
        let mut out = String::from("Lean declarations:\n");
        for c in &self.claims {
            let decl = c.public_decl(lean::Names::new(&self.ns));
            let note = match (c.verdict, &c.via) {
                (Verdict::Source, _) => Some("the generated source lemma, stated on the labelled rules only to support the other proofs".to_owned()),
                (Verdict::Annotated, Evidence::Proof { .. }) => Some("states HoldsOnAnnotations: the formula holds on Tamarin's annotated normal graphs, where KU and KD are deduction annotations; it does not state Holds on the trace semantics".to_owned()),
                (Verdict::Annotated, _) => Some("states WitnessOnAnnotations: an annotated normal graph satisfies the formula; it does not state Holds on the trace semantics".to_owned()),
                _ => None,
            };
            let note = note.or_else(|| {
                c.obligation.as_ref().map(|acc| {
                    format!("states one trace obligation translated from accountability lemma {acc}; it does not state that {acc} holds, and the RP condition remains unproved")
                })
            });
            writeln!(out, "  {}: {decl}", c.name).unwrap();
            if let Some(note) = note {
                writeln!(out, "    note: {note}").unwrap();
            }
        }
        out
    }
}

fn plan(
    prepared: Prepared,
    theory: &Theory,
    closed: &ClosedOutcome,
    source_theory: Option<&Theory>,
) -> Result<Plan, String> {
    let Prepared {
        dest: _,
        renames,
        model,
        redundant_ku,
        targets: selected,
        scratch,
    } = prepared;
    let input = source_theory.unwrap_or(theory);
    let sig = &theory.signature;
    let generated = source_theory.is_some_and(|t| t.lookup_lemma(AUTO).is_none())
        && theory.lookup_lemma(AUTO).is_some();
    // Concrete witnesses are checked against the original rules. Only proof
    // logs need the labelling and the auxiliary source assumption.
    let labelled = generated
        && closed.results.iter().any(|r| {
            r.name != AUTO && r.status == ProofStatus::Complete && selected.contains_key(&r.name)
        });
    let ns = lean_ident(&theory.name);
    let subterm_convergent = sig
        .st_rules
        .iter()
        .all(tamarin_term::subterm_rule::is_subterm_convergent);
    // A graph proof may depend on any of its source or reuse lemmas.
    // Keep those as graph proofs unless every completed proof can be
    // discharged directly.
    let vacuous = !subterm_convergent
        && !redundant_ku
        && closed
            .results
            .iter()
            .filter(|r| r.status == ProofStatus::Complete && selected.contains_key(&r.name))
            .all(|r| {
                theory.lookup_lemma(&r.name).is_some_and(|l| {
                    !internal_knowledge(&l.formula)
                        && impossible_guard(input, &l.formula, r.exists_trace)
                })
            });
    let mut claims = Vec::new();
    // Source lemmas may follow the lemmas using them in the input. They must
    // precede them in the generated Lean proof, in declaration order.
    let mut lemmas = theory
        .lemmas()
        .filter(|l| selected.contains_key(&l.name))
        .filter(|l| !generated || labelled || l.name != AUTO)
        .collect::<Vec<_>>();
    if lemmas.is_empty() {
        return Err("no lemma of the input is selected for certification".into());
    }
    lemmas.sort_by_key(|l| !l.is_source_assumption());
    let mut source_formula = None;
    // The replay rules are shared by every trace of the module.
    let mut replayer = None;
    let new_replayer = || trace::Replayer::new(theory, &ns, &renames, source_theory);
    // Report every lemma that cannot be certified, not only the first.
    let mut failed = Vec::new();
    for lemma in lemmas {
        let name = &lemma.name;
        let ident = lean_ident(name);
        let mut evidence = || -> Result<Evidence, String> {
            let r = closed
                .results
                .iter()
                .find(|r| r.name == *name)
                .ok_or("the search returned no result for it")?;
            if labelled && name == AUTO {
                let formula =
                    tamarin_theory::pretty_formula::lnformula_doc(&lemma.formula).render();
                if formula.contains('"') || formula.contains("#end_spthy") {
                    return Err("its generated formula cannot be embedded in Lean".into());
                }
                source_formula = Some(formula);
            }
            let annotated = internal_knowledge(&lemma.formula);
            Ok(match r.status {
                // These independent proofs still have to discharge the exact
                // source statement in Lean. Never turn a partial proof tree
                // into a successful proof log.
                ProofStatus::Unfinishable if !annotated && !redundant_ku => {
                    use tamarin_theory::{atom::ProtoAtom, formula};
                    let mut subterm = false;
                    formula::for_each_formula_atom(&lemma.formula, &mut |a| {
                        subterm |= matches!(a, ProtoAtom::Subterm(..));
                    });
                    let actions = formula::formula_facts(&lemma.formula);
                    let evidence = if subterm
                        && actions.len() == 2
                        && actions.iter().all(|f| f.terms().len() == 1)
                    {
                        Evidence::Freshness {
                            refuted: r.exists_trace,
                        }
                    } else if !subterm && !r.exists_trace && actions.is_empty() {
                        // A state-independent formula may already fail at the
                        // initial state. Lean checks all restrictions there too.
                        let empty = serde_json::json!({"jgNodes": [], "jgEdges": []});
                        let code = replayer.get_or_insert_with(new_replayer).fragment(
                            &empty,
                            &ident,
                            TraceKind::Attack,
                        )?;
                        Evidence::Trace {
                            code,
                            kind: TraceKind::Attack,
                        }
                    } else {
                        return Err(status_reason(r.status).into());
                    };
                    eprintln!(
                        "note: {name}: Tamarin could not finish the analysis; proposing independent Lean evidence"
                    );
                    evidence
                }
                ProofStatus::Complete => {
                    completed(theory, closed, &selected, lemma, redundant_ku, vacuous)?
                }
                ProofStatus::TraceFound => {
                    if redundant_ku
                        || (annotated && (!r.exists_trace || !knowledge_witness(&lemma.formula)))
                    {
                        return Err(
                            "its trace requires internal knowledge annotations; a KU witness needs one independent existential timepoint. Select the other lemmas with --prove=NAME".into(),
                        );
                    }
                    let kind = if annotated {
                        TraceKind::AnnotatedWitness
                    } else if r.exists_trace {
                        TraceKind::Witness
                    } else {
                        TraceKind::Attack
                    };
                    let sys = closed
                        .trace_systems
                        .iter()
                        .find(|(n, _)| n == name)
                        .ok_or("the search kept no solved graph of its trace")?;
                    let graph = tamarin_theory::constraint::system::json::certificate_graph(
                        &tamarin_theory::constraint::system::graph::GraphOptions {
                            simplification_level:
                                tamarin_theory::constraint::system::graph::SimplificationLevel::SL0,
                            compress: false,
                            ..Default::default()
                        },
                        name,
                        &sys.1,
                    );
                    let code = replayer
                        .get_or_insert_with(new_replayer)
                        .fragment(&graph, &ident, kind)
                        .map_err(|e| format!("cannot reconstruct its trace: {e}"))?;
                    Evidence::Trace { code, kind }
                }
                other => return Err(status_reason(other).into()),
            })
        };
        let via = match evidence() {
            Ok(via) => via,
            Err(reason) => {
                failed.push((name.clone(), reason));
                continue;
            }
        };
        let source = labelled && name == AUTO;
        claims.push(Claim {
            name: name.clone(),
            ident,
            verdict: Claim::verdict(&via, source),
            via,
            obligation: accountability::obligation(theory, lemma).map(str::to_owned),
            generated: source,
        });
    }
    // A proof log assumes every lemma its proof may use ([reuse] lemmas
    // before it, and [sources] lemmas). Each must be proved by an earlier
    // proof log of the module, whose `no` theorem discharges it.
    let mut logged = BTreeSet::new();
    for c in &claims {
        if let Evidence::Proof { deps, .. } = &c.via {
            if let Some(d) = deps.iter().find(|d| !logged.contains(d.as_str())) {
                let why = if failed.iter().any(|(f, _)| f == d) {
                    "it cannot be certified itself"
                } else {
                    match claims.iter().find(|o| o.name == *d).map(|o| o.verdict) {
                        Some(Verdict::Attack | Verdict::NoTrace) => "it is falsified",
                        Some(_) => "its evidence is not a proof log",
                        None => "it is not part of this module",
                    }
                };
                failed.push((
                    c.name.clone(),
                    format!(
                        "its proof may assume lemma {d} ([reuse] or [sources]), which is not certified by a proof log in this module: {why}"
                    ),
                ));
            } else {
                logged.insert(c.name.as_str());
            }
        }
    }
    match failed.as_slice() {
        [] => (),
        [(name, reason)] => return Err(format!("cannot certify {name}: {reason}")),
        _ => {
            let mut message = format!("cannot certify {} lemmas:", failed.len());
            for (name, reason) in &failed {
                message.push_str(&format!("\n  {name}: {reason}"));
            }
            return Err(message);
        }
    }
    // A free signature with just the standard pairing equations can use
    // syntactic unification. Lean checks that no variant is needed.
    let simple = !sig.enable_mset
        && !sig.enable_nat
        && !redundant_ku
        && sig.st_rules.is_subset(&tamarin_term::builtin::pair_rules())
        && theory.rules().all(|r| {
            let rule = &r.rule;
            rule.premises
                .iter()
                .chain(&rule.actions)
                .chain(&rule.conclusions)
                .flat_map(|f| f.terms())
                .all(|t| !t.any_fun_sym(|f| sig.reducible_fun_syms.contains(f)))
        });
    let family = if sig.enable_dh || sig.enable_bp {
        Family::Dh
    } else if simple {
        Family::Fragment
    } else {
        Family::Ac
    };
    // Keep variant checks in the kernel for small tables. Larger tables
    // and DH factor checks can spend minutes in reduction. Lean still
    // computes the check, using the same native evaluator as the proof log.
    let sizes = || theory.rules().map(|r| r.variant_substs().len().max(1));
    let branches: usize = sizes().filter(|&n| n > 1).sum();
    let total: usize = sizes().sum();
    Ok(Plan {
        ns,
        model,
        claims,
        _scratch: scratch,
        renames,
        source_formula,
        labelled,
        family,
        native_variants: sig.enable_bp
            || branches > 6
            || total >= 32
            || (sig.enable_dh && total > 6),
        bilinear: sig.enable_bp,
        redundant_ku,
    })
}
