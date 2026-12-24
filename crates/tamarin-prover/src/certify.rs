//! `--cert OUT.lean` assembles a Lean module from one prover run.
//! `tamarin_theory::constraint::solver::cert` records solver evidence during
//! search or replay. Lean checks the embedded theory and each proof or
//! concrete execution. See `docs/certificate-lean-module.md` for the layout.
//!
//! # Stages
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
//!   an accountability theory and identifies its scope.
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
use tamarin_theory::theory::{LemmaAttr, Theory};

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
    completed, impossible_guard, internal_knowledge, knowledge_witness, Evidence, ProofKind,
    TraceKind,
};

const AUTO: &str = "AUTO_typing";
/// Prove that a lemma belongs to the embedded theory's lemma list.
const MEMBER: &str = "(by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))";

/// Lean proves redundancy before any trace claim. Otherwise all the
/// restrictions must be applied to the graph with its deduction actions.
#[derive(Clone, Copy, PartialEq)]
enum Restrictions {
    Ordinary,
    Redundant,
    Graph,
}

struct Plan {
    ns: String,
    model: String,
    claims: Vec<Claim>,
    translated: bool,
    /// Holds the proof records until the module has been written.
    _scratch: tempfile::TempDir,
    renames: BTreeMap<String, String>,
    source_formula: Option<String>,
    labelled: bool,
    family: Family,
    bilinear: bool,
    numeric: bool,
    restrictions: Restrictions,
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
    /// `«T».Certified.«L».annotated`: the generated source lemma, a
    /// statement on normal graphs with the source labels.
    Source,
}

impl Claim {
    fn verdict(via: &Evidence) -> Verdict {
        match via {
            Evidence::Construction { .. } => Verdict::Annotated,
            Evidence::Proof { kind, .. } if kind.annotated => Verdict::Annotated,
            Evidence::Proof { kind, .. } if kind.refuted => Verdict::NoTrace,
            Evidence::Trace {
                kind: TraceKind::AnnotatedWitness,
                ..
            } => Verdict::Annotated,
            Evidence::Trace {
                kind: TraceKind::Attack,
                ..
            } => Verdict::Attack,
            Evidence::Vacuous { refuted: true } => Verdict::NoTrace,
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
            Verdict::Annotated | Verdict::Source => format!("{evidence}.annotated"),
        }
    }

    /// The embedded lemma that the claim is about.
    fn target(&self, names: lean::Names) -> String {
        if self.verdict == Verdict::Source {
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
    // Preserve declaration order, including source lemmas that follow
    // their users. Ordinary lemmas can never be dependencies.
    let candidates = theory
        .lemmas()
        .enumerate()
        .filter(|(_, l)| l.is_source_assumption() || l.attributes.contains(&LemmaAttr::Reuse))
        .collect::<Vec<_>>();
    theory
        .lemmas()
        .enumerate()
        .map(|(i, l)| {
            let refined = l.source_kind() == SourceKind::RefinedSources;
            let deps = candidates
                .iter()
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
    let todo = deps
        .keys()
        .filter(|n| lemma_matches(filter, n))
        .cloned()
        .collect::<Vec<_>>();
    if todo.is_empty() {
        return Err("no lemma is selected for certification".into());
    }
    let names = dependency_closure(&deps, todo);
    deps.retain(|key, _| names.contains(key));
    for l in theory.lemmas().filter(|l| deps.contains_key(&l.name)) {
        check_formula(&l.formula, "lemma", &l.name)?;
    }
    Ok(deps)
}

fn dependency_closure(
    deps: &BTreeMap<String, Vec<String>>,
    mut todo: Vec<String>,
) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    while let Some(name) = todo.pop() {
        if names.insert(name.clone()) {
            todo.extend(deps[&name].iter().cloned());
        }
    }
    names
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
    restrictions: Restrictions,
    /// The prover added an auxiliary lemma to the labelled theory.
    generated: bool,
    /// The selected lemmas and their transitive proof dependencies, each
    /// with the lemmas its proof may use.
    pub(super) targets: BTreeMap<String, Vec<String>>,
    /// Proof records are written here during the search. Scratch files keep
    /// the peak memory bounded by the largest proof.
    scratch: tempfile::TempDir,
}

impl Prepared {
    /// Graph proofs require a graph proof for every visible assumption.
    pub(super) fn numeric_modes(
        &self,
        theory: &Theory,
    ) -> BTreeMap<String, tamarin_theory::constraint::solver::cert::ReplayMode> {
        use tamarin_theory::constraint::solver::cert::ReplayMode;
        if !theory.signature.enable_nat {
            return BTreeMap::new();
        }
        let roots = theory
            .lemmas()
            .filter(|l| self.targets.contains_key(&l.name))
            .filter(|l| {
                (self.generated && l.name == AUTO)
                    || self.restrictions != Restrictions::Ordinary
                    || internal_knowledge(&l.formula)
            })
            .map(|l| l.name.clone())
            .collect();
        let required = dependency_closure(&self.targets, roots);
        let reusable: BTreeSet<_> = theory
            .lemmas()
            .filter(|l| !l.is_source_assumption())
            .map(|l| &l.name)
            .collect();
        theory
            .lemmas()
            .filter(|l| self.targets.contains_key(&l.name) && !required.contains(&l.name))
            .map(|l| {
                let reuse = self.targets[&l.name].iter().any(|d| reusable.contains(d));
                let witnesses = choose::nonlocal_witness(&l.formula, reuse);
                // A no-trace result refutes an existential. Premise paths
                // establish only universal claims.
                let graph = l.trace_quantifier
                    == tamarin_theory::theory::TraceQuantifier::ExistsTrace
                    || choose::comparison_constraints(&l.formula);
                (l.name.clone(), ReplayMode::Numeric { witnesses, graph })
            })
            .collect()
    }

    /// The proof determines which steps require the full graph.
    /// Select a graph only if the complete chain of assumptions has one.
    pub(super) fn select_graphs(&self, outcome: &mut ClosedOutcome) {
        use tamarin_theory::constraint::solver::cert::CertificateSummary;
        let mut graphs = BTreeSet::new();
        for (name, record) in &outcome.exports {
            // Mandatory graphs already have numeric = None.
            let CertificateSummary::Proof {
                numeric: Some(ev), ..
            } = &record.summary
            else {
                continue;
            };
            if !ev.needs_graph {
                continue;
            }
            let deps = dependency_closure(&self.targets, vec![name.clone()]);
            if deps.iter().all(|x| {
                outcome
                    .exports
                    .get(x)
                    .is_some_and(|r| matches!(r.summary, CertificateSummary::Proof { .. }))
            }) {
                graphs.extend(deps);
            }
        }
        // A graph assumption needs its full log. Leave the remaining
        // choices to plan, which sees the evidence of each earlier lemma.
        for (name, record) in &mut outcome.exports {
            if graphs.contains(name)
                && let CertificateSummary::Proof { numeric, .. } = &mut record.summary
            {
                *numeric = None;
            }
        }
    }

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
    // Check that the destination can be staged before starting the search.
    let path = Path::new(dest);
    let unwritable = |e: std::io::Error| format!("cannot write {}: {e}", path.display());
    if path.is_dir() {
        return Err(unwritable(std::io::ErrorKind::IsADirectory.into()));
    }
    crate::run::replacement_in(path.parent().unwrap_or(Path::new("."))).map_err(unwritable)?;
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
    let restrictions = choose::restrictions(input);
    let model = accountability::embed(input, src, &flags, includes, restrictions)?;
    Ok(Prepared {
        dest: dest.into(),
        renames: renames::renames(theory, src, includes),
        model,
        restrictions,
        generated: input.lookup_lemma(AUTO).is_none() && theory.lookup_lemma(AUTO).is_some(),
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
        "Wrote {}. Verify from the tamarin-rs checkout with scripts/lean_checker.sh check FILE.",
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
        if self.translated {
            out.push_str("  These declarations concern the translated trace obligations only. Accountability and the RP condition remain unproved.\n");
        }
        for c in &self.claims {
            let decl = c.public_decl(lean::Names::new(&self.ns));
            let note = match (c.verdict, &c.via) {
                (Verdict::Source, _) => Some("states HoldsOnLabelledAnnotations: the generated source lemma holds on the normal graphs of each admissible trace once the --auto-sources labels are added to the rules; it does not state Holds on the trace semantics".to_owned()),
                (Verdict::Annotated, Evidence::Proof { kind, .. }) if self.restrictions == Restrictions::Graph => {
                    let claim = if kind.refuted { "the universal negation" } else { "the formula" };
                    Some(format!("states HoldsOnRestrictedAnnotations for {claim} on representations satisfying the KU restrictions"))
                }
                (Verdict::Annotated, Evidence::Proof { kind, .. }) if kind.refuted => Some("states HoldsOnAnnotations for the universal negation: no annotated normal graph representing an admissible trace satisfies the formula".to_owned()),
                (Verdict::Annotated, Evidence::Proof { .. }) => Some("states HoldsOnAnnotations: the formula holds on Tamarin's annotated normal graphs, where KU and KD are deduction annotations; it does not state Holds on the trace semantics".to_owned()),
                (Verdict::Annotated, Evidence::Construction { exists, .. }) => {
                    let claim = if *exists { "witness" } else { "counterexample" };
                    Some(format!("states a {claim} for HoldsOnRestrictedAnnotations on a normal graph subject to all restrictions"))
                }
                (Verdict::Annotated, _) => Some("states WitnessOnAnnotations: an annotated normal graph satisfies the formula; it does not state Holds on the trace semantics".to_owned()),
                _ => None,
            };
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
        restrictions,
        generated,
        targets: selected,
        scratch,
    } = prepared;
    let input = source_theory.unwrap_or(theory);
    let sig = &theory.signature;
    // map_lemma_proofs returns one result per declaration, in source order.
    // Check the pairing before selecting lemmas or moving sources forward.
    let mut lemmas = Vec::with_capacity(selected.len());
    let mut results = closed.results.iter();
    for lemma in theory.lemmas() {
        let Some(result) = results.next().filter(|r| r.name == lemma.name) else {
            return Err(format!(
                "missing or out-of-order proof result for {}",
                lemma.name
            ));
        };
        if selected.contains_key(&lemma.name) {
            lemmas.push((lemma, result));
        }
    }
    // Concrete witnesses are checked against the original rules. Only proof
    // logs need the labelling, including that of the generated lemma.
    // Auto-sources can label rules even if the user already declared
    // the lemma. Only an added declaration is private to the module.
    let labelled = source_theory.is_some()
        && theory.lookup_lemma(AUTO).is_some()
        && lemmas
            .iter()
            .any(|(_, r)| r.status == ProofStatus::Complete);
    if generated && !labelled {
        lemmas.retain(|(l, _)| l.name != AUTO);
    }
    let ns = lean_ident(&theory.name);
    let subterm_convergent = sig
        .st_rules
        .iter()
        .all(tamarin_term::subterm_rule::is_subterm_convergent);
    // A graph proof may depend on any of its source or reuse lemmas.
    // Keep those as graph proofs unless every completed proof can be
    // discharged directly.
    let vacuous = !subterm_convergent
        && restrictions == Restrictions::Ordinary
        && lemmas
            .iter()
            .filter(|(_, r)| r.status == ProofStatus::Complete)
            .all(|(l, r)| {
                !internal_knowledge(&l.formula)
                    && impossible_guard(input, &l.formula, r.exists_trace)
            });
    let mut claims = Vec::with_capacity(lemmas.len());
    // Source lemmas must precede the proofs using them in the module.
    if lemmas.is_empty() {
        return Err("no lemma of the input is selected for certification".into());
    }
    lemmas.sort_by_key(|(l, _)| !l.is_source_assumption());
    let traces = closed
        .trace_systems
        .iter()
        .map(|(name, sys)| (name, sys))
        .collect::<BTreeMap<_, _>>();
    let mut source_formula = None;
    // The replay rules are shared by every trace of the module.
    let mut replayer = None;
    let new_replayer = || trace::Replayer::new(theory, &ns, &renames, source_theory);
    // Report every lemma that cannot be certified, not only the first.
    let mut failed = Vec::new();
    // A source-free proof may rely on any previous universal result,
    // including one checked directly from the rules.
    let mut universal = BTreeSet::new();
    for (lemma, r) in lemmas {
        let name = &lemma.name;
        let ident = lean_ident(name);
        let mut evidence = || -> Result<Evidence, String> {
            if generated && name == AUTO {
                let formula =
                    tamarin_theory::pretty_formula::lnformula_doc(&lemma.formula).render();
                if formula.contains('"') || formula.contains("#end_spthy") {
                    return Err("its generated formula cannot be embedded in Lean".into());
                }
                source_formula = Some(formula);
            }
            // Only the search can supply a verdict. Even direct evidence
            // (such as vacuity) requires a completed proof.
            Ok(match r.status {
                ProofStatus::Complete => {
                    let deps = &selected[name];
                    let reuse = !labelled
                        && !deps.is_empty()
                        && deps.iter().all(|d| universal.contains(d.as_str()));
                    completed(
                        theory,
                        closed,
                        &selected,
                        lemma,
                        restrictions,
                        vacuous,
                        reuse,
                    )?
                }
                ProofStatus::TraceFound => {
                    let annotated = internal_knowledge(&lemma.formula);
                    let construction = restrictions != Restrictions::Ordinary
                        || (annotated && (!r.exists_trace || !knowledge_witness(&lemma.formula)));
                    if construction
                        && (sig.enable_dh
                            || sig.enable_bp
                            || sig.enable_nat
                            || !choose::ground_actions(&lemma.formula)
                            || !input
                                .restrictions()
                                .all(|r| choose::ground_actions(&r.formula)))
                    {
                        return Err("explicit KU graph replay requires ground messages, time quantifiers and standard deduction rules".into());
                    }
                    let sys = traces
                        .get(name)
                        .ok_or("the search kept no solved graph of its trace")?;
                    let graph = tamarin_theory::constraint::system::json::certificate_graph(
                        &tamarin_theory::constraint::system::graph::GraphOptions {
                            simplification_level:
                                tamarin_theory::constraint::system::graph::SimplificationLevel::SL0,
                            compress: false,
                            ..Default::default()
                        },
                        name,
                        sys,
                    );
                    if construction {
                        return Ok(Evidence::Construction {
                            rows: trace::construction::recipe(&graph, sig, &renames)?,
                            exists: r.exists_trace,
                        });
                    }
                    let kind = if annotated {
                        TraceKind::AnnotatedWitness
                    } else if r.exists_trace {
                        TraceKind::Witness
                    } else {
                        TraceKind::Attack
                    };
                    let (execution, conclusion) = replayer
                        .get_or_insert_with(new_replayer)
                        .fragment(&graph, &ident, kind)
                        .map_err(|e| format!("cannot reconstruct its trace: {e}"))?;
                    Evidence::Trace {
                        execution,
                        conclusion,
                        kind,
                    }
                }
                other => return Err(crate::run::show_proof_status(r.exists_trace, other).into()),
            })
        };
        let via = match evidence() {
            Ok(via) => via,
            Err(reason) => {
                failed.push((name.clone(), reason));
                continue;
            }
        };
        let verdict = if generated && name == AUTO {
            if !matches!(via, Evidence::Proof { .. }) {
                failed.push((
                    name.clone(),
                    "the generated source requires a graph proof".into(),
                ));
                continue;
            }
            Verdict::Source
        } else {
            Claim::verdict(&via)
        };
        // Both forms supply HoldsOnAnnotations on every representation
        // of a trace. An existential or a restricted graph cannot do so.
        if !r.exists_trace
            && (verdict == Verdict::Certified
                || (restrictions == Restrictions::Ordinary
                    && verdict == Verdict::Annotated
                    && matches!(via, Evidence::Proof { .. })))
        {
            universal.insert(name.as_str());
        }
        claims.push(Claim {
            name: name.clone(),
            ident,
            verdict,
            via,
        });
    }
    // A trace-local proof can use universal results. A graph-wide
    // assumption needs an earlier graph proof, including its proof log.
    let mut logged = BTreeSet::new();
    for c in &claims {
        if let Evidence::Proof { deps, kind, .. } = &c.via {
            let available = if kind.trace_reuse {
                &universal
            } else {
                &logged
            };
            let missing = deps.iter().find(|d| !available.contains(d.as_str()));
            if let Some(d) = missing {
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
            } else if !kind.trace_reuse {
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
        && restrictions == Restrictions::Ordinary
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
        // DH.sigDHB requires subterm convergence for graph evidence.
        // Concrete traces and direct proofs do not use this signature check.
        if !subterm_convergent
            && claims.iter().any(|c| {
                matches!(
                    c.via,
                    Evidence::Proof { .. }
                        | Evidence::Trace {
                            kind: TraceKind::AnnotatedWitness,
                            ..
                        }
                )
            })
        {
            return Err(
                "Lean requires subterm-convergent equations for Diffie-Hellman graph proofs".into(),
            );
        }
        Family::Dh
    } else if simple {
        Family::Fragment
    } else {
        Family::Ac
    };
    Ok(Plan {
        ns,
        model,
        claims,
        translated: accountability::translated(input),
        _scratch: scratch,
        renames,
        source_formula,
        labelled,
        family,
        bilinear: sig.enable_bp,
        numeric: sig.enable_nat,
        restrictions,
    })
}
