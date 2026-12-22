//! Collect evidence at method execution and emit it in proof-tree order.

use super::*;
use crate::constraint::solver::context::ProofContext;
use crate::constraint::solver::proof_method::{
    exec_proof_method, ProofMethod, Result as MethodResult,
};
use crate::constraint::solver::search::{ProofAnnotation, ProofNode};
use crate::constraint::system::System;

use crate::prove::ProveError;

/// Why no certificate tree was produced.
#[derive(Debug)]
pub enum ExportError {
    /// Replaying the proof did not reproduce it (an internal error).
    Replay(String),
    Prove(crate::prove::ProveError),
}

impl From<crate::prove::ProveError> for ExportError {
    fn from(e: crate::prove::ProveError) -> Self {
        ExportError::Prove(e)
    }
}

/// The exported proof tree and the records its file needs. Log numbers
/// are final. Source numbers are local to the recording session.
#[derive(Debug)]
pub struct ExportedProof {
    pub(super) proof: Value,
    pub(super) replay: ReplayMode,
    /// The cases of the sources the proof applies that do not fit the goals
    /// they are applied to (`prunedOther`).
    pub(super) unfit: Vec<Pruned>,
    pub(super) logs: ExportLogs,
    /// The shared record of the theory's rules (digest and JSON line).
    pub(super) rules: Arc<(String, String)>,
    /// Whether the lemma's initial system has a `last` atom (in its formula
    /// or its lemmas: the lemma, a restriction or a reused lemma), which the
    /// checker does not have (reason `last atom`).
    pub(super) user_last: bool,
    /// The theory's restrictions, `[{"name", "safety"}]` (the header's
    /// `restrictions` of a proof by induction); `null` if not set.
    pub(super) restrictions: Value,
}

/// A numeric proof may be used as a graph assumption by a different
/// worker. Keep that choice open until all the proofs are available.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayMode {
    Graph,
    Numeric {
        /// Witnesses may come from different firings.
        witnesses: bool,
        /// A completed search needs a graph to establish the requested conclusion.
        graph: bool,
    },
}

impl ExportedProof {
    pub fn set_replay(&mut self, replay: ReplayMode) {
        self.replay = replay;
    }

    /// Set the theory's restrictions for the header (see `restrictions`).
    pub fn set_restrictions(&mut self, restrictions: Value) {
        self.restrictions = restrictions;
    }
}

/// Assign each proof log its file number as soon as it is referenced.
/// Keep the whole logs alive for the table's identity keys and for the
/// fragment check, including any prefix omitted from the file.
#[derive(Debug, Default)]
pub(super) struct ExportLogs {
    pub(super) table: LogTable,
    pub(super) retained: Vec<Events>,
}

impl ExportLogs {
    fn share(&mut self, events: Events, skip: usize) -> Value {
        let id = self.table.add(&events, skip);
        if id == self.retained.len() {
            self.retained.push(events);
        }
        id.into()
    }
}

/// Export a complete proof. Source identifiers are local to a recording
/// session. Re-execute the methods if this session did not record the tree.
pub(crate) fn export_proof(
    ctx: &ProofContext,
    mut sys: System,
    root: &ProofNode,
) -> Result<ExportedProof, ExportError> {
    let user_last = sys
        .formulas
        .iter()
        .chain(sys.lemmas.iter())
        .any(|g| has_last_atom(g));
    let replay = if RecordedStep::get(ctx, root).is_some() {
        None
    } else {
        sys.set_cert_log(Some(CertLog::new(None)));
        Some(sys)
    };
    let mut tree = Tree::default();
    let root_log = tree.logs.share(Events::default(), 0);
    let proof = tree.node(ctx, root, replay, root_log)?;
    Ok(ExportedProof {
        proof,
        replay: ReplayMode::Graph,
        unfit: tree.unfit,
        logs: tree.logs,
        rules: rules_record(ctx),
        user_last,
        restrictions: Value::Null,
    })
}

/// A branch dropped in a proof step.  If the step applied a source case, the
/// entry names the last case applied.
pub(super) fn node_pruned_json(p: &Pruned, step: &Event, logs: &mut ExportLogs) -> Value {
    let mut out = pruned_head(p);
    match p.app {
        Some(app) => {
            set_applied(&mut out, source_ref(app.src), app.case.into());
            out["log"] = logs.share(p.log.clone(), app.base);
        }
        None => {
            out["log"] = logs.share(p.log.with_step(step), 0);
            // the last `source` event of the log
            if let Some((src, case)) = p.log.iter().rev().find_map(|e| e.source()) {
                set_applied(&mut out, src.clone(), case.clone());
            }
        }
    }
    out
}

/// The kind of a contradiction that the checker does not have, as a reason
/// of the certificate (`contradiction <Kind>`).
pub(super) fn unsupported_contradiction(
    kind: Option<&crate::constraint::solver::contradictions::Contradiction>,
) -> Option<String> {
    use crate::constraint::solver::contradictions::Contradiction;
    match kind {
        None
        | Some(
            Contradiction::Cyclic
            | Contradiction::FormulasFalse
            | Contradiction::IncompatibleEqs
            | Contradiction::ForbiddenKD
            | Contradiction::ImpossibleChain
            | Contradiction::NonNormalTerms
            | Contradiction::NonInjectiveFactInstance(..)
            | Contradiction::NodeAfterLast(..),
        ) => None,
        Some(other) => {
            // the kind of contradiction, without its arguments
            let kind = format!("{other:?}");
            let kind = kind
                .split(|c: char| !c.is_alphanumeric())
                .next()
                .unwrap_or_default()
                .to_string();
            Some(format!("contradiction {kind}"))
        }
    }
}

/// The witness of an ordering by injective facts (case `"jk"` or `"ij"`):
/// the edge `(i, c) -> k` of the injective fact, the node `j` holding an
/// instance with the same tag and first term (`place`); the orderings
/// `j < k` (and `i < j` for case `"ij"`) hold in the system.
pub(crate) fn injective_witness(
    case: &str,
    edge: &crate::constraint::constraints::Edge,
    j: &NodeId,
    j_rule: &RuleACInst,
    conflicting: &dyn Fn(&LNFact) -> bool,
) -> Value {
    let place = j_rule
        .premises
        .iter()
        .position(conflicting)
        .map(|p| object([("prem", p.into())]))
        .or_else(|| {
            j_rule
                .conclusions
                .iter()
                .position(conflicting)
                .map(|p| object([("conc", p.into())]))
        });
    // (the order paths j < k and i < j are for the consumer to find)
    object([
        ("case", case.into()),
        (
            "edge",
            json!([var(&edge.src.0), edge.src.1 .0, var(&edge.tgt.0)]),
        ),
        ("edgePrem", edge.tgt.1 .0.into()),
        ("j", var(j)),
        ("place", place.unwrap_or(Value::Null)),
    ])
}

/// A method's evidence replaces its system once the node leaves the frontier.
/// Cloning or pruning a proof tree also clones or prunes its evidence.
#[derive(Debug)]
pub struct RecordedStep {
    session: std::sync::Weak<CertSession>,
    evidence: Evidence,
}

#[derive(Debug)]
enum Evidence {
    Closed(Result<Value, ProveError>),
    Branch(Branch),
}

#[derive(Debug)]
struct Branch {
    stale: Option<Value>,
    sources: SourceApplications,
    pruned: Vec<Pruned>,
    cases: Vec<(String, Events)>,
}

impl RecordedStep {
    fn new(ctx: &ProofContext, evidence: Evidence) -> Arc<Self> {
        let session = ctx.cert.as_ref().map(Arc::downgrade).unwrap_or_default();
        Arc::new(Self { session, evidence })
    }

    fn get<'a>(ctx: &ProofContext, node: &'a ProofNode) -> Option<&'a Evidence> {
        let ProofAnnotation::Recorded(step) = &node.annotation else {
            return None;
        };
        step.session
            .ptr_eq(&Arc::downgrade(ctx.cert.as_ref()?))
            .then_some(&step.evidence)
    }

    /// A trace uses the solved system. Release the log and its interning
    /// pool as soon as it is known that no method evidence will be used.
    pub(crate) fn finish(
        ctx: &ProofContext,
        sys: &mut System,
        result: &MethodResult,
    ) -> Option<Arc<Self>> {
        if !sys.cert_on() {
            return None;
        }
        let MethodResult::Contradictory(kind) = result else {
            sys.set_cert_log(None);
            return None;
        };
        // A stored contradiction may omit its kind. Defer errors to export:
        // a different branch can still yield a trace.
        let fields = (|| {
            let found;
            let kind = match kind {
                Some(k) => Some(k),
                None => {
                    found =
                        crate::constraint::solver::contradictions::first_contradiction(ctx, sys)?;
                    found.as_ref()
                }
            };
            let mut leaf = json!({"goal": null, "cases": [], "pruned": []});
            for (k, v) in contradiction_fields(ctx, sys, kind)? {
                leaf[k] = v;
            }
            Ok(leaf)
        })();
        Some(Self::new(ctx, Evidence::Closed(fields)))
    }
}

/// Ordinary method execution with optional evidence. Each attempt gets an
/// independent sink, including siblings and methods that fail to apply.
pub(crate) struct Execution {
    pub cases: Vec<(String, System)>,
    pub record: Option<Arc<RecordedStep>>,
}

impl Execution {
    pub(crate) fn run(
        ctx: &ProofContext,
        method: &ProofMethod,
        sys: &mut System,
    ) -> Result<Option<Self>, ProveError> {
        let Some(sink) = sys.cert_log_mut().map(CertLog::reset) else {
            return Ok(exec_proof_method(ctx, method, sys)?.map(|cases| Self {
                cases,
                record: None,
            }));
        };
        let stale = match method {
            ProofMethod::SolveGoal(Goal::Premise((i, v), fa)) => stale_goal(sys, i, v.0, fa),
            _ => None,
        };
        let Some(mut cases) = exec_proof_method(ctx, method, sys)? else {
            return Ok(None);
        };
        let mut logs: Vec<_> = cases
            .iter_mut()
            .map(|(name, child)| {
                (
                    name.clone(),
                    child
                        .cert_log_mut()
                        .expect("case inherits its log")
                        .take_events(),
                )
            })
            .collect();
        logs.sort_by(|a, b| a.0.cmp(&b.0));
        let step = Branch {
            stale,
            sources: sink.take_sources(),
            pruned: sink.take_pruned(),
            cases: logs,
        };
        Ok(Some(Self {
            cases,
            record: Some(RecordedStep::new(ctx, Evidence::Branch(step))),
        }))
    }
}

#[derive(Default)]
struct Tree {
    logs: ExportLogs,
    unfit: Vec<Pruned>,
    next: u64,
}

impl Tree {
    fn node(
        &mut self,
        ctx: &ProofContext,
        node: &ProofNode,
        mut sys: Option<System>,
        log: Value,
    ) -> Result<Value, ExportError> {
        // Only a step of the solver has evidence. A recorded `sorry` would
        // otherwise read as a step that closed with no cases.
        if !matches!(
            node.method,
            ProofMethod::Finished(_)
                | ProofMethod::Simplify
                | ProofMethod::SolveGoal(_)
                | ProofMethod::Induction
        ) {
            return Err(ExportError::Replay(format!(
                "no certificate step for {:?}",
                node.method
            )));
        }
        let mut systems = BTreeMap::new();
        let replay;
        let evidence = if let Some(sys) = sys.as_mut() {
            replay = match &node.method {
                ProofMethod::Finished(r) => RecordedStep::finish(ctx, sys, r),
                ProofMethod::Simplify | ProofMethod::SolveGoal(_) | ProofMethod::Induction => {
                    let run = Execution::run(ctx, &node.method, sys)?.ok_or_else(|| {
                        ExportError::Replay(format!("method does not apply: {:?}", node.method))
                    })?;
                    systems.extend(run.cases);
                    run.record
                }
                _ => None,
            };
            replay.as_ref().map(|r| &r.evidence)
        } else {
            RecordedStep::get(ctx, node)
        }
        .ok_or_else(|| ExportError::Replay(format!("missing evidence for {:?}", node.method)))?;
        let record = match evidence {
            Evidence::Closed(leaf) => {
                let mut leaf = leaf.clone()?;
                leaf["log"] = log;
                return Ok(leaf);
            }
            Evidence::Branch(record) => record,
        };
        let goal_json = match &node.method {
            ProofMethod::SolveGoal(g) => goal(g),
            _ => Value::Null,
        };
        let method = crate::pretty_theory::pretty_proof_method_doc(&node.method).render();
        let src_id = match record.sources.applied.as_slice() {
            [] => Value::Null,
            [src] => source_ref(*src),
            more => {
                return Err(ExportError::Replay(format!(
                    "{method}: the step applied {} sources",
                    more.len()
                )))
            }
        };
        let start = self.unfit.len();
        self.unfit.extend_from_slice(&record.sources.unfit);
        let end = self.unfit.len();
        // Number only the steps of the final proof, in case-name order.
        let marker = event_text(&json!({"ev": "step", "id": self.next}));
        self.next += 1;
        let pruned = record
            .pruned
            .iter()
            .map(|p| node_pruned_json(p, &marker, &mut self.logs))
            .collect();
        let mut out_cases = Vec::with_capacity(record.cases.len());
        for (name, events) in &record.cases {
            let child = node.children.get(name).ok_or_else(|| {
                ExportError::Replay(format!("{method}: case {name} is not in the proof"))
            })?;
            let case_log = self.logs.share(events.with_step(&marker), 0);
            let proof = self.node(ctx, child, systems.remove(name), case_log)?;
            out_cases.push(object([("name", name.as_str().into()), ("proof", proof)]));
        }
        let mut out = object([
            ("method", method.into()),
            ("goal", goal_json),
            ("srcId", src_id),
            ("log", log),
            ("cases", Value::Array(out_cases)),
            ("pruned", Value::Array(pruned)),
        ]);
        if let Some(stale) = &record.stale {
            out["staleGoal"] = stale.clone();
        }
        if start != end {
            out["prunedOther"] = json!({ UNFIT_REF: [start, end] });
        }
        Ok(out)
    }
}

/// `staleGoal` of a node that solves premise `v` of node `i` with fact `fa`
/// (see "Stale goals"); `None` if `fa` is the node's premise.
fn stale_goal(
    sys: &crate::constraint::system::System,
    i: &LVar,
    v: usize,
    fa: &LNFact,
) -> Option<Value> {
    use tamarin_term::subst::apply_vterm;
    let current = sys.node_rule_safe(i).and_then(|r| r.premises.get(v));
    if current == Some(fa) {
        return None;
    }
    // the last merge of the node whose rule equations were left to a split,
    // its ids as the store's substitution renames them now
    let store = sys.eq_store();
    let now = |x: &LVar| match apply_vterm(&store.subst, Term::Lit(Lit::Var(*x))) {
        Term::Lit(Lit::Var(y)) => y,
        _ => *x,
    };
    let merge = sys.cert_log().and_then(|l| {
        l.merges()
            .iter()
            .rev()
            .find(|(ids, _)| ids.iter().any(|x| now(x) == *i))
            .map(|(ids, disj)| {
                json!({
                    "ids": ids.iter().map(var).collect::<Vec<_>>(),
                    "disj": disj,
                    "pending": store.conj.iter().any(|d| d.split_id.0 == *disj),
                })
            })
    });
    Some(json!({"nodeFact": current.map(fact), "merge": merge}))
}

/// The key of the range of a proof node's rejected cases (`prunedOther`)
/// among those of the replay, `[start, end]`.
pub(super) const UNFIT_REF: &str = "$unfit";

/// Replace the range of rejected cases of each node of the proof `v` with
/// the sorted, distinct indices of the cases in the file's `prunedOther`
/// table (`places`: the index of each case of the replay).
pub(super) fn resolve_unfit(v: &mut Value, places: &[usize]) {
    if let Some(range) = v.get("prunedOther").and_then(|p| p.get(UNFIT_REF)) {
        let start = range[0].as_u64().expect("unfit range start") as usize;
        let end = range[1].as_u64().expect("unfit range end") as usize;
        let mut at = places[start..end].to_vec();
        at.sort_unstable();
        at.dedup();
        v["prunedOther"] = json!(at);
    }
    if let Some(Value::Array(cases)) = v.get_mut("cases") {
        for case in cases {
            if let Some(proof) = case.get_mut("proof") {
                resolve_unfit(proof, places);
            }
        }
    }
}
