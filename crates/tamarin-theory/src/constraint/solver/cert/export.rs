//! Export: replay of a found proof as the certificate's proof tree.

use super::*;

// ---------------------------------------------------------------------------
// Export: replay of a found proof
// ---------------------------------------------------------------------------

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

/// The replay of a proof: its tree, whose logs refer to `logs`
/// (`{"$log": k}`), and what the file needs besides.
#[derive(Debug)]
pub struct ExportedProof {
    pub(super) proof: Value,
    /// The cases of the sources the proof applies that do not fit the goals
    /// they are applied to (`prunedOther`).
    pub(super) unfit: Vec<Pruned>,
    /// The sources the proof applies.
    pub(super) used: Vec<usize>,
    pub(super) logs: Vec<Events>,
    /// For each of `logs`, the number of its first events that are not part
    /// of it.
    pub(super) skips: Vec<usize>,
    /// The theory's rules, by class (`rules`).
    pub(super) rules: Value,
    /// Whether the lemma's initial system has a `last` atom (in its formula
    /// or its lemmas: the lemma, a restriction or a reused lemma), which the
    /// checker does not have (reason `last atom`).
    pub(super) user_last: bool,
    /// The theory's restrictions, `[{"name", "safety"}]` (the header's
    /// `restrictions` of a proof by induction); `null` if not set.
    pub(super) restrictions: Value,
}

impl ExportedProof {
    /// Set the theory's restrictions for the header (see `restrictions`).
    pub fn set_restrictions(&mut self, restrictions: Value) {
        self.restrictions = restrictions;
    }
}

/// The logs of a proof tree, each once: a case's log and the logs of the
/// branches dropped beside it share their events.
#[derive(Default)]
pub(super) struct ExportLogs {
    logs: Vec<Events>,
    /// For each log, the number of its first events that are not part of it
    /// (those of the source case an application starts from).
    skips: Vec<usize>,
    /// The place of each log, by its identity (the events are kept alive by
    /// `logs`, so that names one log).
    by_addr: BTreeMap<((usize, Vec<usize>), usize), usize>,
}

impl ExportLogs {
    /// A reference to a list of events.
    fn share(&mut self, events: &Events) -> Value {
        self.share_from(events, 0)
    }

    /// A reference to a list of events without its first `skip`.
    fn share_from(&mut self, events: &Events, skip: usize) -> Value {
        let id = (events.identity(), skip);
        let k = match self.by_addr.get(&id) {
            Some(k) => *k,
            None => {
                let k = self.logs.len();
                self.logs.push(events.clone());
                self.skips.push(skip);
                self.by_addr.insert(id, k);
                k
            }
        };
        json!({ LOG_REF: k })
    }
}

/// The certificate's proof tree for `root`, a complete proof of the system
/// `sys`: every method of the proof is executed again, single-threaded, on a
/// system that records the solver's events.  Sources can already carry their derivations.
/// Proof steps are recorded only on replay, so discarded search branches
/// never contribute events.
pub(crate) fn export_proof(
    ctx: &crate::constraint::solver::context::ProofContext,
    mut sys: crate::constraint::system::System,
    root: &crate::constraint::solver::search::ProofNode,
) -> Result<ExportedProof, ExportError> {
    let user_last = sys
        .formulas
        .iter()
        .chain(sys.lemmas.iter())
        .any(|g| has_last_atom(g));
    let sink = CertSink::new();
    let other = CertSink::new();
    sys.set_cert_log(Some(
        CertLog::new(Some(sink.clone())).with_other(other.clone()),
    ));
    let mut step = 0u64;
    let mut logs = ExportLogs::default();
    let root_log = logs.share(&Events::default());
    let proof = export_node(ctx, sys, root, root_log, &sink, &mut step, &mut logs)?;
    let class = |rules: &[crate::constraint::solver::context::RuleWithConstrs]| -> Value {
        rules.iter().map(|(r, _)| rule(r)).collect()
    };
    let classified = &ctx.classified_rules;
    Ok(ExportedProof {
        proof,
        unfit: other.drain_unfit(),
        used: other.drain_sources(),
        logs: logs.logs,
        skips: logs.skips,
        rules: json!({
            "protocol": class(&classified.protocol),
            "construct": class(&classified.construct),
            "destruct": class(&classified.destruct),
        }),
        user_last,
        restrictions: Value::Null,
    })
}

/// A branch dropped in a proof step.  If the step applied a source case, the
/// entry names the last case applied.
pub(super) fn node_pruned_json(p: &Pruned, logs: &mut ExportLogs) -> Value {
    let mut out = pruned_head(p);
    match p.app {
        Some(app) => {
            set_applied(&mut out, source_ref(app.src), app.case.into());
            out["log"] = logs.share_from(&p.log, app.base);
        }
        None => {
            out["log"] = logs.share(&p.log);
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

fn export_node(
    ctx: &crate::constraint::solver::context::ProofContext,
    mut sys: crate::constraint::system::System,
    node: &crate::constraint::solver::search::ProofNode,
    log: Value,
    sink: &Arc<CertSink>,
    step: &mut u64,
    logs: &mut ExportLogs,
) -> Result<Value, ExportError> {
    use crate::constraint::solver::proof_method::{ProofMethod, Result as MethodResult};

    let method = crate::pretty_theory::pretty_proof_method_doc(&node.method).render();
    let goal_json = match &node.method {
        ProofMethod::SolveGoal(g) => goal(g),
        _ => Value::Null,
    };
    match &node.method {
        // (each case of an induction starts with its `induction` event)
        ProofMethod::Simplify | ProofMethod::SolveGoal(_) | ProofMethod::Induction => {}
        ProofMethod::Finished(MethodResult::Contradictory(kind)) => {
            // A proof read from the theory file says `contradiction` without
            // its kind (`Contradictory(None)`); the replay accepts it when
            // the system has a contradiction (`is_finished`), the first one,
            // which is the one recorded.
            let found;
            let kind = match kind {
                Some(k) => Some(k),
                None => {
                    found =
                        crate::constraint::solver::contradictions::first_contradiction(ctx, &sys)
                            .map_err(|e| {
                            ExportError::Replay(format!("the kind of a contradiction: {e}"))
                        })?;
                    found.as_ref()
                }
            };
            // `method`, `unsupported` and `witness`, as a pruned branch has them
            let fields = contradiction_fields(ctx, &sys, kind)
                .map_err(|e| ExportError::Replay(format!("the witness of a contradiction: {e}")))?;
            let mut leaf = json!({"goal": goal_json, "log": log, "cases": [], "pruned": []});
            for (k, v) in fields {
                leaf[k] = v;
            }
            return Ok(leaf);
        }
        other => {
            return Err(ExportError::Replay(format!(
                "the proof is not complete: {other:?}"
            )));
        }
    }

    // A premise goal whose fact is not the node's premise (see "Stale
    // goals").
    let stale = match &node.method {
        ProofMethod::SolveGoal(Goal::Premise((i, v), fa)) => stale_goal(&sys, i, v.0, fa),
        _ => None,
    };
    let id = *step;
    *step += 1;
    if let Some(l) = sys.cert_log_mut() {
        l.reset(id);
    }
    // The source that the step applies, as the solver selects it: the
    // applications of sources are noted with the log's sink for cases that
    // do not fit, which nothing else writes to during the step.
    let other = sys.cert_log().and_then(|l| l.other_sink());
    if let Some(other) = &other {
        other.take_applied();
    }
    let cases =
        crate::constraint::solver::proof_method::exec_proof_method(ctx, &node.method, &sys)?
            .ok_or_else(|| ExportError::Replay(format!("method does not apply: {method}")))?;
    let applied = other.map(|o| o.take_applied()).unwrap_or_default();
    let (src_id, unfit) = match applied.as_slice() {
        [] => (Value::Null, 0..0),
        [(src, range)] => (source_ref(*src), range.clone()),
        more => {
            return Err(ExportError::Replay(format!(
                "{method}: the step applied {} sources",
                more.len()
            )));
        }
    };
    let pruned: Vec<Value> = sink
        .drain()
        .iter()
        .map(|p| node_pruned_json(p, logs))
        .collect();
    // (A proof read from a file may hold cases that the method does not
    // give; they are not part of the proof.  A case that the proof lacks
    // fails below.)
    // The cases in the order of the proof (by name), as Tamarin lists them.
    let mut cases = cases;
    cases.sort_by(|a, b| a.0.cmp(&b.0));
    let mut out_cases = Vec::with_capacity(cases.len());
    for (name, case_sys) in cases {
        let child = node.children.get(&name).ok_or_else(|| {
            ExportError::Replay(format!("{method}: case {name} is not in the proof"))
        })?;
        let case_log = match case_sys.cert_log() {
            Some(l) => logs.share(l.events()),
            None => logs.share(&Events::default()),
        };
        let proof = export_node(ctx, case_sys, child, case_log, sink, step, logs)?;
        out_cases.push(object([("name", name.into()), ("proof", proof)]));
    }
    let mut out = object([
        ("method", method.into()),
        ("goal", goal_json),
        ("srcId", src_id),
        ("log", log),
        ("cases", Value::Array(out_cases)),
        ("pruned", Value::Array(pruned)),
    ]);
    if let Some(stale) = stale {
        out["staleGoal"] = stale;
    }
    if !unfit.is_empty() {
        // The final indices depend on sorting and deduplication at output.
        out["prunedOther"] = json!({ UNFIT_REF: [unfit.start, unfit.end] });
    }
    Ok(out)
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
