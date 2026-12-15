//! The certificate log of a system and the sink its events go to.

use super::*;

/// Where dropped branches are recorded.
#[derive(Debug, Default)]
pub(crate) struct CertSink {
    /// Only source precomputation uses dead-chain markers.
    compact_chains: bool,
    pruned: Mutex<Vec<Pruned>>,
    /// Intern only within a recording pass. Branches often repeat the
    /// same node, unification problem or explanation of a failed step.
    texts: Mutex<tamarin_utils::FastSet<Interned>>,
    /// Keep structured witnesses intact. Re-parsing their text can fail
    /// for deeply nested terms at the JSON parser's recursion limit.
    extras: Mutex<tamarin_utils::FastSet<Arc<Value>>>,
    sources: Mutex<SourceApplications>,
}

/// `value`, or the equal one that `set` has: equal values share one
/// allocation.
fn intern_in<T: Clone + Eq + std::hash::Hash>(
    set: &Mutex<tamarin_utils::FastSet<T>>,
    value: T,
) -> T {
    let mut set = set.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(have) = set.get(&value) {
        return have.clone();
    }
    set.insert(value.clone());
    value
}

/// Each application refines a source afresh. Its rejected cases occupy a
/// contiguous range in `unfit`, even when it rejects every case.
#[derive(Debug, Default)]
struct SourceApplications {
    /// Every source used by this sink, in order of first use.
    used: Vec<usize>,
    /// Source and rejected cases of each application since the last step.
    applied: Vec<(usize, std::ops::Range<usize>)>,
    unfit: Vec<Pruned>,
}

impl CertSink {
    pub fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    pub(in crate::constraint::solver) fn for_source() -> Arc<Self> {
        Arc::new(Self {
            compact_chains: true,
            ..Self::default()
        })
    }

    /// The event `event`, shared with an earlier one of the same text.
    fn intern(&self, event: EventText) -> Arc<EventText> {
        intern_in(&self.texts, Interned(Arc::new(event))).0
    }

    /// The event with the JSON text `text`, shared with an earlier one of
    /// the same text; `make` makes it if there is none.
    fn intern_text(&self, text: String, make: impl FnOnce(String) -> EventText) -> Arc<EventText> {
        {
            let texts = self.texts.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(have) = texts.get(text.as_str()) {
                return have.0.clone();
            }
        }
        self.intern(make(text))
    }

    fn intern_extra(&self, value: Value) -> Arc<Value> {
        intern_in(&self.extras, Arc::new(value))
    }

    fn push(&self, p: Pruned) {
        self.pruned
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(p);
    }

    fn sources(&self) -> std::sync::MutexGuard<'_, SourceApplications> {
        self.sources.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Record which source was applied even when no case survives to carry
    /// a `source` event.
    pub(in crate::constraint::solver) fn note_source(&self, src: usize, rejected: Vec<Pruned>) {
        let mut sources = self.sources();
        if !sources.used.contains(&src) {
            sources.used.push(src);
        }
        let start = sources.unfit.len();
        let end = start + rejected.len();
        sources.unfit.extend(rejected);
        sources.applied.push((src, start..end));
    }

    pub(super) fn take_applied(&self) -> Vec<(usize, std::ops::Range<usize>)> {
        std::mem::take(&mut self.sources().applied)
    }

    pub(super) fn drain_unfit(&self) -> Vec<Pruned> {
        std::mem::take(&mut self.sources().unfit)
    }

    /// During source precomputation the direct drops precede the cases
    /// rejected by applications of other sources.
    pub fn drain(&self) -> Vec<Pruned> {
        let mut all = std::mem::take(&mut *self.pruned.lock().unwrap_or_else(|e| e.into_inner()));
        all.extend(self.drain_unfit());
        all
    }

    pub fn drain_sources(&self) -> Vec<usize> {
        std::mem::take(&mut self.sources().used)
    }
}

/// A chain candidate can fail to unify immediately after insertion of a
/// single edge. The checker tries every direct edge and every destructor
/// from the chain goal itself. Recognize only this suffix, before JSON
/// serialization. Any other event (including store splits or simplification)
/// cancels the candidate and keeps its entire log.
#[derive(Clone, Copy, Debug)]
pub(super) enum ChainStage {
    Goal,
    Destructor,
    Connecting,
    Edge,
    NoUnifier,
}

impl ChainStage {
    pub(super) fn advance(self, ev: &Value) -> Option<Self> {
        use ChainStage::*;
        match (self, ev.get("ev")?.as_str()?) {
            (Goal, "node") if ev.get("variants")?.as_bool() == Some(false) => Some(Destructor),
            (Destructor, "exploitKU" | "requiresKU" | "less") => Some(Destructor),
            (Goal, "chainDirect") | (Destructor, "chainExt") => Some(Connecting),
            (Connecting, "edges") if ev.get("edges")?.as_array()?.len() == 1 => Some(Edge),
            (Edge, "eqs")
                if ev.get("dead")?.as_bool() == Some(true)
                    && ev.get("reason")?.as_str() == Some("noUnifier")
                    && ev.get("unifiers")?.as_array()?.is_empty()
                    && ev.get("later").is_none()
                    && ev.get("k").is_none() =>
            {
                Some(NoUnifier)
            }
            _ => None,
        }
    }
}

/// The event log of one constraint system.
#[derive(Debug, Clone)]
pub(crate) struct CertLog {
    events: Events,
    /// Stage and actual shared prefix through the chain's `solveGoal`.
    chain: Option<(ChainStage, Arc<Events>)>,
    sink: Option<Arc<CertSink>>,
    /// Where the cases of a source that do not fit the goal it is applied to
    /// are recorded (the certificate's `prunedOther`); `sink` when `None`.
    other: Option<Arc<CertSink>>,
    /// The branch was already recorded as dropped.
    dead: bool,
    /// The pending disjunctions of the equation store as last recorded
    /// (`eqDisj`); none recorded means none pending.
    disj: Arc<Vec<Arc<DisjSnap>>>,
    /// The disjunctions that `disj` lists, as the store has them.
    cached_conj: Arc<Vec<crate::tools::equation_store::EqDisj>>,
    /// The substitution of the last `subst` event.
    subst: Option<Arc<crate::tools::equation_store::LNSubst>>,
    /// The domain of the substitution as the `subst` events of this log
    /// state it (the base of the next one's `add` and `del`).
    subst_dom: Arc<std::collections::BTreeSet<LVar>>,
    /// An event of this log (since its last `reset`) holds a term with a
    /// built-in AC or C symbol: a certificate with this log is outside the
    /// fragment, and the log records no detail of the equation store.
    outside: bool,
    /// This is the log of a source case being applied: the case and where
    /// its own log ends.
    app: Option<SourceApp>,
    /// The ids of the nodes being merged (`nodeMerge`) while their rule
    /// equations are posed.
    merging: Option<Vec<LVar>>,
    /// Each merge whose rule equations were left to a split: the merged
    /// ids and the id of the disjunction (for `staleGoal`).
    merges: Vec<(Vec<LVar>, i64)>,
    /// The ground (`why`, `witness`) of the formula about to be inserted,
    /// for its formula event.
    ground: Option<Value>,
    /// An equation between rule instances or facts of different shapes
    /// refuted the branch (the `clash` of its entry).
    clash: Option<Arc<Value>>,
    /// The last listing of each disjunction of the store, under the names
    /// of the variables since (for `from` of `eqDisj`).
    listed: Arc<BTreeMap<i64, Arc<Listing>>>,
    /// The listings of the disjunctions of a source case being applied,
    /// under the names of the live system, until `disjImport` gives them
    /// their ids.
    imports: Arc<BTreeMap<i64, Arc<Listing>>>,
}

/// An alternative of a disjunction as its bindings (the key and the term,
/// as JSON text), sorted.
type Alt = Vec<(String, String)>;

/// The alternatives of a disjunction in the order of a listing.
type Listing = Vec<Alt>;

/// The alternative that the JSON substitution `s` writes.
fn alt_of(s: &Value) -> Option<Alt> {
    let mut alt = s
        .as_array()?
        .iter()
        .map(|b| Some((encode(b.get("v")?), encode(b.get("t")?))))
        .collect::<Option<Alt>>()?;
    alt.sort();
    Some(alt)
}

/// A pending disjunction of the equation store as `eqDisj` lists it: its id,
/// the bindings of each alternative (the variable and the term, as JSON
/// text) in the store's order, and its [`Listing`].
#[derive(Debug, PartialEq)]
pub(super) struct DisjSnap {
    id: i64,
    bindings: Vec<Vec<(String, String)>>,
    listing: Arc<Listing>,
}

impl DisjSnap {
    pub(super) fn new(id: i64, bindings: Vec<Vec<(String, String)>>) -> Self {
        let listing = bindings
            .iter()
            .map(|alt| {
                let mut alt = alt.clone();
                alt.sort();
                alt
            })
            .collect();
        DisjSnap {
            id,
            bindings,
            listing: Arc::new(listing),
        }
    }

    /// The pending disjunction `d` of the equation store.
    fn of(d: &crate::tools::equation_store::EqDisj) -> Self {
        let bindings = d
            .substs
            .iter()
            .map(|s| {
                s.iter()
                    .map(|(v, t)| (encode(&var(v)), encode(&term(t))))
                    .collect()
            })
            .collect();
        Self::new(d.split_id.0, bindings)
    }
}

/// The listing that the JSON list of substitutions `l` writes.
fn listing_of(l: &Value) -> Option<Listing> {
    l.as_array()?.iter().map(alt_of).collect()
}

/// `listing` with the keys of its alternatives renamed by `map` (variable
/// JSON texts): the solver renames the domain of an alternative and keeps
/// its range (local variables) as it is.
fn rename_listing(listing: &Listing, map: &FastMap<String, String>) -> Listing {
    listing
        .iter()
        .map(|alt| {
            let mut alt: Alt = alt
                .iter()
                .map(|(v, t)| (map.get(v).cloned().unwrap_or_else(|| v.clone()), t.clone()))
                .collect();
            alt.sort();
            alt
        })
        .collect()
}

impl CertLog {
    pub fn new(sink: Option<Arc<CertSink>>) -> Self {
        CertLog {
            events: Events::default(),
            chain: None,
            sink,
            other: None,
            dead: false,
            disj: Arc::default(),
            cached_conj: Default::default(),
            subst: None,
            subst_dom: Arc::default(),
            outside: false,
            app: None,
            merging: None,
            merges: Vec::new(),
            ground: None,
            clash: None,
            listed: Arc::default(),
            imports: Arc::default(),
        }
    }

    /// Keep the listings of disjunctions that the event `ev` gives (`eqSimp`,
    /// `node` with `variantsId`, `eqs` with `later`, `disjImport`), and
    /// rename them by a `rename`.  `eqDisj` is kept by [`sync_disj`].
    fn note_listing(&mut self, ev: &Value) {
        match ev.get("ev").and_then(Value::as_str) {
            Some("eqSimp") => {
                let Some(id) = ev.get("id").and_then(Value::as_i64) else {
                    return;
                };
                let listing = match ev.get("removed") {
                    Some(Value::Bool(true)) => None,
                    _ => ev.get("substs").and_then(listing_of),
                };
                let listed = Arc::make_mut(&mut self.listed);
                match listing {
                    Some(l) => listed.insert(id, Arc::new(l)),
                    None => listed.remove(&id),
                };
            }
            Some("node") => {
                if let (Some(id), Some(l)) = (
                    ev.get("variantsId").and_then(Value::as_i64),
                    ev.get("variantSubsts").and_then(listing_of),
                ) {
                    Arc::make_mut(&mut self.listed).insert(id, Arc::new(l));
                }
            }
            Some("eqs") => {
                if let (Some(id), Some(l)) = (
                    ev.get("later").and_then(Value::as_i64),
                    ev.get("unifiers").and_then(listing_of),
                ) {
                    Arc::make_mut(&mut self.listed).insert(id, Arc::new(l));
                }
            }
            Some("disjImport") => {
                let imports = std::mem::take(&mut self.imports);
                for pair in ev
                    .get("ids")
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                {
                    let (Some(case_id), Some(id)) = (
                        pair.get(0).and_then(Value::as_i64),
                        pair.get(1).and_then(Value::as_i64),
                    ) else {
                        continue;
                    };
                    if let Some(l) = imports.get(&case_id) {
                        Arc::make_mut(&mut self.listed).insert(id, l.clone());
                    }
                }
            }
            Some("rename") if !self.listed.is_empty() => {
                let map: FastMap<String, String> = ev
                    .get("map")
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                    .filter_map(|p| Some((p.get(0)?.to_string(), p.get(1)?.to_string())))
                    .collect();
                if map.is_empty() {
                    return;
                }
                for l in Arc::make_mut(&mut self.listed).values_mut() {
                    *l = Arc::new(rename_listing(l, &map));
                }
            }
            _ => {}
        }
    }

    /// The source case whose log is `case` is applied to this system under
    /// the renaming `inst`: the listings of its disjunctions, renamed, wait
    /// for the ids that `disjImport` gives them.
    pub fn stage_import(&mut self, case: &CertLog, inst: &[(LVar, LVar)]) {
        if case.listed.is_empty() {
            self.imports = case.listed.clone();
            return;
        }
        let map: FastMap<String, String> = inst
            .iter()
            .map(|(a, b)| (var(a).to_string(), var(b).to_string()))
            .collect();
        self.imports = Arc::new(
            case.listed
                .iter()
                .map(|(id, l)| (*id, Arc::new(rename_listing(l, &map))))
                .collect(),
        );
    }

    /// The ground of the next formula inserted (`{"why", "witness"}`): its
    /// formula event gets these keys.
    pub fn set_ground(&mut self, ground: Option<Value>) {
        self.ground = ground;
    }

    /// An equation between two rule instances or two facts whose shapes
    /// differ (`{"rules": [l, r]}` or `{"facts": [l, r]}`) refutes the
    /// branch: its dropped entry gets it as `clash`.
    pub(in crate::constraint::solver) fn note_clash(
        &mut self,
        ctx: &crate::constraint::solver::context::ProofContext,
        witness: impl FnOnce() -> Value,
    ) {
        if self.clash.is_none() {
            self.clash = Some(Arc::new(if ctx.cert.as_ref().is_some_and(|s| s.lean) {
                Value::Bool(true)
            } else {
                witness()
            }));
        }
    }

    /// Take the ground [`set_ground`](Self::set_ground) left.
    pub fn take_ground(&mut self) -> Option<Value> {
        self.ground.take()
    }

    /// Nodes `ids` are merged (`None`: the merge's rule equations are posed).
    pub fn set_merging(&mut self, ids: Option<Vec<LVar>>) {
        self.merging = ids;
    }

    /// The rule equations being posed are left to disjunction `id`: noted
    /// with the merge, if one is going on.
    pub fn note_later(&mut self, id: i64) {
        if let Some(ids) = &self.merging {
            self.merges.push((ids.clone(), id));
        }
    }

    /// The merges whose rule equations were left to a split (see
    /// [`note_later`]), oldest first.
    pub fn merges(&self) -> &[(Vec<LVar>, i64)] {
        &self.merges
    }

    pub fn with_other(mut self, other: Arc<CertSink>) -> Self {
        self.other = Some(other);
        self
    }

    /// The sink for source cases that do not fit a goal of this system.
    pub fn other_sink(&self) -> Option<Arc<CertSink>> {
        self.other.clone().or_else(|| self.sink.clone())
    }

    /// Called immediately after recording a chain goal, before any of
    /// its candidates. Clones of this system share that exact prefix.
    pub(in crate::constraint::solver) fn begin_chain(&mut self) {
        if self.app.is_none() && self.sink.as_ref().is_some_and(|s| s.compact_chains) {
            self.chain = Some((ChainStage::Goal, Arc::new(self.events.clone())));
        }
    }

    /// A source branch that fails at the first equation of a chain
    /// extension is represented by the prefix through solveGoal alone.
    pub(in crate::constraint::solver) fn compact_chain_goal(&self) -> bool {
        matches!(self.chain, Some((ChainStage::Goal, _))) && !self.outside && self.clash.is_none()
    }

    pub fn push(&mut self, mut ev: Value) {
        // (decided by the rule of a `node` event; [`shape`] drops the field)
        let no_variants = ev.get("ev").and_then(Value::as_str) == Some("node")
            && ev.get("variants") == Some(&Value::Bool(false));
        self.before_push(&mut ev);
        let make = |text| {
            let e = EventText::new(text, &ev);
            if no_variants {
                e.of_rule_without_variants()
            } else {
                e
            }
        };
        let text = match &self.sink {
            Some(sink) => sink.intern_text(encode(&ev), make),
            None => Arc::new(make(encode(&ev))),
        };
        self.push_text(text);
    }

    /// [`push`](Self::push) of the event `ev` with the events `app` as its
    /// field `app` (which `ev` has as `[]`): the events of an application
    /// of a source case, which go into its `source` event as they are.
    pub fn push_with_app(&mut self, mut ev: Value, app: &[Event]) {
        self.before_push(&mut ev);
        let text = EventText::spliced(&ev, app);
        let text = match &self.sink {
            Some(sink) => sink.intern(text),
            None => Arc::new(text),
        };
        self.push_text(text);
    }

    /// What the log notes of an event `ev` before it is written, and the
    /// event as it is written ([`shape`]).
    fn before_push(&mut self, ev: &mut Value) {
        if let Some((stage, prefix)) = self.chain.take() {
            self.chain = stage.advance(ev).map(|next| (next, prefix));
        }
        self.note_listing(ev);
        shape(ev);
    }

    fn push_text(&mut self, text: Arc<EventText>) {
        // as `collect_outside` reads a term: `"k"` is the kind of its symbol
        if !self.outside && text.builtin() {
            self.outside = true;
        }
        self.events.push(Arc::new(text));
    }

    /// Whether the log records the simplification of the equation store
    /// (`eqSimp`, `eqDisj`, the reason of a dead branch): not once it holds
    /// an unsupported built-in AC or C symbol, whose disjunctions are large and whose
    /// certificate has no proof.
    pub fn store_detail(&self) -> bool {
        !self.outside
    }

    /// The events so far.
    pub fn events(&self) -> &Events {
        &self.events
    }

    /// Start the log of a new proof step.
    pub fn reset(&mut self, step: u64) {
        self.events = Events::default();
        self.chain = None;
        self.restart_deltas();
        self.events
            .push(event_text(&json!({"ev": "step", "id": step})));
        self.dead = false;
        self.outside = false;
        self.app = None;
    }

    /// Unchanged disjunctions share their substitutions across copies of
    /// the store. Compare them before listing them, and list again only
    /// those that changed.
    pub fn sync_store(&mut self, store: &crate::tools::equation_store::EquationStore) {
        if self.cached_conj.as_ref() == &store.conj {
            return;
        }
        let snaps = store
            .conj
            .iter()
            .map(|d| {
                self.cached_conj
                    .iter()
                    .zip(self.disj.iter())
                    .find(|(c, _)| c.split_id == d.split_id)
                    .filter(|(c, _)| *c == d)
                    .map_or_else(|| Arc::new(DisjSnap::of(d)), |(_, snap)| snap.clone())
            })
            .collect();
        self.cached_conj = Arc::new(store.conj.clone());
        self.sync_disj(snaps);
    }

    /// Record the pending disjunctions of the equation store (`conj`) if
    /// they are not the ones recorded last.
    /// An entry of a disjunction listed before gets `from`: for each
    /// alternative, its index in the last listing of the disjunction (`null`
    /// if it has none there, which the solver rules out).
    pub(super) fn sync_disj(&mut self, conj: Vec<Arc<DisjSnap>>) {
        if conj.len() == self.disj.len()
            && conj
                .iter()
                .zip(self.disj.iter())
                .all(|(a, b)| Arc::ptr_eq(a, b) || a == b)
        {
            self.disj = Arc::new(conj);
            return;
        }
        let mut listed = BTreeMap::new();
        let entries = conj
            .iter()
            .map(|d| {
                let mut entry = serde_json::Map::new();
                entry.insert("id".to_owned(), d.id.into());
                if let Some(before) = self.listed.get(&d.id) {
                    // the first place of each alternative
                    let mut at = FastMap::default();
                    for (i, alt) in before.iter().enumerate() {
                        at.entry(alt).or_insert(i);
                    }
                    let from = d
                        .listing
                        .iter()
                        .map(|alt| Value::from(at.get(alt).copied()));
                    entry.insert("from".to_owned(), from.collect());
                }
                listed.insert(d.id, d.listing.clone());
                Value::Object(entry)
            })
            .collect();
        self.disj = Arc::new(conj);
        // the snapshot lists every pending disjunction
        self.listed = Arc::new(listed);
        self.push(object([
            ("ev", "eqDisj".into()),
            ("conj", Value::Array(entries)),
        ]));
    }

    /// Record that the substitution `s` (from [`subst`]) is applied to the
    /// system: always, or (`always` false) if it is not the one the last
    /// `subst` event listed.
    pub fn subst_applied(&mut self, s: &crate::tools::equation_store::LNSubst, always: bool) {
        if !always && self.subst.as_deref() == Some(s) {
            return;
        }
        self.subst = Some(Arc::new(s.clone()));
        let dom: std::collections::BTreeSet<LVar> = s.dom().cloned().collect();
        let add: Vec<Value> = dom.difference(&self.subst_dom).map(var).collect();
        let del: Vec<Value> = self.subst_dom.difference(&dom).map(var).collect();
        self.subst_dom = Arc::new(dom);
        let mut ev = json!({"ev": "subst"});
        if !add.is_empty() {
            ev["add"] = add.into();
        }
        if !del.is_empty() {
            ev["del"] = del.into();
        }
        self.push(ev);
    }

    /// The events written from here on are a log of their own (a proof
    /// step, an application of a source case): the `add` of the next
    /// `subst` event starts from the empty domain.
    fn restart_deltas(&mut self) {
        self.subst_dom = Arc::default();
    }

    pub fn set_sink(&mut self, sink: Option<Arc<CertSink>>) {
        self.sink = sink;
    }

    /// Mark the log as that of an application of a source case whose log
    /// is the first `base` events.
    pub fn set_app(&mut self, src: usize, case: usize, base: usize) {
        self.app = Some(SourceApp { src, case, base });
        self.restart_deltas();
    }

    /// The application of a source case that this log is the log of, and
    /// its events (after the case's log).
    pub fn app_events(&self) -> Option<(SourceApp, Vec<Event>)> {
        let app = self.app?;
        Some((app, self.events.iter().skip(app.base).cloned().collect()))
    }

    /// Record the branch as dropped (once).
    pub fn prune(&mut self, why: &str) {
        self.prune_with(why, Vec::new());
    }

    /// Record the branch as dropped (once), with further fields of the
    /// entry.
    pub fn prune_with(&mut self, why: &str, extra: Vec<(&'static str, Value)>) {
        if self.dead {
            return;
        }
        self.dead = true;
        let mut extra = extra;
        if let Some(clash) = &self.clash
            && !extra.iter().any(|(k, _)| *k == "clash")
        {
            extra.push(("clash", clash.as_ref().clone()));
        }
        if let Some(sink) = &self.sink {
            // The source writer already deduplicates by reason and log
            // identity. Thus all such candidates at one goal share a
            // single marker, including when no candidate is live.
            let (why, events) = match &self.chain {
                Some((ChainStage::NoUnifier, prefix))
                    if sink.compact_chains
                        && self.app.is_none()
                        && why == "eqStore"
                        && extra.is_empty() =>
                {
                    ("deadChain", prefix.as_ref())
                }
                _ => (why, &self.events),
            };
            sink.push(Pruned {
                why: why.to_string(),
                log: events.clone(),
                extra: extra
                    .into_iter()
                    .map(|(k, v)| (k, sink.intern_extra(v)))
                    .collect(),
                app: self.app,
            });
        }
    }
}
