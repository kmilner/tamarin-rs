// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! The `System` sequent — the solver's working state.
//!
//! Port of `Theory.Constraint.System.System` (Theory/Constraint/System.hs).
//! The fields are live solver state:
//! the equation/subterm stores, source-kind/side annotations, the
//! already-grafted source list and the goal/node/edge/formula
//! collections are all read and mutated by the solver during proof search.

use std::cell::Cell;
use std::sync::Arc;

use crate::constraint::constraints::{Edge, Goal, LessAtom, NodeId};
use crate::guarded::Guarded;
use crate::rule::RuleACInst;
use crate::tools::{EquationStore, SubtermStore};
use tamarin_term::lterm::{HasFrees, LVar};

// The pure `System` serializers, mirroring the Haskell children of
// `Theory.Constraint.System`:
//
// - [`mod@dot`]   -> `Theory/Constraint/System/Dot.hs`
// - [`mod@json`]  -> `Theory/Constraint/System/JSON.hs`
// - [`mod@graph`] -> `Theory/Constraint/System/Graph/`
//
// Both the batch `--output-dot`/`--output-json` writers and the interactive
// server's graph routes render through them, which is why they live in the
// theory library rather than in either front end.
pub mod dot;
pub mod graph;
pub mod json;

// =============================================================================
// Prebuilt always-before adjacency
// =============================================================================

/// A prebuilt `alwaysBefore` adjacency map (`rawLessRel`), produced by
/// [`System::build_always_before_adj`] and queried by
/// [`System::always_before_with`]. Hoisting this build out of nested loops
/// turns the per-call O(less+edges+chains) map rebuild into a single build
/// per pass; the queries are pure BFS lookups. The relation is invariant
/// across the inner loops (the system is not mutated mid-pass), so the
/// hoisted result is identical to rebuilding the adjacency on every query.
#[derive(Debug, Clone, Default)]
pub struct PrebuiltAdj {
    adj: tamarin_utils::FastMap<NodeId, Vec<NodeId>>,
}

impl PrebuiltAdj {
    /// The inner `rawLessRel` adjacency (`from -> [to]` successor lists).
    /// Consumers that walk the relation directly (rather than through the
    /// `always_before_with` BFS) take this map so a single build
    /// feeds both query styles. It stores the same relation and preserves
    /// each node's successor order: less atoms, edges, then unsolved chains.
    pub(crate) fn map(&self) -> &tamarin_utils::FastMap<NodeId, Vec<NodeId>> {
        &self.adj
    }
}

/// `alwaysBefore j k` for a fixed list of sources `j` and few targets `k`,
/// over the relation of a [`PrebuiltAdj`]: per target, one search of the
/// reversed relation marks every source that reaches it, instead of a
/// forward search per source.
#[derive(Debug)]
pub(crate) struct ReachingSets {
    /// A dense index for every node of the relation.
    ids: tamarin_utils::FastMap<NodeId, usize>,
    /// The reversed relation over dense indices.
    rev: Vec<Vec<usize>>,
    /// The dense index of each source, `None` for one outside the relation.
    sources: Vec<Option<usize>>,
    /// Per target, [`ReachingSets::row`].
    rows: tamarin_utils::FastMap<NodeId, Vec<bool>>,
}

impl ReachingSets {
    pub(crate) fn new<'a>(
        adj: &PrebuiltAdj,
        sources: impl IntoIterator<Item = &'a NodeId>,
    ) -> Self {
        let mut ids: tamarin_utils::FastMap<NodeId, usize> = tamarin_utils::FastMap::default();
        let mut rev: Vec<Vec<usize>> = Vec::new();
        let mut id = |n: &NodeId, rev: &mut Vec<Vec<usize>>| {
            *ids.entry(*n).or_insert_with(|| {
                rev.push(Vec::new());
                rev.len() - 1
            })
        };
        for (from, tos) in &adj.adj {
            let from = id(from, &mut rev);
            for to in tos {
                let to = id(to, &mut rev);
                rev[to].push(from);
            }
        }
        let sources = sources.into_iter().map(|n| ids.get(n).copied()).collect();
        ReachingSets {
            ids,
            rev,
            sources,
            rows: tamarin_utils::FastMap::default(),
        }
    }

    /// Per source position, whether that source has a path of one or more
    /// steps to `k`. For a source `j != k` this is
    /// [`System::always_before_with`]`(adj, j, k)`.
    pub(crate) fn row(&mut self, k: &NodeId) -> &[bool] {
        let ReachingSets {
            ids,
            rev,
            sources,
            rows,
        } = self;
        rows.entry(*k).or_insert_with(|| {
            let mut reached = vec![false; rev.len()];
            if let Some(&k) = ids.get(k) {
                let mut stack = vec![k];
                while let Some(n) = stack.pop() {
                    for &p in &rev[n] {
                        if !reached[p] {
                            reached[p] = true;
                            stack.push(p);
                        }
                    }
                }
            }
            sources
                .iter()
                .map(|j| j.is_some_and(|j| reached[j]))
                .collect()
        })
    }
}

/// The relation of a [`PrebuiltAdj`] (`rawLessRel`) with its nodes numbered
/// densely, for a pass that asks many `alwaysBefore` questions: a query looks
/// its two node ids up once and searches integer successor lists, marking
/// the nodes it reaches in a reused array instead of a hash set.  It holds
/// the same pairs, so every reachability answer is the same; only the order
/// in which a search visits nodes differs, which no answer depends on.
#[derive(Debug)]
pub(crate) struct DenseBefore {
    /// The dense number of every node of the relation.
    ids: tamarin_utils::FastMap<DenseKey, u32>,
    /// The node of each dense number.
    nodes: Vec<NodeId>,
    /// The successors of node `n` are `succ[start[n]..start[n + 1]]`.
    start: Vec<u32>,
    succ: Vec<u32>,
    /// Search state reused across queries: `mark[n] == epoch` iff the
    /// current search has reached `n`, and the search stack.
    search: std::cell::RefCell<(Vec<u32>, u32, Vec<u32>)>,
}

/// A node id as a [`DenseBefore`] key.  Equality is the node id's; the hash
/// reads the index, the sort and the name's length and end bytes, which equal
/// node ids share, so a probe does not hash the whole name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DenseKey(NodeId);

impl std::hash::Hash for DenseKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let LVar { name, sort, idx } = self.0;
        let bytes = name.as_bytes();
        let first = u64::from(bytes.first().copied().unwrap_or(0));
        let last = u64::from(bytes.last().copied().unwrap_or(0));
        state.write_u64(
            idx ^ ((sort as u64) << 56)
                ^ ((bytes.len() as u64) << 48)
                ^ (first << 40)
                ^ (last << 32),
        );
    }
}

impl DenseBefore {
    /// The relation [`System::build_always_before_adj`] builds: less atoms,
    /// edges and unsolved chains.
    pub(crate) fn new(sys: &System) -> Self {
        let mut ids: tamarin_utils::FastMap<DenseKey, u32> = tamarin_utils::FastMap::default();
        let mut nodes: Vec<NodeId> = Vec::new();
        let mut pairs: Vec<(u32, u32)> = Vec::with_capacity(sys.less_atoms.len() + sys.edges.len());
        let mut id = |n: NodeId| -> u32 {
            *ids.entry(DenseKey(n)).or_insert_with(|| {
                nodes.push(n);
                (nodes.len() - 1) as u32
            })
        };
        for l in &sys.less_atoms {
            pairs.push((id(l.smaller), id(l.larger)));
        }
        for e in &sys.edges {
            pairs.push((id(e.src.0), id(e.tgt.0)));
        }
        for (c, p) in sys.unsolved_chains() {
            pairs.push((id(c.0), id(p.0)));
        }
        let n = nodes.len();
        let mut start = vec![0u32; n + 1];
        for &(a, _) in &pairs {
            start[a as usize + 1] += 1;
        }
        for i in 0..n {
            start[i + 1] += start[i];
        }
        let mut next = start.clone();
        let mut succ = vec![0u32; pairs.len()];
        for &(a, b) in &pairs {
            let slot = &mut next[a as usize];
            succ[*slot as usize] = b;
            *slot += 1;
        }
        DenseBefore {
            ids,
            nodes,
            start,
            succ,
            search: std::cell::RefCell::new((vec![0; n], 0, Vec::new())),
        }
    }

    /// Search from dense node `from`, calling `reached` on every node a path
    /// of one or more steps leads to (once each) until it answers `true`.
    fn search(&self, from: u32, mut reached: impl FnMut(u32) -> bool) -> bool {
        let mut state = self.search.borrow_mut();
        let (mark, epoch, stack) = &mut *state;
        *epoch = epoch.wrapping_add(1);
        if *epoch == 0 {
            mark.fill(0);
            *epoch = 1;
        }
        stack.clear();
        stack.push(from);
        while let Some(n) = stack.pop() {
            let succs =
                &self.succ[self.start[n as usize] as usize..self.start[n as usize + 1] as usize];
            for &m in succs {
                if mark[m as usize] != *epoch {
                    mark[m as usize] = *epoch;
                    if reached(m) {
                        return true;
                    }
                    stack.push(m);
                }
            }
        }
        false
    }

    /// [`System::always_before_with`] over the same relation.
    pub(crate) fn always_before(&self, i: &NodeId, j: &NodeId) -> bool {
        if i == j {
            return true;
        }
        let (Some(&from), Some(&to)) = (self.ids.get(&DenseKey(*i)), self.ids.get(&DenseKey(*j)))
        else {
            return false;
        };
        self.search(from, |m| m == to)
    }

    /// Whether `pred` holds for some node of
    /// `goals::reachable_set_adj(adj, from, false)`: a node other than
    /// `from` that a path of one or more steps from `from` leads to.
    pub(crate) fn any_after(&self, from: &NodeId, mut pred: impl FnMut(&NodeId) -> bool) -> bool {
        let Some(&start) = self.ids.get(&DenseKey(*from)) else {
            return false;
        };
        self.search(start, |m| m != start && pred(&self.nodes[m as usize]))
    }
}

/// Probe-index type for [`System::add_less_indexed`]: maps each stored
/// atom's `(smaller, larger)` pair (the identity key — `LessAtom`'s manual
/// `Eq`/`Ord` in constraints.rs ignore the reason) to the FIRST `less_atoms`
/// index carrying it.
///
/// The map is an *auxiliary* accelerator, not a container swap: the
/// output-bearing `less_atoms` Vec (and its insertion order) is unchanged;
/// only the dedup PROBE goes from O(n) to O(1).  Deliberately NOT a `System`
/// field — a resident index would need invalidation on every `less_atoms`
/// mutation path; instead a caller running many inserts against a
/// stable-between-inserts Vec builds one with [`System::build_less_index`]
/// and passes it by `&mut`.
pub type LessIndex = tamarin_utils::FastMap<LessKey, usize>;

/// A less-atom's `(smaller, larger)` pair as a [`LessIndex`] key.  Equality
/// is that of the two variables; the hash reads only their indices, which
/// equal pairs share, so a probe does not hash the variables' names.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct LessKey(tamarin_term::lterm::LVar, tamarin_term::lterm::LVar);

impl std::hash::Hash for LessKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.idx.hash(state);
        self.1.idx.hash(state);
    }
}

/// Probe index over a goal store, answering `goals.iter().position(|(k, _)|
/// k == g)` without the linear walk.
///
/// Like [`LessIndex`], an auxiliary accelerator a caller builds for a loop of
/// lookups, not a `System` field: the store keeps its insertion order and
/// only the probe changes. The index is valid while the store changes only
/// by appending and by rewriting statuses; [`GoalIndex::sync`] indexes the
/// appended entries. Each goal is filed under a shallow key (see
/// [`GoalIndex::key`]); the positions sharing a key form a chain in
/// ascending order, so the first `==` match on the chain is the first match
/// in the store.
#[derive(Debug, Default)]
pub(crate) struct GoalIndex {
    /// Shallow key to the first and last position of its chain.
    chains: tamarin_utils::FastMap<u64, (usize, usize)>,
    /// `next[p]`: the next position on `p`'s chain, or `usize::MAX`.
    next: Vec<usize>,
}

impl GoalIndex {
    /// Index every entry of `goals`.
    pub(crate) fn new(goals: &[(Goal, GoalStatus)]) -> Self {
        let mut index = GoalIndex::default();
        index.sync(goals);
        index
    }

    /// A hash of cheap parts of `g`: its variant, the index of each node
    /// variable, premise and conclusion indices, the fact tag's variant and
    /// arity, a split's id, a disjunction's length. Equal goals have equal
    /// keys: `Goal`'s derived `Eq` compares every one of these parts (`LVar`'s
    /// `Eq` compares `idx`, `Fact`'s compares the tag and the terms).
    pub(crate) fn key(g: &Goal) -> u64 {
        use tamarin_utils::fx_hash_one;
        let tag = |fa: &crate::fact::LNFact| (std::mem::discriminant(&fa.tag), fa.terms().len());
        match g {
            Goal::Action(i, fa) => fx_hash_one(&(0u8, i.idx, tag(fa))),
            Goal::Chain((c, ci), (p, pi)) => fx_hash_one(&(1u8, c.idx, ci.0, p.idx, pi.0)),
            Goal::Premise((p, pi), fa) => fx_hash_one(&(2u8, p.idx, pi.0, tag(fa))),
            Goal::Split(id) => fx_hash_one(&(3u8, id.0)),
            Goal::Disj(d) => fx_hash_one(&(4u8, d.0.len())),
            Goal::Subterm(pair) => fx_hash_one(&(5u8, pair)),
        }
    }

    /// Index the entries appended to `goals` since the index last saw it.
    pub(crate) fn sync(&mut self, goals: &[(Goal, GoalStatus)]) {
        for (g, _) in &goals[self.next.len()..] {
            self.push(Self::key(g));
        }
    }

    /// Record that the entry at position `self.next.len()` has key `key`.
    pub(crate) fn push(&mut self, key: u64) {
        let pos = self.next.len();
        self.next.push(usize::MAX);
        match self.chains.get_mut(&key) {
            Some((_, last)) => {
                self.next[*last] = pos;
                *last = pos;
            }
            None => {
                self.chains.insert(key, (pos, pos));
            }
        }
    }

    /// `goals.iter().position(|(k, _)| k == g)`, for `key == GoalIndex::key(g)`
    /// and an index that has seen every entry of `goals`.
    pub(crate) fn position(
        &self,
        goals: &[(Goal, GoalStatus)],
        g: &Goal,
        key: u64,
    ) -> Option<usize> {
        debug_assert_eq!(self.next.len(), goals.len(), "GoalIndex out of sync");
        let mut pos = self.chains.get(&key)?.0;
        loop {
            if goals[pos].0 == *g {
                return Some(pos);
            }
            pos = self.next[pos];
            if pos == usize::MAX {
                return None;
            }
        }
    }
}

// =============================================================================
// Source kind / side annotations
// =============================================================================

/// Whether a system arose from raw or refined source-traces. Mirrors
/// Haskell's `SourceKind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Ord, PartialOrd, Hash)]
pub enum SourceKind {
    RawSources,
    RefinedSources,
}

/// Whether the system tracks the LHS or RHS of a diff theory.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Ord, PartialOrd, Hash)]
pub enum Side {
    LHS,
    RHS,
}

// =============================================================================
// System
// =============================================================================

/// The value-carrying core of a [`System`]: the ten fields
/// `subst_system_once` reads/writes.  Split out of `System` so that
/// (a) `System: Deref<Target = SystemContent>` makes every field READ
/// compile unchanged (field reads auto-deref through `.`), and (b) the
/// deliberate ABSENCE of `DerefMut` turns every raw field WRITE into a
/// compile error, forcing each through one of a small, closed set of
/// stamp/cache-maintaining accessors on `System` (`content_mut`,
/// `formulas_mut`, `nodes_mut`, … / the `content_mut_untracked` escape
/// hatch).  A raw write that forgets the stamp/cache bookkeeping no
/// longer type-checks — that is the enforcement pivot for the
/// verified-identity `subst_system` skip.
/// The fields of HS `System` (System.hs) plus the port's own
/// `Arc` wrappers, in a different order from HS's declaration.  Only equality
/// is derived here, which is order-insensitive; HS's ordering chain is spelled
/// out by `compare_systems_up_to_new_vars`, so no order may be derived on this
/// struct.
#[derive(Debug, Default, Clone, PartialEq)]
pub struct SystemContent {
    /// Node id → rule instance providing its conclusion.
    ///
    /// Wrapped in `Arc` for copy-on-write structural sharing: cloning a
    /// `System` (which happens at every proof branch / source-case fork)
    /// only bumps the refcount instead of deep-copying every
    /// `RuleACInst` (the biggest payload — many `LNFact`s / `LNTerm`s).
    /// Mutations go through `Arc::make_mut`, which clones the inner
    /// `Vec` only when the `Arc` is actually shared.  Reads via `Deref`
    /// are unchanged.  `Arc`'s `PartialEq` forwards to the inner `Vec`
    /// (content comparison, not pointer identity), so equality
    /// semantics — critical for goal/case dedup — are preserved.
    pub nodes: Arc<Vec<(NodeId, RuleACInst)>>,
    /// Edges from conclusions to premises.
    pub edges: Vec<Edge>,
    /// `i < j` constraints with reason tags.
    pub less_atoms: Vec<LessAtom>,
    /// Open formula obligations (lemma negations, restrictions, etc.).
    ///
    /// Each element is wrapped in `Arc` for per-element copy-on-write
    /// structural sharing: cloning a `System` (at every proof-branch /
    /// source-case fork) clones a `Vec` of refcounts instead of
    /// deep-copying every `Guarded` tree.  The `Vec` itself is owned per
    /// `System` (no whole-store `make_mut`); a formula is replaced
    /// wholesale (`*slot = Arc::new(new_f)`), so an unchanged formula
    /// keeps its shared `Arc` across a fork.  `Arc<Guarded>`'s
    /// `PartialEq` forwards to the inner `Guarded` (content comparison,
    /// not pointer identity), so dedup / `==` semantics are preserved.
    pub formulas: Vec<Arc<Guarded>>,
    /// Already-solved formulas (for memoisation).  Per-element `Arc` —
    /// see `formulas`.
    pub solved_formulas: Vec<Arc<Guarded>>,
    /// Lemmas / safety assumptions added by `insert_lemma` (mirrors
    /// Haskell's `sLemmas`). These are treated as known-true.
    /// Per-element `Arc` — see `formulas`.
    pub lemmas: Vec<Arc<Guarded>>,
    /// Last-atom constraint, e.g. `last(i)` — at most one per system.
    pub last_atom: Option<NodeId>,
    /// Equation store.
    ///
    /// `Arc`-wrapped for copy-on-write structural sharing (see `nodes`).
    /// Cloned at every proof fork; mutated through `eq_store_mut`.
    ///
    /// Private so writes must use `set_eq_store`, `take_eq_store`, or
    /// `eq_store_mut`, which maintain `subst_stamp`.
    eq_store: Arc<EquationStore>,
    /// Subterm store.
    ///
    /// `Arc`-wrapped for copy-on-write structural sharing (see `nodes`).
    /// Cloned at every proof fork; mutated through `subterm_store_mut`.
    pub subterm_store: Arc<SubtermStore>,
    /// Open goals paired with their current status.
    ///
    /// `Arc`-wrapped for copy-on-write structural sharing (see `nodes`).
    /// Cloned at every proof fork; mutated through `goals_mut`.
    pub goals: Arc<Vec<(Goal, GoalStatus)>>,
}

impl SystemContent {
    /// Compare the fields following `nodes` in Haskell's `System` declaration
    /// order. The exhaustive destructures make additions fail to compile until
    /// their ordering role is decided.
    pub(crate) fn compare_hs_fields_after_nodes(&self, other: &Self) -> std::cmp::Ordering {
        let Self {
            nodes: _,
            edges,
            less_atoms,
            formulas,
            solved_formulas,
            lemmas,
            last_atom,
            eq_store,
            subterm_store,
            goals,
        } = self;
        let Self {
            nodes: _,
            edges: other_edges,
            less_atoms: other_less_atoms,
            formulas: other_formulas,
            solved_formulas: other_solved_formulas,
            lemmas: other_lemmas,
            last_atom: other_last_atom,
            eq_store: other_eq_store,
            subterm_store: other_subterm_store,
            goals: other_goals,
        } = other;
        edges
            .cmp(other_edges)
            .then_with(|| less_atoms.cmp(other_less_atoms))
            .then_with(|| last_atom.cmp(other_last_atom))
            .then_with(|| subterm_store.cmp_hs(other_subterm_store))
            .then_with(|| eq_store.cmp(other_eq_store))
            .then_with(|| formulas.cmp(other_formulas))
            .then_with(|| solved_formulas.cmp(other_solved_formulas))
            .then_with(|| lemmas.cmp(other_lemmas))
            .then_with(|| goals.cmp(other_goals))
    }
}

/// A constraint-solver sequent. The solver mutates this incrementally
/// during proof search.
///
/// Storage choices: the collections HS keeps in a `Data.Map`/`Data.Set` are
/// `Vec`s here (`Goal`/`Guarded`/`RuleACInst` derive no `Ord`), so they hold
/// INSERTION order and lookup is linear.  Swapping in an ordered container is
/// not a free refactor — the stored order reaches the rendered output — so a
/// site needing HS's key order materialises it at the `M.toList`/`S.toList`
/// boundary instead (see [`nodes_in_map_order`]).  `nodes`, `goals`,
/// `eq_store` and `subterm_store` are `Arc`-wrapped for copy-on-write sharing
/// across proof-branch clones, and `formulas`/`solved_formulas`/`lemmas`
/// per element (see the [`SystemContent`] field docs).
#[derive(Debug, Default)]
pub struct System {
    /// The value-carrying content fields (see [`SystemContent`]).
    ///
    /// PRIVATE — this is the enforcement pivot.  Reads reach the fields
    /// via `System: Deref<Target = SystemContent>` (so `sys.nodes` etc.
    /// still work everywhere).  Writes cannot: no code outside this
    /// module can name `system.content`, and there is no `DerefMut`, so
    /// the only reachable mutation path is a stamp/cache-maintaining
    /// accessor on `System`.
    content: SystemContent,
    pub source_kind: Option<SourceKind>,
    pub side: Option<Side>,
    /// Monotonic goal-number counter (`_sNextGoalNr`,
    /// System.hs).  Advanced on every goal insertion (even when
    /// the goal already exists — HS's `insertGoalStatus`
    /// Reduction.hs always `succ`s it).  Each new goal records
    /// the current value as its `GoalStatus.nr`.
    pub next_goal_nr: u64,
    /// Cached max free-var idx across the system.  `None` means
    /// "invalid — lazily recompute on next `bounds_max` call".
    /// Maintained incrementally on additive mutations and
    /// invalidated on mutations that could LOWER the max.
    ///
    /// Excluded from `PartialEq`/`Clone` semantics: two systems with
    /// the same content but different cache state are still equal,
    /// and cloning copies the cached value verbatim.
    ///
    /// Wrapped in `Cell` so `bounds_max(&System)` can populate it
    /// without requiring `&mut System` at every call site.
    pub max_var_idx_cache: Cell<Option<u64>>,
    /// Cached max free-var idx across the NODES component ONLY (the
    /// `sNodes` map: node ids + their `RuleACInst` free vars).  Split
    /// out of `max_var_idx_cache` because the node walk is the dominant
    /// cost of `bounds_max` and the ~82 non-node mutation sites (which
    /// clear the full cache) leave the node component untouched — so
    /// this survives them and spares re-walking the (often large) node
    /// map.  `None` means "invalid — recompute the node component on
    /// next `bounds_max` miss".  Maintained by the node-mutation sites
    /// (invalidate on removal/substitution/rename, bump on additive
    /// push / uniform shift).  Excluded from `PartialEq`/`Clone`
    /// semantics exactly like `max_var_idx_cache`.
    pub node_max_cache: Cell<Option<u64>>,
    /// Value-version of the nine content fields `subst_system_once` reads
    /// (`nodes, edges, last_atom, less_atoms, goals, formulas,
    /// solved_formulas, lemmas, subterm_store`).  A fresh `next_stamp()` on
    /// every VALUE (or order/count) change to any of them, minted by the same
    /// cache-maintenance chokepoints the max-var-idx cache already funnels
    /// every content mutation through (see `bump_content_stamp`).  Powers the
    /// verified-identity `subst_system` skip (reduction.rs).  Excluded from
    /// `PartialEq` and from the case-dedup comparison exactly like the cache
    /// Cells.  `Cell` so read-path bump helpers need no `&mut`.
    /// Private: all access goes through the stamp/marker methods below.
    content_stamp: Cell<u64>,
    /// Value-version of `eq_store.subst`.  Fresh `next_stamp()` on every subst
    /// mutation (bumped inside `eq_store_mut`/`set_eq_store`).  Lives on
    /// `System` (not `EquationStore`) so `EquationStore`'s derived
    /// `PartialEq`/`Eq` — relied on by goal/case dedup — stays untouched.
    subst_stamp: Cell<u64>,
    /// `(content_stamp, subst_stamp)` snapshot at the end of the last
    /// zero-signal `subst_system` invocation; `None` = no verified no-op yet.
    /// While the marker still equals the live stamps, `subst_system` is a
    /// proven total no-op and the whole loop is skipped.  Cloned verbatim (a
    /// clone inherits the parent's verdict until it is itself mutated, which
    /// bumps a stamp and breaks the match).  Excluded from `PartialEq` like
    /// the cache Cells.  Private: readable/writable only through
    /// `subst_marker_matches` / `record_subst_marker` / `clear_subst_marker`.
    subst_applied_marker: Cell<Option<(u64, u64)>>,
    /// What runs of the implied-formulas pass on this system matched, for
    /// the next run to skip (see `solver::implied_record`); dropped by
    /// `cleanup`. Not content: a stale record is detected by the run that
    /// reads it. Cloned verbatim (shared) and excluded from `PartialEq` like
    /// the cache Cells.
    pub(crate) implied_record:
        Option<Arc<crate::constraint::solver::implied_record::ImpliedRecord>>,
    /// The equation-store substitution the last complete `subst_system` pass
    /// applied, when every content field is still a fixed point of it; `None`
    /// when that is not known.  The next pass then applies only the bindings
    /// that differ from it (see `Reduction::subst_system`).
    ///
    /// Set only by that pass, and cleared wherever the system's variables
    /// are renamed or its substitution loses bindings wholesale
    /// (`map_free_with`, `rename_precise_system`, `cleanup`,
    /// [`content_mut`](Self::content_mut), the sources' store restriction),
    /// since a stale record there could name a variable that a later fresh
    /// draw reuses.  Cloned verbatim (a clone has the same content) and
    /// excluded from `PartialEq` like the cache Cells.
    pub(crate) subst_applied: Option<Arc<crate::tools::equation_store::LNSubst>>,
}

// Manual `Clone` — copies the cache value (NOT invalidates).  System
// gets cloned heavily (every prove-step grafts a child); a clone that
// invalidated the cache would defeat the optimisation.
impl Clone for System {
    fn clone(&self) -> Self {
        // Exhaustive destructure of `self` (no `..`): adding a `System` field
        // becomes a compile error here until its clone role is decided,
        // instead of being silently dropped from the clone.
        let System {
            content,
            source_kind,
            side,
            next_goal_nr,
            max_var_idx_cache,
            node_max_cache,
            content_stamp,
            subst_stamp,
            subst_applied_marker,
            implied_record,
            subst_applied,
        } = self;
        Self {
            content: content.clone(),
            source_kind: *source_kind,
            side: *side,
            next_goal_nr: *next_goal_nr,
            // The cache/stamp Cells are COPIED verbatim (NOT invalidated): a
            // clone is content-identical to its parent, so it inherits both
            // stamps AND the marker — if the parent had a verified no-op
            // verdict, the clone legitimately skips too, until the clone is
            // itself mutated (which bumps its own stamp and breaks the match).
            // Globally-unique stamps make cross-lineage aliasing impossible.
            max_var_idx_cache: Cell::new(max_var_idx_cache.get()),
            node_max_cache: Cell::new(node_max_cache.get()),
            content_stamp: Cell::new(content_stamp.get()),
            subst_stamp: Cell::new(subst_stamp.get()),
            subst_applied_marker: Cell::new(subst_applied_marker.get()),
            implied_record: implied_record.clone(),
            subst_applied: subst_applied.clone(),
        }
    }
}

// Manual `PartialEq` — ignores the cache.  Two systems with identical
// content but different cache state (e.g. one freshly cloned, one
// after `bounds_max` populated its cache) must compare equal — see
// `proof_method.rs`'s cleanup-equality check (`let cleaned_input =
// cleanup(sys); ... if cleaned[0] == cleaned_input { return None; }`).
impl PartialEq for System {
    fn eq(&self, other: &Self) -> bool {
        // Exhaustive destructure of `self` (no `..`): adding a `System` field
        // becomes a compile error here until its equality role is decided —
        // either compare it below or bind it to `_` with a reason.
        let System {
            content,
            source_kind,
            side,
            next_goal_nr,
            // DELIBERATELY excluded from equality: two systems with identical
            // content but different cache/stamp state (e.g. one freshly cloned,
            // one after `bounds_max` populated its cache) must compare equal —
            // see `proof_method.rs`'s cleanup-equality check.
            max_var_idx_cache: _,
            node_max_cache: _,
            content_stamp: _,
            subst_stamp: _,
            subst_applied_marker: _,
            implied_record: _,
            subst_applied: _,
        } = self;
        *source_kind == other.source_kind
            && *side == other.side
            && *content == other.content
            && *next_goal_nr == other.next_goal_nr
    }
}

/// Read access to the [`SystemContent`] fields.  Field reads auto-deref
/// through the `.` operator, so ordinary reads such as `sys.nodes` remain
/// direct. The private equation store uses [`System::eq_store`].
///
/// There is DELIBERATELY no `DerefMut`: this is a "smart field container",
/// not a pointer.  Every write must go through a stamp/cache-maintaining
/// accessor on `System` (`content_mut`, `formulas_mut`, `nodes_mut`, … or
/// the `content_mut_untracked` escape hatch) so that forgetting the
/// stamp/cache bookkeeping is a compile error, not a silent skip
/// divergence.  See [`System::content_mut`] for the write path.
impl std::ops::Deref for System {
    type Target = SystemContent;
    #[inline]
    fn deref(&self) -> &SystemContent {
        &self.content
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct GoalStatus {
    /// Whether the goal is currently "loop-marked".
    pub looping: bool,
    /// Whether the goal is already solved (kept for replay).
    pub solved: bool,
    /// Goal creation order (`_gsNr` in HS `GoalStatus`,
    /// System.hs).  Assigned from `System.next_goal_nr` at first
    /// insertion; on re-insertion of an existing goal HS keeps the
    /// `min` (so the original, smaller nr wins — see
    /// `combineGoalStatus`).  `goalNrRanking` (ProofMethod.hs
    /// `sortOn (fst . snd)`) orders goals by this number, NOT by Vec
    /// position.  This is the canonical tie-break within a heuristic
    /// priority class.
    pub nr: u64,
}

impl GoalStatus {
    /// Haskell's `combineGoalStatus`: retain either solved/looping flag and
    /// the oldest goal number. Return whether the stored status changed.
    pub(crate) fn merge_from(&mut self, other: &Self) -> bool {
        let merged = Self {
            solved: self.solved || other.solved,
            looping: self.looping || other.looping,
            nr: self.nr.min(other.nr),
        };
        if *self == merged {
            false
        } else {
            *self = merged;
            true
        }
    }
}

impl PartialOrd for GoalStatus {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// HS derives `Ord GoalStatus` over `_gsSolved`, `_gsNr`, `_gsLoopBreaker`
/// (System.hs).  The port declares `looping` first, so the order is
/// written out here instead of derived.
impl Ord for GoalStatus {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.solved
            .cmp(&other.solved)
            .then_with(|| self.nr.cmp(&other.nr))
            .then_with(|| self.looping.cmp(&other.looping))
    }
}

// =============================================================================
// HS `M.Map` / `Data.Set` iteration order
// =============================================================================

/// `sNodes` in `M.toList` / `M.elems` order, i.e. ascending `NodeId`.
///
/// THE INVARIANT, stated once for all the order helpers: `sNodes` is an
/// `M.Map NodeId RuleACInst` and `sEdges` / `sLessAtoms` are `Data.Set`s
/// (System.hs), `sFormulas` / `sSolvedFormulas` / `sLemmas` are
/// `S.Set LNGuarded` and `sGoals` is an `M.Map Goal GoalStatus`
/// (System.hs), so every HS pass that walks them — through `M.toList`,
/// `M.elems` or `S.toList` — sees them in ascending key/element order.  RS
/// stores all six as `Vec`s in INSERTION order, which carries no map/set
/// semantics: `Reduction::set_nodes` keeps first-occurrence order because that
/// is what decides which rule survives an id collision, and the display-only
/// `compress_system` pass ([`mod@graph::simplify`]) appends its
/// reconnected edges / less-atoms instead of re-inserting them in order.  A
/// port site that needs the HS order therefore has to materialise it at the
/// `M.toList` / `S.toList` boundary — through this function, through
/// [`formulas_in_set_order`], or through [`System::nodes_in_map_order`],
/// [`System::edges_in_set_order`], [`System::less_atoms_in_set_order`],
/// [`System::goals_in_map_order`].
///
/// The orders are the HS instances: `Ord NodeId` is `Ord LVar` = idx, then
/// sort, then name (LTerm.hs); `Edge`'s derived `Ord` is `src` then
/// `tgt` (Constraints.hs); `LessAtom`'s manual `Ord` is
/// `(smaller, larger)`, ignoring the reason tag (Constraints.hs);
/// `Ord Guarded` is derived (Guarded.hs); `Ord Goal` is derived
/// (Constraints.hs), mirrored by [`Goal`]'s own derive.
///
/// Takes a slice rather than a `&System` so a call site holding only
/// `&[(NodeId, RuleACInst)]` shares this one implementation.
pub fn nodes_in_map_order(nodes: &[(NodeId, RuleACInst)]) -> Vec<&(NodeId, RuleACInst)> {
    let mut ordered: Vec<&(NodeId, RuleACInst)> = nodes.iter().collect();
    ordered.sort_by_key(|a| a.0);
    ordered
}

/// One `S.Set LNGuarded` formula store in `S.toList` order — see
/// [`nodes_in_map_order`] for the map/set-order invariant these helpers
/// materialise.
///
/// Takes a slice so that `sFormulas`, `sSolvedFormulas` and `sLemmas` share
/// this one implementation.
pub(crate) fn formulas_in_set_order(formulas: &[Arc<Guarded>]) -> Vec<&Guarded> {
    let mut ordered: Vec<&Guarded> = formulas.iter().map(|f| f.as_ref()).collect();
    ordered.sort();
    ordered
}

/// [`System::node_rule_map`]'s return: a read-only `NodeId → &RuleACInst`
/// index into a system's nodes, standing in for HS's `M.lookup v sNodes`
/// (System.hs) wherever a caller resolves more than one node.
pub type NodeRuleMap<'a> = tamarin_utils::FastMap<&'a NodeId, &'a RuleACInst>;

impl System {
    pub fn empty() -> Self {
        let s = Self::default();
        // A freshly-built System has never had a verified no-op pass: mint
        // fresh, globally-unique stamps (off the reserved-0 sentinel) and
        // start with no marker, so its first `subst_system` runs a full pass.
        s.mint_fresh_stamps();
        s
    }

    // ====== verified-identity subst_system skip: stamp maintenance ======

    /// Mint a fresh `content_stamp`.  Called by every content-mutation
    /// chokepoint (the max-var-idx cache maintenance helpers below, plus
    /// `nodes_mut`/`subterm_store_mut` and the handful of raw-write gap sites
    /// the cache discipline does not cover).  A fresh unique stamp on any
    /// change breaks a stale `subst_applied_marker`, forcing the next
    /// `subst_system` to run rather than skip.  Over-bumping only loses skips;
    /// under-bumping is a soundness bug, so every ambiguous site bumps.
    #[inline]
    pub fn bump_content_stamp(&self) {
        self.content_stamp.set(tamarin_utils::next_stamp());
    }

    /// Mint a fresh `subst_stamp` (called on every `eq_store.subst` mutation
    /// via `eq_store_mut`/`set_eq_store`).
    #[inline]
    pub fn bump_subst_stamp(&self) {
        self.subst_stamp.set(tamarin_utils::next_stamp());
    }

    /// Current `subst_stamp` — the version of this System's eq-store
    /// substitution (every subst mutation mints a fresh one).  Lets callers
    /// key derived-from-σ caches on the subst axis (e.g. `Reduction`'s
    /// `eq_vs_cache`).
    #[inline]
    pub fn subst_stamp(&self) -> u64 {
        self.subst_stamp.get()
    }

    /// True iff the verified-identity marker is set and BOTH stamps still
    /// equal the values it recorded — neither the content nor the eq-store
    /// substitution has been touched since a zero-signal `subst_system`
    /// pass observed this exact state, so re-running the pass is a proven
    /// total no-op.
    #[inline]
    pub fn subst_marker_matches(&self) -> bool {
        self.subst_applied_marker.get() == Some((self.content_stamp.get(), self.subst_stamp.get()))
    }

    /// Record the verified-identity marker at the current stamp pair.
    /// Callable only after a `subst_system` pass that raised zero change
    /// signals: the marker asserts that pass was a total no-op at exactly
    /// this `(content_stamp, subst_stamp)` state.  Any later content/subst
    /// mutation mints a fresh stamp, so the stored pair stops matching —
    /// no explicit invalidation is needed.
    #[inline]
    pub fn record_subst_marker(&self) {
        self.subst_applied_marker
            .set(Some((self.content_stamp.get(), self.subst_stamp.get())));
    }

    /// Drop the verified-identity marker.  For whole-system rewriters
    /// (precise rename) whose eq-store bump alone already breaks the match:
    /// clearing keeps the marker's meaning exact rather than relying on the
    /// stamp mismatch.
    #[inline]
    pub fn clear_subst_marker(&self) {
        self.subst_applied_marker.set(None);
    }

    /// Mint fresh content and subst stamps and clear the marker.  Used at
    /// whole-object construction (`System::empty`) and by the whole-system
    /// `sources.rs` freshen transforms, where a cloned marker must not
    /// survive a wholesale rewrite.
    #[inline]
    pub fn mint_fresh_stamps(&self) {
        self.content_stamp.set(tamarin_utils::next_stamp());
        self.subst_stamp.set(tamarin_utils::next_stamp());
        self.subst_applied_marker.set(None);
    }

    /// Install a new equation store, bumping `subst_stamp`. The private field
    /// makes this the only whole-store assignment path. The store's variables
    /// count towards the max-var index, so its cache is dropped too.
    #[inline]
    pub fn set_eq_store(&mut self, es: Arc<EquationStore>) {
        self.content.eq_store = es;
        self.bump_subst_stamp();
        self.max_var_idx_cache.set(None);
    }

    /// Read the equation store without exposing a writable field.
    #[inline]
    pub fn eq_store(&self) -> &EquationStore {
        &self.content.eq_store
    }

    /// Take the `eq_store` `Arc` out (leaving a `Default` in its place),
    /// bumping `subst_stamp`. This supports the "unwrap → rebuild →
    /// `set_eq_store`" pattern without exposing the field.
    #[inline]
    pub fn take_eq_store(&mut self) -> Arc<EquationStore> {
        self.bump_subst_stamp();
        self.max_var_idx_cache.set(None);
        std::mem::take(&mut self.content.eq_store)
    }

    // ====== content-write choke doors (the enforcement surface) ======

    /// The one CONSERVATIVE content-write door.  Bumps both stamps
    /// (`content_stamp`, `subst_stamp`) and invalidates BOTH max caches, then hands out `&mut SystemContent` for
    /// field-level split borrows.  Over-invalidation loses skips / cache hits,
    /// never correctness.  Prefer a precise accessor on a hot path; use this
    /// everywhere else (notably the interactive graph-render pipeline, which
    /// never runs `subst_system` afterwards so the double bump is free).
    ///
    /// `subst_system_once` and the other whole-system rewriters never use this
    /// (they use `content_mut_untracked`), so its `subst_stamp` bump never
    /// fires mid-skip-window on the hot path.
    #[inline]
    pub fn content_mut(&mut self) -> &mut SystemContent {
        self.bump_content_stamp();
        self.bump_subst_stamp();
        self.max_var_idx_cache.set(None);
        self.node_max_cache.set(None);
        self.subst_applied = None;
        &mut self.content
    }

    /// Raw `&mut SystemContent` with NO stamp bump and NO cache invalidation.
    ///
    /// ONLY for whole-system rewriters that manage the stamps AND both max
    /// caches themselves and whose perf depends on not over-invalidating (they
    /// reassign whole `Arc`s, mint fresh stamps, or track change precisely).
    /// Every other mutation MUST use `content_mut` or a precise accessor.
    ///
    /// The closed set of callers is pinned by the
    /// `content_untracked_callers_are_enumerated` guard test.  A new call site
    /// fails the build until its stamp reasoning is established.  The
    /// subst axis is sealed independently: `eq_store` is private, so every
    /// write path bumps `subst_stamp`.
    ///
    /// VISIBILITY: `pub(crate)`, not `pub` — unnameable from `tamarin-server`
    /// and any other downstream crate (only the tracked `content_mut` door is
    /// `pub`).  The conceptually-tighter `pub(in crate::constraint::solver)` is
    /// illegal here: this inherent method is declared in `impl System` inside
    /// module `crate::constraint::system`, which is a *sibling* (not an
    /// ancestor) of `solver`, and `pub(in …)` may only name an ancestor module.
    /// The guard test's whole-`src` file scan makes the enforced scope equal to
    /// the visibility scope.
    #[inline]
    pub(crate) fn content_mut_untracked(&mut self) -> &mut SystemContent {
        &mut self.content
    }

    /// Bump `content_stamp` and hand out
    /// `&mut Vec<Arc<Guarded>>` for the `formulas` store.  Leaves the max
    /// caches alone: the caller keeps its adjacent `bump_cache_guarded` /
    /// `invalidate_*` so the additive max-cache discipline is unchanged for
    /// these hot formula sites (routing through `content_mut` would INVALIDATE
    /// the max cache on every formula insert — a `bounds_max` regression).
    #[inline]
    pub fn formulas_mut(&mut self) -> &mut Vec<Arc<Guarded>> {
        self.bump_content_stamp();
        &mut self.content.formulas
    }

    /// Bump `content_stamp` and hand out `&mut` to `solved_formulas` (see
    /// [`formulas_mut`](Self::formulas_mut)).
    #[inline]
    pub fn solved_formulas_mut(&mut self) -> &mut Vec<Arc<Guarded>> {
        self.bump_content_stamp();
        &mut self.content.solved_formulas
    }

    /// Normalize and insert an open formula unless either formula store
    /// already contains it. Returns whether the store changed.
    pub fn insert_formula(&mut self, formula: impl Into<Arc<Guarded>>) -> bool {
        let formula = Self::normalize_formula(formula.into());
        if crate::guarded::stores_contains(&self.content.solved_formulas, &formula) {
            return false;
        }
        self.insert_open_formula_normalized(formula)
    }

    /// Normalize and insert into the open store regardless of solved-store
    /// membership. This is the direct set-write operation used when Haskell
    /// updates the two stores independently.
    pub fn insert_open_formula(&mut self, formula: impl Into<Arc<Guarded>>) -> bool {
        let formula = Self::normalize_formula(formula.into());
        self.insert_open_formula_normalized(formula)
    }

    fn insert_open_formula_normalized(&mut self, formula: Arc<Guarded>) -> bool {
        if crate::guarded::stores_contains(&self.content.formulas, &formula) {
            return false;
        }
        self.bump_cache_guarded(&formula);
        self.formulas_mut().push(formula);
        true
    }

    /// Append an already-normalized formula whose absence from both stores
    /// was established by the caller.
    pub(crate) fn push_open_formula_normalized_absent(&mut self, formula: impl Into<Arc<Guarded>>) {
        let formula = formula.into();
        debug_assert!(!crate::guarded::stores_contains(
            &self.content.formulas,
            &formula
        ));
        debug_assert!(!crate::guarded::stores_contains(
            &self.content.solved_formulas,
            &formula
        ));
        self.bump_cache_guarded(&formula);
        self.formulas_mut().push(formula);
    }

    /// Normalize and insert a solved formula unless it is already solved.
    /// Open-store membership is deliberately independent: callers moving a
    /// formula between stores remove the open entry first, while set joins may
    /// preserve membership in both stores.
    pub fn insert_solved_formula(&mut self, formula: impl Into<Arc<Guarded>>) -> bool {
        let formula = Self::normalize_formula(formula.into());
        if crate::guarded::stores_contains(&self.content.solved_formulas, &formula) {
            return false;
        }
        self.bump_cache_guarded(&formula);
        self.solved_formulas_mut().push(formula);
        true
    }

    /// Append an already-normalized solved formula after a caller-owned
    /// membership check.
    pub(crate) fn push_solved_formula_normalized_absent(
        &mut self,
        formula: impl Into<Arc<Guarded>>,
    ) {
        let formula = formula.into();
        debug_assert!(!crate::guarded::stores_contains(
            &self.content.solved_formulas,
            &formula
        ));
        self.bump_cache_guarded(&formula);
        self.solved_formulas_mut().push(formula);
    }

    fn normalize_formula(formula: Arc<Guarded>) -> Arc<Guarded> {
        match crate::guarded::normalise_stored_formula_cow(&formula) {
            Some(normalized) => Arc::new(normalized),
            None => formula,
        }
    }

    /// Clear the open formula store, including every cache/stamp update the
    /// removal requires.
    pub fn clear_formulas(&mut self) {
        if !self.content.formulas.is_empty() {
            self.invalidate_max_var_idx_cache();
            self.formulas_mut().clear();
        }
    }

    /// Clear both formula stores through their tracked write doors.
    pub fn clear_formula_stores(&mut self) {
        self.clear_formulas();
        if !self.content.solved_formulas.is_empty() {
            self.invalidate_max_var_idx_cache();
            self.solved_formulas_mut().clear();
        }
    }

    /// `&mut` to `formulas` with NO stamp bump: the untracked-door analog of
    /// [`formulas_mut`](Self::formulas_mut) for whole-system rewriters
    /// (`subst_system_once`, `rename_precise_system`), which manage
    /// `content_stamp` / the max caches themselves.  Pinned by the
    /// `content_untracked_callers_are_enumerated` guard test.
    #[inline]
    pub(crate) fn formulas_mut_untracked(&mut self) -> &mut Vec<Arc<Guarded>> {
        &mut self.content.formulas
    }

    /// `&mut` to `solved_formulas` with NO stamp bump (see
    /// [`formulas_mut_untracked`](Self::formulas_mut_untracked)).
    #[inline]
    pub(crate) fn solved_formulas_mut_untracked(&mut self) -> &mut Vec<Arc<Guarded>> {
        &mut self.content.solved_formulas
    }

    /// Bump `content_stamp` and hand out `&mut` to `lemmas`
    /// (see [`formulas_mut`](Self::formulas_mut)).
    #[inline]
    pub fn lemmas_mut(&mut self) -> &mut Vec<Arc<Guarded>> {
        self.bump_content_stamp();
        &mut self.content.lemmas
    }

    /// Set `last_atom`, bumping `content_stamp`.  The sanctioned door for the
    /// scattered `last_atom = ..` writes (except the whole-system rewriters,
    /// which use `content_mut_untracked`).  Callers keep any adjacent max-cache
    /// maintenance (`bump_cache_lvar` / `invalidate_*`).
    #[inline]
    pub fn set_last_atom(&mut self, la: Option<NodeId>) {
        self.bump_content_stamp();
        self.content.last_atom = la;
    }

    /// The rule instance at node `v`, if present. Port of HS `nodeRuleSafe`
    /// (System.hs): `M.lookup v sNodes`.
    pub fn node_rule_safe(&self, v: &NodeId) -> Option<&RuleACInst> {
        self.nodes.iter().find(|(id, _)| id == v).map(|(_, r)| r)
    }

    /// Read-only `NodeId → &RuleACInst` index for `.get()` lookups,
    /// replacing a per-lookup linear `nodes.iter().find`.  `or_insert`
    /// keeps the FIRST rule for a given id, matching `find`'s /
    /// `node_rule_safe`'s first-match semantics; `nodes` is unique-keyed,
    /// so the map returns the identical rule the linear scan found.
    pub fn node_rule_map(&self) -> NodeRuleMap<'_> {
        let mut m = tamarin_utils::FastMap::default();
        for (n, r) in self.nodes.iter() {
            m.entry(n).or_insert(r);
        }
        m
    }

    /// `sNodes` in `M.toList` / `M.elems` order — see [`nodes_in_map_order`]
    /// for the map/set-order invariant these three helpers materialise.
    pub fn nodes_in_map_order(&self) -> Vec<&(NodeId, RuleACInst)> {
        nodes_in_map_order(&self.nodes)
    }

    /// `sEdges` in `S.toList` order — see [`nodes_in_map_order`].
    pub fn edges_in_set_order(&self) -> Vec<&Edge> {
        let mut ordered: Vec<&Edge> = self.edges.iter().collect();
        ordered.sort();
        ordered
    }

    /// `sLessAtoms` in `S.toList` order — see [`nodes_in_map_order`].
    pub fn less_atoms_in_set_order(&self) -> Vec<&LessAtom> {
        let mut ordered: Vec<&LessAtom> = self.less_atoms.iter().collect();
        ordered.sort();
        ordered
    }

    /// `sGoals` in `M.toList` order, i.e. ascending `Ord Goal` — see
    /// [`nodes_in_map_order`].
    pub(crate) fn goals_in_map_order(&self) -> Vec<&(Goal, GoalStatus)> {
        let mut ordered: Vec<&(Goal, GoalStatus)> = self.goals.iter().collect();
        ordered.sort_by(|a, b| a.0.cmp(&b.0));
        ordered
    }

    /// Walk the free variables of every Haskell `System` field in record order.
    /// `nodes_done` runs between `sNodes` and the remaining fields so
    /// `rename_precise_system` can retain its node-only identity fast path.
    pub(crate) fn for_each_free_with_node_boundary<S: ?Sized>(
        &self,
        state: &mut S,
        mut visit: impl FnMut(&mut S, &LVar),
        nodes_done: impl FnOnce(&mut S),
    ) {
        for (id, rule) in self.nodes_in_map_order() {
            id.for_each_free(&mut |v| visit(state, v));
            rule.for_each_free(&mut |v| visit(state, v));
        }
        nodes_done(state);
        for e in self.edges_in_set_order() {
            e.for_each_free(&mut |v| visit(state, v));
        }
        for la in self.less_atoms_in_set_order() {
            la.for_each_free(&mut |v| visit(state, v));
        }
        self.last_atom.for_each_free(&mut |v| visit(state, v));
        self.subterm_store.for_each_free(&mut |v| visit(state, v));
        self.eq_store.for_each_free(&mut |v| visit(state, v));
        for store in [&self.formulas, &self.solved_formulas, &self.lemmas] {
            for g in formulas_in_set_order(store) {
                g.for_each_free(&mut |v| visit(state, v));
            }
        }
        for entry in self.goals_in_map_order() {
            entry.for_each_free(&mut |v| visit(state, v));
        }
    }

    /// All `In`- and protocol-premise terms in the system, as
    /// `(node, premise, term-index, term)`. Port of HS `allPrems`
    /// (System.hs).
    ///
    /// ORDER: the node walk is `nodes` INSERTION order, where HS walks
    /// `M.toList sNodes` (ascending `NodeId`).  A caller whose output depends
    /// on the sequence must materialise the map order itself — see
    /// [`nodes_in_map_order`].
    pub fn all_prems(
        &self,
    ) -> Vec<(
        NodeId,
        crate::rule::PremIdx,
        usize,
        tamarin_term::lterm::LNTerm,
    )> {
        let mut out = Vec::new();
        for (i, ru) in self.nodes.iter() {
            for (j, fa) in ru.enumerate_premises() {
                if let Some(ms) = crate::fact::proto_or_in_fact_view(fa) {
                    for (k, m) in ms.into_iter().enumerate() {
                        out.push((*i, j, k, m));
                    }
                }
            }
        }
        out
    }

    /// All unsolved destruction chains, as `(NodeConc, NodePrem)`. Port of HS
    /// `unsolvedChains` (System.hs).
    ///
    /// ORDER: `goals` INSERTION order, where HS walks `M.toList sGoals`
    /// (ascending `Goal`).  A caller that needs the HS sequence sorts the
    /// collected pairs — see `graph::repr::compute_basic_graph_repr`.
    pub fn unsolved_chains(
        &self,
    ) -> impl Iterator<
        Item = (
            crate::constraint::constraints::NodeConc,
            crate::constraint::constraints::NodePrem,
        ),
    > + '_ {
        use crate::constraint::constraints::Goal;
        self.goals.iter().filter_map(|(g, status)| match g {
            Goal::Chain(from, to) if !status.solved => Some((*from, *to)),
            _ => None,
        })
    }

    /// All unsolved action atoms, as `(NodeId, &LNFact)`. Port of HS
    /// `unsolvedActionAtoms` (System.hs).  Same insertion-order
    /// caveat as [`unsolved_chains`](Self::unsolved_chains).
    pub fn unsolved_action_atoms(
        &self,
    ) -> impl Iterator<Item = (NodeId, &crate::fact::LNFact)> + '_ {
        use crate::constraint::constraints::Goal;
        self.goals.iter().filter_map(|(g, status)| match g {
            Goal::Action(i, fa) if !status.solved => Some((*i, fa)),
            _ => None,
        })
    }

    /// HS `allActions` (System.hs): unsolved action goals (`M.toList sGoals`
    /// order), then node actions (`M.toList sNodes` order).
    pub fn all_actions(&self) -> Vec<(NodeId, &crate::fact::LNFact)> {
        self.ordered_actions().collect()
    }

    fn ordered_actions(&self) -> impl Iterator<Item = (NodeId, &crate::fact::LNFact)> {
        let mut goals: Vec<_> = self.unsolved_action_atoms().collect();
        goals.sort();
        goals.into_iter().chain(
            self.nodes_in_map_order()
                .into_iter()
                .flat_map(|(i, ru)| ru.actions.iter().map(move |fa| (*i, fa))),
        )
    }

    /// The actions of [`all_ku_actions`](Self::all_ku_actions) in no
    /// particular order, for callers that only test for one.
    pub fn ku_actions(
        &self,
    ) -> impl Iterator<Item = (NodeId, &crate::fact::LNFact, &tamarin_term::lterm::LNTerm)> + '_
    {
        self.unsolved_action_atoms()
            .chain(
                self.nodes
                    .iter()
                    .flat_map(|(i, ru)| ru.actions.iter().map(move |fa| (*i, fa))),
            )
            .filter(|(_, fa)| fa.is_ku())
            .filter_map(|(i, fa)| fa.terms().first().map(|m| (i, fa, m)))
    }

    /// HS `allKUActions` (System.hs): every `KU(m)` action as
    /// `(node, fact, m)`, unsolved action goals first (`M.toList sGoals`
    /// order), then node actions (`M.toList sNodes` order).
    pub fn all_ku_actions(
        &self,
    ) -> Vec<(NodeId, &crate::fact::LNFact, &tamarin_term::lterm::LNTerm)> {
        self.ordered_actions()
            .filter(|(_, fa)| fa.is_ku())
            .filter_map(|(i, fa)| fa.terms().first().map(|m| (i, fa, m)))
            .collect()
    }

    /// HS `allKDConcs` (System.hs): every `KD(m)` conclusion as
    /// `(node, rule, m)`, in `M.toList sNodes` order.
    pub fn all_kd_concs(&self) -> Vec<(NodeId, &RuleACInst, &tamarin_term::lterm::LNTerm)> {
        self.nodes_in_map_order()
            .into_iter()
            .flat_map(|(i, ru)| {
                ru.conclusions
                    .iter()
                    .filter(|fa| fa.is_kd())
                    .filter_map(move |fa| fa.terms().first().map(|m| (*i, ru, m)))
            })
            .collect()
    }

    /// HS `isLast` (System.hs).
    pub fn is_last(&self, i: &NodeId) -> bool {
        self.last_atom.as_ref() == Some(i)
    }

    /// HS `isInTrace` (System.hs): `i` is a node, the last node, or the
    /// timepoint of an unsolved action.
    pub fn is_in_trace(&self, i: &NodeId) -> bool {
        self.nodes.iter().any(|(n, _)| n == i)
            || self.is_last(i)
            || self.unsolved_action_atoms().any(|(n, _)| n == *i)
    }

    /// All unsolved premise goals, as `(NodePrem, LNFact)`. Port of HS
    /// `unsolvedPremises` (System.hs).  Same insertion-order caveat
    /// as [`unsolved_chains`](Self::unsolved_chains).
    pub fn unsolved_premises(
        &self,
    ) -> Vec<(
        crate::constraint::constraints::NodePrem,
        crate::fact::LNFact,
    )> {
        use crate::constraint::constraints::Goal;
        let mut out = Vec::new();
        for (g, status) in self.goals.iter() {
            if status.solved {
                continue;
            }
            if let Goal::Premise(premidx, fa) = g {
                out.push((*premidx, fa.clone()));
            }
        }
        out
    }

    /// Copy-on-write mutable access to `nodes`.  Clones the inner `Vec`
    /// only if the `Arc` is shared with another `System` (refcount > 1);
    /// otherwise hands out a `&mut` to the existing storage.  Use this
    /// for any in-place mutation of the node list.
    #[inline]
    pub(crate) fn nodes_mut(&mut self) -> &mut Vec<(NodeId, RuleACInst)> {
        // Structural content-mutation choke: any `&mut` node access bumps
        // `content_stamp` (unconditional — `subst_system_once` reassigns
        // `self.sys.nodes` directly, never via `nodes_mut`, so this never
        // over-bumps the pass's own node write; a skip stays valid).
        self.bump_content_stamp();
        Arc::make_mut(&mut self.content.nodes)
    }

    /// Mutate each stored rule while preserving the `System` cache contract.
    /// Intended for presentation transforms in downstream crates, which need
    /// to rewrite node payloads but must not receive unrestricted access to
    /// the cache-sensitive node container.
    pub fn for_each_node_rule_mut(&mut self, mut f: impl FnMut(&mut RuleACInst)) {
        self.invalidate_max_var_idx_cache();
        self.invalidate_node_max_cache();
        for (_, rule) in self.nodes_mut() {
            f(rule);
        }
    }

    /// Copy-on-write mutable access to `goals` (see `nodes_mut`).
    #[inline]
    pub(crate) fn goals_mut(&mut self) -> &mut Vec<(Goal, GoalStatus)> {
        Arc::make_mut(&mut self.content.goals)
    }

    /// Copy-on-write mutable access to `eq_store` (see `nodes_mut`).
    #[inline]
    pub fn eq_store_mut(&mut self) -> &mut EquationStore {
        // Coarse SUBST-axis choke: bump `subst_stamp` on ANY `&mut` eq-store
        // access.  Over-reports on conj-only mutations (safe — lost skips
        // only).  `subst_system_once` never calls this on its read path (it
        // clones `eq_store.subst` once), so a fired skip is never invalidated
        // by the pass's own bookkeeping.
        self.bump_subst_stamp();
        self.max_var_idx_cache.set(None);
        Arc::make_mut(&mut self.content.eq_store)
    }

    /// Copy-on-write mutable access to `subterm_store` (see `nodes_mut`).
    #[inline]
    pub(crate) fn subterm_store_mut(&mut self) -> &mut SubtermStore {
        // Structural content-mutation choke for the subterm store: EVERY
        // subterm mutation (external adds, the conjoin graft, AND
        // `subst_system_once`'s own subterm rewrite) routes through here, so
        // one unconditional bump subsumes the whole subterm enumeration.  It
        // over-bumps `subst_system_once`'s own subterm use — a free over-bump:
        // the bump lands DURING the pass, the marker captures the post-pass
        // stamp, and the next skip still fires if no EXTERNAL write intervened.
        self.bump_content_stamp();
        Arc::make_mut(&mut self.content.subterm_store)
    }

    // ====== max_var_idx_cache maintenance ======

    /// Invalidate the cached max-var-idx hint.  Call on any mutation
    /// that could LOWER the max (substitution applied to the system,
    /// eq-store simp, node removal, ...).  Cheap (single `Cell::set`).
    #[inline]
    pub fn invalidate_max_var_idx_cache(&self) {
        // CONTENT-axis choke (shared with the max-var-idx cache): every
        // value-lowering mutation of the nine fields `subst_system_once` reads
        // already funnels through this call, so bumping `content_stamp` here
        // — plus in the additive `bump_cache_*` helpers below — inherits the
        // max-var cache's proven-complete enumeration of content mutations.
        self.bump_content_stamp();
        self.max_var_idx_cache.set(None);
    }

    // ====== node_max_cache maintenance (nodes-only component) ======

    /// Invalidate the cached node-component max.  Call on any mutation
    /// of `sNodes` that could LOWER the node max (node removal / merge,
    /// substitution applied to node terms, alpha-rename).  Independent
    /// of the full-cache invalidation: the ~82 non-node sites clear only
    /// the full cache and MUST leave this one intact.
    #[inline]
    pub fn invalidate_node_max_cache(&self) {
        self.bump_content_stamp();
        self.node_max_cache.set(None);
    }

    /// Bump the node-component cache for a newly-added node id.  No-op
    /// if invalidated (mirrors `bump_cache_lvar`).
    #[inline]
    pub fn bump_node_max_lvar(&self, v: &tamarin_term::lterm::LVar) {
        if let Some(cur) = self.node_max_cache.get()
            && v.idx > cur
        {
            self.node_max_cache.set(Some(v.idx));
        }
    }

    /// Bump the node-component cache by walking a newly-added node's
    /// rule (mirrors `bump_cache_rule`).  No-op if invalidated.
    #[inline]
    pub fn bump_node_max_rule(&self, r: &crate::rule::RuleACInst) {
        if let Some(cur) = self.node_max_cache.get() {
            let mut m = cur;
            crate::constraint::solver::reduction::bm_rule(r, &mut m);
            if m != cur {
                self.node_max_cache.set(Some(m));
            }
        }
    }

    /// Shared body of the `bump_cache_*` helpers: bump `content_stamp`, then
    /// raise the cached max-var idx to whatever `walk` leaves in its
    /// argument.  No-op on the cache if it is invalidated.
    ///
    /// CONTENT-axis choke (additive): these helpers are called on every
    /// content-growing write (add_node/edge/less/goal, insert_last, ...).
    /// The stamp bump is UNCONDITIONAL — even when the added value's idx is
    /// <= the cached max (numeric no-op), the field still grew, so the
    /// marker must invalidate.
    #[inline]
    fn bump_cache_with(&self, walk: impl FnOnce(&mut u64)) {
        self.bump_content_stamp();
        if let Some(cur) = self.max_var_idx_cache.get() {
            let mut m = cur;
            walk(&mut m);
            if m != cur {
                self.max_var_idx_cache.set(Some(m));
            }
        }
    }

    /// Bump the cache for a newly-added LVar.
    #[inline]
    pub fn bump_cache_lvar(&self, v: &tamarin_term::lterm::LVar) {
        self.bump_cache_with(|m| {
            if v.idx > *m {
                *m = v.idx;
            }
        });
    }

    /// Bump the cache by walking a term.
    #[inline]
    pub fn bump_cache_term(&self, t: &tamarin_term::lterm::LNTerm) {
        self.bump_cache_with(|m| crate::constraint::solver::reduction::bm_term(t, m));
    }

    /// Bump the cache by walking a rule's free vars.
    #[inline]
    pub fn bump_cache_rule(&self, r: &crate::rule::RuleACInst) {
        self.bump_cache_with(|m| crate::constraint::solver::reduction::bm_rule(r, m));
    }

    /// Bump the cache by walking a guarded formula.
    #[inline]
    pub fn bump_cache_guarded(&self, f: &Guarded) {
        self.bump_cache_with(|m| {
            let n = crate::guarded::max_var_idx(f);
            if n > *m {
                *m = n;
            }
        });
    }

    /// Bump the cache by walking a goal.
    #[inline]
    pub fn bump_cache_goal(&self, g: &Goal) {
        self.bump_cache_with(|m| crate::constraint::solver::reduction::bm_goal(g, m));
    }

    /// Add an open goal.  An equal goal already in the store is merged into
    /// (its `looping` flag ORed, its `nr` kept) rather than duplicated — but
    /// the insertion still advances `next_goal_nr`, as HS's does.
    #[cfg(test)]
    pub fn add_goal(&mut self, g: Goal) {
        // HS has a single goal entry point: `insertGoal goal False`
        // (Reduction.hs). `add_goal` is exactly that — defer to
        // `add_goal_with_loop_flag` with `looping = false` so both
        // entry points share one counter-advance / dedup / push path.
        self.add_goal_with_loop_flag(g, false);
    }

    /// `insertGoal` mirror with loop-breaker flag — direct port of
    /// Haskell's `insertGoal goal isLoopBreaker`. Marks the goal's
    /// `looping` field so the smart ranker can deprioritise it.
    ///
    /// Haskell uses `M.insertWith combineGoalStatus`:
    ///   combineGoalStatus (GoalStatus s1 a1 l1) (GoalStatus s2 a2 l2) =
    ///     GoalStatus (s1 || s2) (min a1 a2) (l1 || l2)
    /// — so re-inserting a goal that was previously marked `solved` keeps
    /// it solved.
    ///
    /// The key match is `==` on the goal itself.  For Disj goals that is HS's
    /// Map-key match: both sides bind quantified vars by DeBruijn index (RS's
    /// `BVar::Bound`), so a Disj re-fired across proof
    /// positions is structurally identical to the stored one and merges into
    /// it instead of accumulating a second, `solved=false` copy.
    pub fn add_goal_with_loop_flag(&mut self, g: Goal, looping: bool) {
        self.insert_goal_status(
            g,
            GoalStatus {
                looping,
                ..Default::default()
            },
        );
    }

    /// HS `insertGoalStatus goal status` (Reduction.hs): give `status` the
    /// next goal number and insert it, combining with an existing entry by
    /// `combineGoalStatus`. The number advances even when the goal exists.
    pub fn insert_goal_status(&mut self, g: Goal, status: GoalStatus) {
        let slot = self.goal_position(&g);
        self.insert_goal_status_at(g, status, slot);
    }

    /// Put the goals in `Goal` order, as a stable sort does, and answer
    /// whether no two of them are equal. Goals already strictly ascending
    /// are left as they are (and shared). Statuses travel with their goals.
    pub(crate) fn sort_distinct_goals(&mut self) -> bool {
        if self.goals.windows(2).all(|w| w[0].0 < w[1].0) {
            return true;
        }
        let goals = Arc::make_mut(&mut self.content.goals);
        goals.sort_by(|(g1, _), (g2, _)| g1.cmp(g2));
        !goals.windows(2).any(|w| w[0].0 == w[1].0)
    }

    /// The position of `g` in `goals`, if stored.
    pub(crate) fn goal_position(&self, g: &Goal) -> Option<usize> {
        self.goals.iter().position(|(existing, _)| existing == g)
    }

    /// [`insert_goal_status`](Self::insert_goal_status) with `slot` the
    /// already known [`goal_position`](Self::goal_position) of `g`.
    pub(crate) fn insert_goal_status_at(
        &mut self,
        g: Goal,
        status: GoalStatus,
        slot: Option<usize>,
    ) {
        debug_assert_eq!(slot, self.goal_position(&g));
        let st = GoalStatus {
            nr: self.next_goal_nr,
            ..status
        };
        self.next_goal_nr = self.next_goal_nr.wrapping_add(1);
        if let Some(idx) = slot {
            self.goals_mut()[idx].1.merge_from(&st);
            return;
        }
        self.bump_cache_goal(&g);
        self.goals_mut().push((g, st));
    }

    /// [`insert_goal_status`](Self::insert_goal_status) for each entry in
    /// turn, probing the goal store through one [`GoalIndex`].
    pub(crate) fn insert_goal_statuses<'a>(
        &mut self,
        entries: impl IntoIterator<Item = &'a (Goal, GoalStatus)>,
    ) {
        let mut index = GoalIndex::new(&self.goals);
        for (g, status) in entries {
            let key = GoalIndex::key(g);
            let slot = index.position(&self.goals, g, key);
            self.insert_goal_status_at(g.clone(), status.clone(), slot);
            if slot.is_none() {
                index.push(key);
            }
        }
    }

    /// Insert a new node into the sequent. Replaces an existing entry
    /// for the same id.
    pub fn add_node(&mut self, id: NodeId, rule: RuleACInst) {
        let pos = self.nodes.iter().position(|(k, _)| k == &id);
        if let Some(i) = pos {
            // Rule-replace can LOWER the node max (old rule's max-bearing
            // var may vanish) — invalidate BOTH caches.
            self.invalidate_max_var_idx_cache();
            self.invalidate_node_max_cache();
            self.nodes_mut()[i].1 = rule;
        } else {
            // Pure additive push — bump both the full cache and the
            // node-component cache with the new node's vars.
            self.bump_cache_lvar(&id);
            self.bump_cache_rule(&rule);
            self.bump_node_max_lvar(&id);
            self.bump_node_max_rule(&rule);
            self.nodes_mut().push((id, rule));
        }
    }

    /// Add an edge if not already present.  Low-level raw insert
    /// equivalent of HS `modM sEdges (S.insert e)`.  Callers that mirror
    /// HS's `insertEdges` (Reduction.hs, which runs
    /// `solveFactEqs`) must use `Reduction::insert_edge`; callers that
    /// mirror HS's raw `modM sEdges` (e.g. `exploitPrem InFact` /
    /// `exploitPrem FreshFact`) should use this directly.
    pub fn add_edge(&mut self, e: Edge) {
        if !self.edges.contains(&e) {
            self.bump_cache_lvar(&e.src.0);
            self.bump_cache_lvar(&e.tgt.0);
            self.content.edges.push(e);
        }
    }

    /// Add a `<` atom if not already present (equality ignores reason).
    /// Self-loops (a < a) are degenerate — they produce immediate
    /// contradictions via the cyclic check.  In most cases such a
    /// self-loop arises from subst_system collapsing two distinct
    /// nodes to the same id AFTER a less-atom between them was already
    /// recorded; the resulting `a < a` is a true contradiction.  We
    /// still add it so the contradiction check catches it.
    pub fn add_less(&mut self, l: LessAtom) {
        // HS `insertLess` = `modM sLessAtoms (S.insert l)`. `Data.Set.insert`
        // REPLACES an existing equal element with the new one, and
        // `Eq`/`Ord LessAtom` ignore the reason tag (Constraints.hs),
        // so re-inserting the same `(smaller,larger)` with a DIFFERENT reason
        // OVERWRITES the stored reason (last-wins). A first-occurrence-wins
        // dedup would keep the wrong reason — e.g. a GenKey→Alice ordering
        // added first by fresh-uniqueness (`Fresh`) then by injective-fact
        // monotonicity (`InjectiveFacts`, Simplify.hs in `simpInjectiveFactEqMon`) must end up
        // `InjectiveFacts`, driving the less-edge's graph colour. The reason
        // is metadata for rendering only (read solely by `Dot.hs`/graph
        // simplification); replace in place to preserve iteration order.
        // The overwrite alone bumps no `content_stamp`: `subst_system_once`
        // rewrites only `smaller`/`larger` and carries the reason through
        // (reduction.rs), so a reason-only change cannot turn a proven-no-op
        // skip into an observable one.
        let pos = self.less_atoms.iter().position(|x| *x == l);
        self.put_less(l, pos);
    }

    /// Store `l` at `pos`, the index of the atom equal to it, or append it.
    /// Returns `true` iff it was appended.
    fn put_less(&mut self, l: LessAtom, pos: Option<usize>) -> bool {
        match pos {
            Some(pos) => {
                self.content.less_atoms[pos] = l;
                false
            }
            None => {
                self.bump_cache_lvar(&l.smaller);
                self.bump_cache_lvar(&l.larger);
                self.content.less_atoms.push(l);
                true
            }
        }
    }

    /// Build the pair→first-index probe map over the current `less_atoms`.
    /// `entry().or_insert(i)` records the FIRST index per pair, reproducing
    /// `iter_mut().find`'s first-match choice even in the (non-occurring in
    /// practice — `add_less` is the sole dedup path) case of duplicate
    /// pairs.  `LVar` is interned, so each key clone is a pointer copy.
    pub fn build_less_index(&self) -> LessIndex {
        let mut idx: LessIndex = tamarin_utils::FastMap::default();
        idx.reserve(self.less_atoms.len());
        for (i, la) in self.less_atoms.iter().enumerate() {
            idx.entry(LessKey(la.smaller, la.larger)).or_insert(i);
        }
        idx
    }

    /// O(1) indexed twin of [`add_less`](Self::add_less) for hot insertion
    /// loops (`enforce_fresh_ordering_pass`) that probe the same `less_atoms`
    /// Vec many times per pass.  Semantically identical to `add_less`, using
    /// `idx` (built once via [`build_less_index`]) as the dedup probe instead
    /// of the linear `iter_mut().find`:
    ///   * HIT (pair already present) — overwrite the stored atom IN PLACE at
    ///     its first-match index, preserving position and last-wins reason
    ///     (identical to `add_less`'s `*existing = l`); length unchanged.
    ///   * MISS — bump the var-idx cache, push, and record the new index.
    ///
    /// Returns `true` iff a new atom was pushed (Vec length grew), so the
    /// caller can set `changed`/`red.changed` exactly as
    /// [`Reduction::insert_less`](crate::constraint::solver::reduction) does
    /// via its length compare.  Keeps `idx` coherent with the Vec; the caller
    /// must ensure no OTHER path mutates `less_atoms` between the build and
    /// the last indexed insert (within `enforce_fresh_ordering_pass` the only
    /// mutators are these calls — Maude unifiability queries are read-only).
    pub fn add_less_indexed(&mut self, l: LessAtom, idx: &mut LessIndex) -> bool {
        let key = LessKey(l.smaller, l.larger);
        let len = self.less_atoms.len();
        let appended = self.put_less(l, idx.get(&key).copied());
        if appended {
            idx.insert(key, len);
        }
        appended
    }

    /// Build the `alwaysBefore` adjacency map (`rawLessRel`) underpinning
    /// `alwaysBefore i j` ("True iff `i < j` in every model of the
    /// system"), mirroring Haskell's `Theory.Constraint.System.alwaysBefore`.
    /// `alwaysBefore` is transitive reachability over
    ///   `rawLessRel = sLessAtoms ++ rawEdgeRel`
    /// where
    ///   `rawEdgeRel = sEdges ++ unsolvedChains` (`System.hs`).
    /// **Unsolved chain goals contribute (c.0, p.0) to the less-relation
    /// too** — HS treats an open chain as an implicit edge for purposes
    /// of cycle detection and ordering inference.
    ///
    /// Hoist this build out of loops via [`always_before_with`] so the
    /// relation is built once per pass and queried many times. The
    /// relation depends only on `&self`, never on the `i`/`j` query
    /// arguments.
    pub fn build_always_before_adj(&self) -> PrebuiltAdj {
        let mut adj: tamarin_utils::FastMap<NodeId, Vec<NodeId>> =
            tamarin_utils::FastMap::default();
        for l in &self.less_atoms {
            adj.entry(l.smaller).or_default().push(l.larger);
        }
        for e in &self.edges {
            adj.entry(e.src.0).or_default().push(e.tgt.0);
        }
        // HS-faithful `unsolvedChains` contribution to rawEdgeRel
        // (`System.hs`).
        for (c, p) in self.unsolved_chains() {
            adj.entry(c.0).or_default().push(p.0);
        }
        PrebuiltAdj { adj }
    }

    /// `alwaysBefore i j` against a prebuilt adjacency map (see
    /// [`build_always_before_adj`](Self::build_always_before_adj)). The BFS
    /// reachability over `rawLessRel` is the `alwaysBefore` query itself;
    /// hoisting the adjacency build out is a pure refactor.
    pub fn always_before_with(&self, adj: &PrebuiltAdj, i: &NodeId, j: &NodeId) -> bool {
        // HS `reachableSet [i] lessRel` contains `i` itself
        // (Data/DAG/Simple.hs), so `alwaysBefore sys i i` is `True`.
        if i == j {
            return true;
        }
        let adj = &adj.adj;
        // BFS from i until j.
        let mut frontier: std::collections::VecDeque<NodeId> = std::collections::VecDeque::new();
        let mut visited = tamarin_utils::FastSet::default();
        frontier.push_back(*i);
        visited.insert(*i);
        while let Some(n) = frontier.pop_front() {
            if let Some(nbrs) = adj.get(&n) {
                for nb in nbrs {
                    if nb == j {
                        return true;
                    }
                    if visited.insert(*nb) {
                        frontier.push_back(*nb);
                    }
                }
            }
        }
        false
    }

    /// `insertLemma`: flatten a top-level `Conj` into individual lemma
    /// entries. Mirrors the Haskell `insertLemma` recursion.
    pub fn insert_lemma(&mut self, l: impl Into<Arc<Guarded>>) {
        let l = l.into();
        match l.as_ref() {
            Guarded::Conj(items) => {
                for item in items.iter() {
                    self.insert_lemma(item.clone());
                }
            }
            _ => {
                if !crate::guarded::stores_contains(&self.lemmas, &l) {
                    self.bump_cache_guarded(&l);
                    self.content.lemmas.push(l);
                }
            }
        }
    }

    pub fn insert_lemmas<T: Into<Arc<Guarded>>>(&mut self, ls: impl IntoIterator<Item = T>) {
        for l in ls {
            self.insert_lemma(l);
        }
    }

    /// Direct port of Haskell `isInitialSystem` (`System.hs`):
    ///   isInitialSystem sys =
    ///     null (get sSolvedFormulas sys) && not (member bot (get sFormulas sys))
    /// where `bot = gfalse()`.  Two conditions: no solved formulas yet, and no
    /// gfalse in the formula set.  This is the gate the automatic-search path
    /// (`rankProofMethods`, ProofMethod.hs) uses to decide whether
    /// `insertInduction` is considered. Execution in both search and replay
    /// also requires `canApplyInduction` (ProofMethod.hs), which checks
    /// node/goal emptiness and omits the gfalse check.
    pub fn is_initial(&self) -> bool {
        self.solved_formulas.is_empty()
            && !crate::guarded::stores_contains(&self.formulas, &crate::guarded::gfalse())
    }

    /// Port of Haskell's `cleanup` (`ProofMethod.hs`):
    ///
    /// Resets the system's variable indices and clears the substitution.
    pub fn cleanup(mut self) -> Self {
        // The system leaves the proof step: drop the implied-formulas record,
        // which a system waiting in the proof tree would otherwise hold
        // (it costs memory there and rarely pays once every variable is
        // renamed).
        self.implied_record = None;
        crate::constraint::solver::rename_precise::rename_precise_system(&mut self);
        // The emptied substitution no longer reserves its variables, so a
        // later fresh draw may reuse one: forget what the last pass applied.
        self.subst_applied = None;
        self.eq_store_mut().subst = tamarin_term::subst::Subst::from_list(Vec::new());
        // The subst is inside `bounds_max`'s walk (dom + range,
        // reduction.rs `bounds_max_rest`), so clearing it can LOWER the
        // max free-var idx — while `rename_precise_system` invalidates
        // the cache only when some var was actually remapped.  After an
        // all-identity rename a pre-populated cache would survive with
        // the pre-clear max (stale-high ⇒ fresh idxs minted above HS's).
        // Invalidate so the next `bounds_max` recomputes post-clear.
        self.invalidate_max_var_idx_cache();
        self
    }
}

// =============================================================================
// HasFrees
// =============================================================================

/// `instance HasFrees GoalStatus` (System.hs): a goal status holds
/// no variable, so it folds to nothing and maps to itself.  The `sGoals` walk
/// reaches it through the pair instance (LTerm.hs), which is how HS's
/// `M.Map Goal GoalStatus` instance combines a key with its value
/// (LTerm.hs).
impl HasFrees for GoalStatus {
    fn for_each_free(&self, _f: &mut dyn FnMut(&LVar)) {}

    fn map_free_with(self, _f: &mut dyn FnMut(LVar) -> LVar, _monotone: bool) -> Self {
        self
    }
}

/// `instance HasFrees System` (System.hs).
///
/// The fold visits the thirteen fields of the Haskell record in declaration
/// order (System.hs); the last three — `sNextGoalNr`, `sSourceKind`
/// and `sDiffSystem` — hold no variable.
///
/// The map rebuilds each `Vec`-backed field in its own STORAGE order, where
/// HS re-establishes the container with `S.fromList` / `M.fromList`
/// (LTerm.hs, LTerm.hs).  The port's insertion order is what the
/// solver and the printer read back — `conjoin_system` appends to `formulas`,
/// goal numbers follow the `goals` positions — so a re-sort here would move
/// them.  A caller that wants the Haskell rebuild performs it itself, as
/// `rename_precise_system` does.
///
/// `side` has no counterpart in the non-diff Haskell system and is carried
/// over untouched.
///
/// The epilogue owns the derived state the rewritten fields invalidate: both
/// max-var-idx caches (the map may LOWER a maximum) and every stamp, since a
/// whole-system rewrite can inherit no verified-no-op verdict.  The equation
/// store is rebuilt through `take_eq_store` / `set_eq_store`, the sanctioned
/// write path for that field.
impl HasFrees for System {
    fn for_each_free(&self, f: &mut dyn FnMut(&LVar)) {
        self.for_each_free_with_node_boundary(f, |f, v| f(v), |_| {});
    }

    fn map_free_with(mut self, f: &mut dyn FnMut(LVar) -> LVar, monotone: bool) -> Self {
        let nodes = Arc::unwrap_or_clone(std::mem::take(&mut self.content.nodes));
        self.content.nodes = Arc::new(
            nodes
                .into_iter()
                .map(|(id, rule)| {
                    (
                        id.map_free_with(&mut *f, monotone),
                        rule.map_free_with(&mut *f, monotone),
                    )
                })
                .collect(),
        );
        self.content.edges =
            std::mem::take(&mut self.content.edges).map_free_with(&mut *f, monotone);
        self.content.less_atoms =
            std::mem::take(&mut self.content.less_atoms).map_free_with(&mut *f, monotone);
        self.content.last_atom = self.content.last_atom.map_free_with(&mut *f, monotone);
        let subterm_store = Arc::unwrap_or_clone(std::mem::take(&mut self.content.subterm_store));
        self.content.subterm_store = Arc::new(subterm_store.map_free_with(&mut *f, monotone));
        let eq_store = Arc::unwrap_or_clone(self.take_eq_store());
        self.set_eq_store(Arc::new(eq_store.map_free_with(&mut *f, monotone)));
        self.content.formulas =
            std::mem::take(&mut self.content.formulas).map_free_with(&mut *f, monotone);
        self.content.solved_formulas =
            std::mem::take(&mut self.content.solved_formulas).map_free_with(&mut *f, monotone);
        self.content.lemmas =
            std::mem::take(&mut self.content.lemmas).map_free_with(&mut *f, monotone);
        let goals = Arc::unwrap_or_clone(std::mem::take(&mut self.content.goals));
        self.content.goals = Arc::new(goals.map_free_with(&mut *f, monotone));
        self.invalidate_node_max_cache();
        self.invalidate_max_var_idx_cache();
        self.mint_fresh_stamps();
        self.subst_applied = None;
        self
    }
}

// =============================================================================
// `formulaToSystem` — port of the `Theory.Constraint.System.formulaToSystem`
// entry point used by `Theory.Proof.proveLemma`.
// =============================================================================

/// Build the initial constraint system that has to be proven to show
/// the given lemma formula holds modulo `restrictions`.
///
/// - `AllTraces` lemmas are *negated* (we look for a counterexample).
/// - `ExistsTrace` lemmas are kept as-is.
/// - Non-safety restrictions are conjoined into the formula.
/// - Safety restrictions are inserted as known-true lemmas.
pub fn formula_to_system(
    restrictions: Vec<Guarded>,
    source_kind: SourceKind,
    trace_quantifier: crate::theory::TraceQuantifier,
    fm: &Guarded,
) -> System {
    let (safety, other): (Vec<_>, Vec<_>) = restrictions
        .into_iter()
        .map(Arc::new)
        .partition(|restriction| crate::guarded::is_safety_formula(restriction));
    formula_to_system_partitioned(&safety, &other, source_kind, trace_quantifier, fm)
}

/// [`formula_to_system`] for contexts that have already partitioned their
/// immutable restrictions once.
pub fn formula_to_system_partitioned(
    safety_restrictions: &[Arc<Guarded>],
    other_restrictions: &[Arc<Guarded>],
    source_kind: SourceKind,
    trace_quantifier: crate::theory::TraceQuantifier,
    fm: &Guarded,
) -> System {
    use crate::guarded::{gconj, gnot};
    use crate::theory::TraceQuantifier;

    let mut sys = System::empty();
    sys.source_kind = Some(source_kind);
    // Negate AllTraces lemmas; keep ExistsTrace as-is.
    let gf1 = match trace_quantifier {
        TraceQuantifier::ExistsTrace => fm.clone(),
        TraceQuantifier::AllTraces => gnot(fm),
    };
    // Conjoin non-safety restrictions.
    let mut conj_items = vec![gf1];
    conj_items.extend(
        other_restrictions
            .iter()
            .map(|restriction| (**restriction).clone()),
    );
    let gf2 = gconj(conj_items);
    sys.insert_formula(gf2);
    // Safety restrictions are added as known-true lemmas.
    sys.insert_lemmas(safety_restrictions.iter().cloned());
    sys
}

#[cfg(test)]
#[path = "system_tests.rs"]
mod tests;
