// Currently GPL 3.0; see README.md for licensing details.

//! Semi-naive matching for `insert_implied_formulas_pass` (CR-rule *S_∀*).
//!
//! Every run of the pass enumerates every assignment of the system's actions
//! to the action guards of every universal it instantiates, and adds each
//! instance that is in neither formula store. A system remembers what runs
//! on it matched in an [`ImpliedRecord`]: per universal, the instance of
//! assignments it enumerated (its *leaves*), with the actions each used, and
//! the actions present when it was last enumerated.
//!
//! A run skips an assignment exactly when its universal is recorded and every
//! action it uses equals one present when the universal was last enumerated.
//! The recorded leaves cover every such assignment, and each builds the
//! instance recorded for it:
//!
//! - matching reads only the guards, the actions and the algebra, and the
//!   instance only the matcher, the universal and its other guards. The
//!   binders a run gives the universal differ between runs (they are drawn
//!   above the system's variables, `bounds_max`) but only by an
//!   order-preserving renaming, which every step respects; a leaf that
//!   still mentions a binder is not reproducible, so a universal with such
//!   a leaf is never skipped ([`RecordedUniversal::exact`]).
//! - before skipping anything for a universal the run checks that every
//!   leaf it would skip is in one of the formula stores, so none of the
//!   skipped assignments would add anything: the run adds the same
//!   instances in the same order. If one is missing, the universal is
//!   enumerated in full.
//!
//! The check makes the record safe whatever happened to the system since:
//! nothing relies on the stores only growing.
//!
//! A record serves the runs of one proof step: `System::cleanup` drops it,
//! so that the systems waiting in the proof tree do not hold one.

use crate::constraint::constraints::NodeId;
use crate::fact::LNFact;
use crate::guarded::Guarded;
use std::sync::{Arc, OnceLock};

/// One leaf: an assignment's instance and the actions it used, as slots of
/// the [`ActionTable`], in guard order.
#[derive(Debug)]
pub(crate) struct Leaf {
    /// The instance, in the allocation of an equal stored formula when the
    /// run that built it found one.
    pub instance: Arc<Guarded>,
    pub slots: Box<[u32]>,
    /// A stored formula equal to `instance` in another allocation, once one
    /// was found: while a system's stores hold this allocation, the instance
    /// is stored there.
    pub stored: OnceLock<Arc<Guarded>>,
}

impl Leaf {
    /// A leaf for `instance`, given the stored formula equal to it if any.
    pub(crate) fn new(instance: &Guarded, slots: Box<[u32]>, stored: Option<Arc<Guarded>>) -> Self {
        Leaf {
            instance: stored.unwrap_or_else(|| Arc::new(instance.clone())),
            slots,
            stored: OnceLock::new(),
        }
    }
}

/// Every action a run on this lineage saw, each at a fixed slot.
#[derive(Debug, Clone, Default)]
pub(crate) struct ActionTable {
    actions: Vec<(NodeId, LNFact)>,
}

/// The slots of an [`ActionTable`] by node, built when an action is not
/// at its last position.
#[derive(Default)]
struct ByNode(Option<tamarin_utils::FastMap<NodeId, Vec<u32>>>);

impl ByNode {
    fn find(&mut self, table: &ActionTable, i: &NodeId, fa: &LNFact) -> Option<u32> {
        let index = self.0.get_or_insert_with(|| {
            let mut index: tamarin_utils::FastMap<NodeId, Vec<u32>> = Default::default();
            for (slot, (j, _)) in table.actions.iter().enumerate() {
                index.entry(*j).or_default().push(slot as u32);
            }
            index
        });
        index
            .get(i)?
            .iter()
            .copied()
            .find(|&s| table.actions[s as usize].1 == *fa)
    }

    fn pushed(&mut self, i: NodeId, slot: u32) {
        if let Some(index) = &mut self.0 {
            index.entry(i).or_default().push(slot);
        }
    }
}

impl ActionTable {
    fn push(&mut self, i: NodeId, fa: LNFact) -> u32 {
        let slot = self.actions.len() as u32;
        self.actions.push((i, fa));
        slot
    }
}

/// A set of slots.
#[derive(Debug, Clone, Default, PartialEq)]
pub(crate) struct Slots(Vec<u64>);

impl Slots {
    fn insert(&mut self, slot: u32) {
        let (word, bit) = (slot as usize / 64, slot % 64);
        if self.0.len() <= word {
            self.0.resize(word + 1, 0);
        }
        self.0[word] |= 1 << bit;
    }

    fn contains(&self, slot: u32) -> bool {
        self.0
            .get(slot as usize / 64)
            .is_some_and(|w| w & (1 << (slot % 64)) != 0)
    }
}

#[derive(Debug)]
pub(crate) struct RecordedUniversal {
    /// The formula as stored, before opening.
    pub formula: Arc<Guarded>,
    /// The leaves, which include one for every assignment over `seen`.
    pub chunks: Vec<Arc<[Leaf]>>,
    /// The actions present when this universal was last enumerated.
    pub seen: Arc<Slots>,
    /// No leaf mentions one of the binders of the run that built it, so
    /// the leaves are what a later run builds.
    pub exact: bool,
}

/// What runs of the implied-formulas pass on a system matched.
#[derive(Debug)]
pub struct ImpliedRecord {
    table: Arc<ActionTable>,
    /// The slot of each action of the last run, in order.
    last_slots: Vec<u32>,
    universals: Vec<RecordedUniversal>,
}

/// The allocations of a system's stored formulas, to find a leaf's
/// [`Leaf::stored`] formula in O(1).
struct StoreIndex<'a> {
    formulas: &'a [Arc<Guarded>],
    solved_formulas: &'a [Arc<Guarded>],
    allocations: tamarin_utils::FastSet<*const Guarded>,
}

impl StoreIndex<'_> {
    /// Whether `leaf`'s instance is stored.
    fn holds(&self, leaf: &Leaf) -> bool {
        if self.allocations.contains(&Arc::as_ptr(&leaf.instance)) {
            return true;
        }
        if let Some(stored) = leaf.stored.get()
            && self.allocations.contains(&Arc::as_ptr(stored))
        {
            return true;
        }
        match find_stored(self.formulas, self.solved_formulas, &leaf.instance) {
            Some(stored) => {
                let _ = leaf.stored.set(stored);
                true
            }
            None => false,
        }
    }
}

/// A formula of either store equal to `g`, as `stores_contains` looks for one.
pub(crate) fn find_stored(
    formulas: &[Arc<Guarded>],
    solved_formulas: &[Arc<Guarded>],
    g: &Guarded,
) -> Option<Arc<Guarded>> {
    formulas
        .iter()
        .chain(solved_formulas)
        .find(|f| ***f == *g)
        .cloned()
}

/// One run of the pass against a system's record.
pub(crate) struct RecordRun<'a> {
    previous: Option<&'a ImpliedRecord>,
    /// The previous table, extended with this run's new actions; `None`
    /// without a previous record, when the slots are the positions of the
    /// actions and the table is built only if the run is recorded.
    table: Option<Arc<ActionTable>>,
    /// The slot of each current action.
    pub slots: Vec<u32>,
    present: Arc<Slots>,
    stores: Option<StoreIndex<'a>>,
    /// `is_new` per current action and the tags of the new ones, for the
    /// last `seen` set asked about (all universals usually share one).
    novelty: Option<(Arc<Slots>, Arc<Novelty>)>,
    universals: Vec<RecordedUniversal>,
}

/// Which current actions a universal's leaves do not cover.
pub(crate) struct Novelty {
    pub is_new: Vec<bool>,
    pub new_tags: tamarin_utils::FastSet<crate::fact::FactTag>,
}

/// How a run treats one universal: the leaves it carries over and which
/// actions are new, or a full enumeration.
pub(crate) struct Plan {
    pub carried: Vec<Arc<[Leaf]>>,
    pub novelty: Option<Arc<Novelty>>,
}

impl<'a> RecordRun<'a> {
    pub(crate) fn new(
        previous: Option<&'a ImpliedRecord>,
        actions: &[(NodeId, &LNFact)],
        formulas: &'a [Arc<Guarded>],
        solved_formulas: &'a [Arc<Guarded>],
    ) -> Self {
        // A table grown well past the actions now present (substitution
        // rewrites actions, each rewrite takes a new slot) costs more to
        // carry than starting over.
        let previous = previous.filter(|r| r.table.actions.len() <= 2 * actions.len() + 64);
        let Some(previous_record) = previous else {
            let mut present = Slots::default();
            for k in 0..actions.len() as u32 {
                present.insert(k);
            }
            return RecordRun {
                previous: None,
                table: None,
                slots: (0..actions.len() as u32).collect(),
                present: Arc::new(present),
                stores: None,
                novelty: None,
                universals: Vec::new(),
            };
        };
        let mut table = previous_record.table.clone();
        let mut by_node = ByNode::default();
        let mut slots = Vec::with_capacity(actions.len());
        let mut present = Slots::default();
        for (k, (i, fa)) in actions.iter().enumerate() {
            // Actions mostly keep their positions between runs.
            let at_same_position = previous_record.last_slots.get(k).copied().filter(|&s| {
                let (j, fb) = &table.actions[s as usize];
                j == i && fb == *fa
            });
            let slot = match at_same_position.or_else(|| by_node.find(&table, i, fa)) {
                Some(slot) => slot,
                None => {
                    let slot = Arc::make_mut(&mut table).push(*i, (*fa).clone());
                    by_node.pushed(*i, slot);
                    slot
                }
            };
            slots.push(slot);
            present.insert(slot);
        }
        let stores = Some(StoreIndex {
            formulas,
            solved_formulas,
            allocations: formulas
                .iter()
                .chain(solved_formulas)
                .map(Arc::as_ptr)
                .collect(),
        });
        RecordRun {
            previous,
            table: Some(table),
            slots,
            present: Arc::new(present),
            stores,
            novelty: None,
            universals: Vec::new(),
        }
    }

    /// Whether this run continues a record.
    pub(crate) fn continues(&self) -> bool {
        self.previous.is_some()
    }

    /// How to enumerate `formula`, about to be instantiated by this run.
    pub(crate) fn plan(&mut self, formula: &Arc<Guarded>, actions: &[(NodeId, &LNFact)]) -> Plan {
        let full = Plan {
            carried: Vec::new(),
            novelty: None,
        };
        let (Some(previous), Some(stores)) = (self.previous, &self.stores) else {
            return full;
        };
        let Some(recorded) = previous
            .universals
            .iter()
            .find(|u| Arc::ptr_eq(&u.formula, formula))
            .or_else(|| previous.universals.iter().find(|u| *u.formula == **formula))
        else {
            return full;
        };
        if !recorded.exact {
            return full;
        }
        // The leaves to skip are those over actions both seen then and
        // present now; each must be stored. The others are dropped: their
        // assignments are enumerated again if their actions are present.
        let present = self.present.clone();
        let live = |leaf: &Leaf| {
            leaf.slots
                .iter()
                .all(|&s| recorded.seen.contains(s) && present.contains(s))
        };
        let mut carried = Vec::with_capacity(recorded.chunks.len());
        for chunk in &recorded.chunks {
            let mut all_live = true;
            for leaf in chunk.iter() {
                if !live(leaf) {
                    all_live = false;
                } else if !stores.holds(leaf) {
                    return full;
                }
            }
            if all_live {
                carried.push(chunk.clone());
            } else {
                let kept: Vec<Leaf> = chunk
                    .iter()
                    .filter(|leaf| live(leaf))
                    .map(|leaf| Leaf {
                        instance: leaf.instance.clone(),
                        slots: leaf.slots.clone(),
                        stored: leaf.stored.clone(),
                    })
                    .collect();
                if !kept.is_empty() {
                    carried.push(kept.into());
                }
            }
        }
        let novelty = match &self.novelty {
            Some((seen, novelty))
                if Arc::ptr_eq(seen, &recorded.seen) || **seen == *recorded.seen =>
            {
                novelty.clone()
            }
            _ => {
                let is_new: Vec<bool> = self
                    .slots
                    .iter()
                    .map(|&s| !recorded.seen.contains(s))
                    .collect();
                let new_tags = actions
                    .iter()
                    .zip(&is_new)
                    .filter(|(_, new)| **new)
                    .map(|((_, fa), _)| fa.tag)
                    .collect();
                let novelty = Arc::new(Novelty { is_new, new_tags });
                self.novelty = Some((recorded.seen.clone(), novelty.clone()));
                novelty
            }
        };
        Plan {
            carried,
            novelty: Some(novelty),
        }
    }

    /// Record that `formula` was enumerated: `carried` from its plan and the
    /// leaves the walk `visited`, of which `exact` says whether all are
    /// reproducible.
    pub(crate) fn enumerated(
        &mut self,
        formula: &Arc<Guarded>,
        mut chunks: Vec<Arc<[Leaf]>>,
        visited: Vec<Leaf>,
        exact: bool,
    ) {
        if !visited.is_empty() {
            chunks.push(visited.into());
        }
        // Merge small chunks so that the chunk list stays short.
        if chunks.len() > 8 {
            let merged: Vec<Leaf> = chunks
                .iter()
                .flat_map(|c| c.iter())
                .map(|leaf| Leaf {
                    instance: leaf.instance.clone(),
                    slots: leaf.slots.clone(),
                    stored: leaf.stored.clone(),
                })
                .collect();
            chunks = vec![merged.into()];
        }
        self.universals.push(RecordedUniversal {
            formula: formula.clone(),
            chunks,
            seen: self.present.clone(),
            exact,
        });
    }

    /// The record of this run. Recorded universals this run did not
    /// instantiate keep their entries while `kept` (an unstable run leaves
    /// out the universals with existentials).
    pub(crate) fn finish(
        mut self,
        actions: &[(NodeId, &LNFact)],
        kept: impl Fn(&Arc<Guarded>) -> bool,
    ) -> ImpliedRecord {
        if let Some(previous) = self.previous {
            for u in &previous.universals {
                if kept(&u.formula)
                    && !self
                        .universals
                        .iter()
                        .any(|v| Arc::ptr_eq(&v.formula, &u.formula) || *v.formula == *u.formula)
                {
                    self.universals.push(RecordedUniversal {
                        formula: u.formula.clone(),
                        chunks: u.chunks.clone(),
                        seen: u.seen.clone(),
                        exact: u.exact,
                    });
                }
            }
        }
        let table = self.table.unwrap_or_else(|| {
            let mut table = ActionTable::default();
            for (i, fa) in actions {
                table.push(*i, (*fa).clone());
            }
            Arc::new(table)
        });
        ImpliedRecord {
            table,
            last_slots: self.slots,
            universals: self.universals,
        }
    }
}

#[cfg(test)]
#[path = "implied_record_tests.rs"]
mod tests;
