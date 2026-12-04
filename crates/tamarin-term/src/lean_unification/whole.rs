//! Submit equations as a shared graph. Lean counts operands for homogeneous AC
//! systems and checks identity, closed clashes, and incompatible variable-image
//! sizes on the original equation roots.
mod maude_unify;
pub(crate) use maude_unify::{maude_unify, PortReply};
mod maude_variants;
pub(crate) use maude_variants::{module_equations, proved_maude_variants, GaveUp, VariantsReply};
mod packed;
pub(crate) use packed::{unpack_conjunction, Conjunction};
mod reduction;
pub use reduction::reduction_for_convergent_theory;
pub(crate) use reduction::{FamilyCheck, Normality, Reduced, ReductionTable};
mod total;
mod unify_check;
pub(crate) use total::Unifiers;
pub use total::UnifyReplies;
pub(crate) use total::{
    factored_unify, has_match as total_has_match, matches as total_match, unify as total_unify,
    unify_exists as total_unify_exists, FactoredReply,
};
pub(crate) use unify_check::{
    propose as propose_unifiers, Proposal, UnifyCheck, MAX_ROWS as UNIFY_CHECK_ROWS,
};

use super::{sort_word, Error, Theory, WordSlice};
use crate::lean_identity::ShortIdentityTable;
use crate::lterm::sort_of_name;
use crate::lterm::{LNTerm, LVar, Name};
use crate::term::Term;
use crate::vterm::Lit;
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// A request names a few variables and constants: up to this many, a table
/// finds one by comparison rather than by hashing.
pub(super) const SHORT_TABLE: usize = 16;

/// A step of the walk that encodes a term.
enum Visit<'a> {
    Term(&'a LNTerm),
    Finish(u64, u64, usize),
}

/// The buffers of the walk that encodes a term, kept for the next one.
#[derive(Default)]
struct Scratch<'a> {
    work: Vec<Visit<'a>>,
    values: Vec<u64>,
    node: Vec<u64>,
}

#[derive(Default, Clone)]
pub(crate) struct Packet {
    variables: ShortIdentityTable<LVar, SHORT_TABLE>,
    names: ShortIdentityTable<Name, SHORT_TABLE>,
    /// The theory whose fixed ids name the operators of the rows.
    theory: Option<Arc<Theory>>,
    nodes: Nodes,
    equations: Vec<u64>,
}

/// The node rows of a packet, each once, numbered in the order they were
/// added.
#[derive(Default, Clone)]
struct Nodes {
    /// The rows, one after the other.
    words: Vec<u64>,
    /// Where each row starts in `words`; it ends where the next one starts.
    starts: Vec<usize>,
    /// The hash of each row.
    hashes: Vec<u64>,
    /// The last row added with each hash, once there are more rows than a
    /// scan of `hashes` finds quickly; empty before.
    last: FxHashMap<u64, u32>,
    /// For each row, the row added before it with the same hash, kept with
    /// `last`.
    earlier: Vec<u32>,
}

/// Up to this many rows, a row is found by a scan of the hashes.
const SCANNED_ROWS: usize = 64;

impl Nodes {
    fn len(&self) -> usize {
        self.starts.len()
    }

    fn row(&self, id: usize) -> &[u64] {
        let end = self.starts.get(id + 1).copied().unwrap_or(self.words.len());
        &self.words[self.starts[id]..end]
    }

    /// The rows in the order of their numbers.
    fn rows(&self) -> impl Iterator<Item = &[u64]> {
        (0..self.len()).map(|id| self.row(id))
    }

    /// The number of `row`, which is added if it is new.
    fn intern(&mut self, row: &[u64]) -> u64 {
        use std::hash::Hasher;
        let mut hasher = rustc_hash::FxHasher::default();
        hasher.write_usize(row.len());
        for word in row {
            hasher.write_u64(*word);
        }
        let hash = hasher.finish();
        if self.len() <= SCANNED_ROWS {
            for (at, h) in self.hashes.iter().enumerate() {
                if *h == hash && self.row(at) == row {
                    return at as u64;
                }
            }
        } else {
            let mut at = self.last.get(&hash).copied().unwrap_or(u32::MAX);
            while at != u32::MAX {
                if self.row(at as usize) == row {
                    return u64::from(at);
                }
                at = self.earlier[at as usize];
            }
        }
        let id = u32::try_from(self.len()).expect("fewer than 2^32 nodes in a packet");
        self.hashes.push(hash);
        self.starts.push(self.words.len());
        self.words.extend_from_slice(row);
        if self.len() > SCANNED_ROWS {
            if self.last.is_empty() {
                // The rows outgrew the scan: chain every row by its hash.
                for (at, h) in self.hashes.iter().enumerate() {
                    let earlier = self.last.insert(*h, at as u32).unwrap_or(u32::MAX);
                    self.earlier.push(earlier);
                }
            } else {
                let earlier = self.last.insert(hash, id).unwrap_or(u32::MAX);
                self.earlier.push(earlier);
            }
        }
        u64::from(id)
    }
}

impl Packet {
    /// An empty packet whose rows name operators by the ids of `theory`.
    fn over(theory: &Arc<Theory>) -> Self {
        // Room for a request of usual size.
        Self {
            variables: ShortIdentityTable::with_capacity(SHORT_TABLE),
            theory: Some(Arc::clone(theory)),
            nodes: Nodes {
                words: Vec::with_capacity(4 * SCANNED_ROWS),
                starts: Vec::with_capacity(SCANNED_ROWS),
                hashes: Vec::with_capacity(SCANNED_ROWS),
                ..Nodes::default()
            },
            ..Self::default()
        }
    }

    /// An empty block of rows that follows this packet: the same operators,
    /// variables and names, and node rows numbered from 0.
    fn further(&self) -> Self {
        Self {
            variables: self.variables.clone(),
            names: self.names.clone(),
            theory: self.theory.clone(),
            ..Self::default()
        }
    }

    /// The theory whose ids the rows use.
    fn theory(&self) -> Result<&Theory, Error> {
        self.theory.as_deref().ok_or(Error::InvalidStatus(255))
    }

    fn node(&mut self, row: &[u64]) -> u64 {
        self.nodes.intern(row)
    }

    /// Append one term over the operators of the packet's theory and return
    /// its root.
    fn encode_theory(&mut self, term: &LNTerm) -> Option<u64> {
        self.encode_theory_on(term, &mut Scratch::default())
    }

    /// [`Self::encode_theory`] on buffers the caller keeps for its next term.
    fn encode_theory_on<'a>(&mut self, term: &'a LNTerm, scratch: &mut Scratch<'a>) -> Option<u64> {
        let theory = Arc::clone(self.theory.as_ref()?);
        self.encode_term_on(term, &theory, scratch)
    }

    // Children precede their parents in the graph.
    fn encode_term_on<'a>(
        &mut self,
        term: &'a LNTerm,
        theory: &Theory,
        scratch: &mut Scratch<'a>,
    ) -> Option<u64> {
        let Scratch { work, values, node } = scratch;
        work.clear();
        values.clear();
        work.push(Visit::Term(term));
        while let Some(visit) = work.pop() {
            match visit {
                Visit::Finish(kind, symbol, count) => {
                    let start = values.len() - count;
                    node.clear();
                    node.extend([kind, symbol]);
                    node.extend(values.drain(start..));
                    values.push(self.node(node));
                }
                Visit::Term(term) => match term {
                    Term::Lit(lit) => {
                        let (kind, id, sort) = match lit {
                            Lit::Var(v) => (0, self.variables.intern(*v)?, v.sort),
                            Lit::Con(n) => (1, self.names.intern(*n)?, sort_of_name(n)),
                        };
                        if !theory.declares_sort(sort) {
                            return None;
                        }
                        values.push(self.node(&[kind, id, sort_word(sort)]));
                    }
                    Term::App(f, children) => {
                        let width = children.len();
                        let (kind, id) = theory.encode(*f, width)?;
                        work.push(Visit::Finish(kind, id, width));
                        work.extend(children.iter().rev().map(Visit::Term));
                    }
                },
            }
        }
        values.pop()
    }

    /// Everything the total exports read of a request, as one key: the
    /// theory, the node rows in order and the equation roots, each behind its
    /// length.
    fn request_words(&self) -> Result<Box<[u64]>, Error> {
        let theory = self.theory()?;
        let mut words = Vec::with_capacity(
            6 + theory.free().len()
                + self.nodes.words.len()
                + self.nodes.len()
                + self.equations.len(),
        );
        words.extend(theory.words());
        words.push(self.nodes.len() as u64);
        for row in self.nodes.rows() {
            words.push(row.len() as u64);
            words.extend(row);
        }
        words.push(self.equations.len() as u64);
        words.extend(&self.equations);
        Ok(words.into_boxed_slice())
    }

    fn rows(&self) -> Vec<WordSlice> {
        self.nodes.rows().map(WordSlice::new).collect()
    }

    /// The words a single-term request adds to its table: the node rows in
    /// order, each behind its length, and the root.
    fn term_words(&self, root: u64) -> Box<[u64]> {
        let mut words = Vec::with_capacity(2 + self.nodes.words.len() + self.nodes.len());
        words.push(self.nodes.len() as u64);
        for row in self.nodes.rows() {
            words.push(row.len() as u64);
            words.extend(row);
        }
        words.push(root);
        words.into_boxed_slice()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn node_rows_are_numbered_by_first_occurrence_on_both_sides_of_the_scan() {
        let mut nodes = Nodes::default();
        let mut reference: FxHashMap<Vec<u64>, u64> = FxHashMap::default();
        let row = |i: u64| -> Vec<u64> { (0..(i % 5)).map(|k| (i * 7 + k) % 23).collect() };
        for step in 0..600u64 {
            let r = row((step * 13) % 211);
            let next = reference.len() as u64;
            let want = *reference.entry(r.clone()).or_insert(next);
            assert_eq!(nodes.intern(&r), want, "step {step}");
        }
        assert!(nodes.len() > SCANNED_ROWS);
        let mut by_id = vec![Vec::new(); reference.len()];
        for (r, id) in reference {
            by_id[id as usize] = r;
        }
        assert!(nodes.rows().eq(by_id.iter().map(|r| &r[..])));
    }
}

#[cfg(test)]
mod presentation_wire;
