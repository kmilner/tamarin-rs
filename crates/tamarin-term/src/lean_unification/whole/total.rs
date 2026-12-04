//! Shared term graph and substitution packets for the verified references.
//! Matches retain literal input variables. Unifier and variant witnesses share
//! a fresh namespace within each returned substitution.
use super::{Packet, SHORT_TABLE};
use crate::function_symbols::FunSym;
use crate::lean_identity::ShortIdentityTable;
use crate::lean_unification::{
    initialize, sort_word, subsort, Error, MatchRows, Outcome, Substitutions, Theory, Watch,
    WordSlice, LEAN_THREAD,
};
use crate::lterm::sort_of_name;
use crate::lterm::{LNTerm, LSort, LVar};
use crate::rewriting::Equal;
use crate::term::{f_app, Term};
use crate::unifier_presentation::ArmView;
use crate::vterm::Lit;
use rustc_hash::{FxHashMap, FxHashSet};
use tamarin_utils::cancellation;

use std::sync::Arc;
use tamarin_algebra_sys::{
    tamarin_lean_name_unifiers, tamarin_lean_self_name_unifiers,
    tamarin_lean_theory_factored_unify, tamarin_lean_theory_match,
    tamarin_lean_theory_match_exists, tamarin_lean_theory_unify, tamarin_lean_theory_unify_exists,
};

/// The replies of the total unifier, of its existence export and of the
/// naming export, alone or on the proposal of the algebra library, keyed by
/// the words of the request.
///
/// A request packet names variables and constants by the order of their
/// first occurrence, and operators by the fixed ids of the session's theory,
/// so two requests that differ only in the names of variables and constants
/// are the same words, and each export, a function of the words alone, gives
/// them the same reply. A stored reply is therefore the reply the export
/// would give again, and it is stored as the words the export returned: each
/// request reads a stored family through its own tables. An existence reply
/// says nothing about the members of the family and is only ever read back
/// as an existence reply.
#[derive(Default)]
pub struct UnifyReplies {
    families: std::sync::Mutex<FxHashMap<Box<[u64]>, std::sync::Arc<[u64]>>>,
    exists: std::sync::Mutex<FxHashMap<Box<[u64]>, bool>>,
    names: std::sync::Mutex<FxHashMap<Box<[u64]>, std::sync::Arc<[u64]>>>,
    /// The tables of the naming export for the proposals of the algebra
    /// library, or `None` where it proposed none the export took.
    self_names: std::sync::Mutex<FxHashMap<Box<[u64]>, Option<std::sync::Arc<[u64]>>>>,
    /// The verdicts of the check of a proposed family of unifiers, keyed by
    /// the words of the request followed by the rows of the family, which
    /// are all the verdict depends on.
    checks: std::sync::Mutex<FxHashMap<Box<[u64]>, super::unify_check::UnifyCheck>>,
    /// The replies of the total matcher, keyed by the words of the request
    /// followed by the ids of the variables it may bind, which are all the
    /// export reads.
    matches: std::sync::Mutex<FxHashMap<Box<[u64]>, std::sync::Arc<[u64]>>>,
    /// The replies of the existence export of the matcher, under the key of
    /// `matches`.
    match_exists: std::sync::Mutex<FxHashMap<Box<[u64]>, bool>>,
    /// Lookups of `matches` and `match_exists` that found a reply.
    pub(crate) match_hits: std::sync::atomic::AtomicU64,
    /// Lookups of `matches` and `match_exists` that found none.
    pub(crate) match_misses: std::sync::atomic::AtomicU64,
    /// The replies of the port of Maude's unification algorithm
    /// (`tamarin_theory_maude_unify`), keyed by [`super::maude_unify::port_key`].
    ports: std::sync::Mutex<PortReplies>,
    /// Lookups of `ports` that found a reply.
    pub(crate) port_hits: std::sync::atomic::AtomicU64,
    /// Lookups of `ports` that found none.
    pub(crate) port_misses: std::sync::atomic::AtomicU64,
    /// The replies of the factored unifier (`tamarin_theory_factored_unify`),
    /// keyed by the words of the request, then its rank rows 6 to 9 and the
    /// fuel ([`factored_unify`]).
    factored: std::sync::Mutex<PortReplies>,
}

/// The stored replies of the port and the words they and their keys occupy.
#[derive(Default)]
struct PortReplies {
    replies: FxHashMap<Box<[u64]>, std::sync::Arc<[u64]>>,
    words: usize,
}

/// The words of keys and replies [`UnifyReplies`] keeps for the port. A
/// search that renames its variables apart asks a new request each time.
const PORT_MEMO_WORDS: usize = 1 << 22;

/// The match requests [`UnifyReplies`] keeps the replies of, of each kind.
/// A search that renames its variables apart asks a new one each time.
const MATCH_MEMO: usize = 1 << 18;

/// The requests of the naming export [`UnifyReplies`] keeps the tables of.
/// They are small, and a search that renames its variables apart asks a new
/// one each time.
const NAMING_MEMO: usize = 1 << 16;

impl UnifyReplies {
    /// The stored families, of the total unifier and of the factored
    /// unifier, and the words they and their requests occupy.
    pub(crate) fn size(&self) -> (usize, usize) {
        let replies = self.families.lock().unwrap();
        let words: usize = replies.iter().map(|(k, v)| k.len() + v.len()).sum();
        let factored = self.factored.lock().unwrap();
        (
            replies.len() + factored.replies.len(),
            words + factored.words,
        )
    }

    /// The stored existence replies.
    pub(crate) fn existence_replies(&self) -> usize {
        self.exists.lock().unwrap().len()
    }

    /// The stored replies of the matcher and of its existence export.
    #[cfg(test)]
    pub(crate) fn match_replies(&self) -> (usize, usize) {
        (
            self.matches.lock().unwrap().len(),
            self.match_exists.lock().unwrap().len(),
        )
    }

    /// The stored reply of the total unifier to the request `words`.
    pub(super) fn family(&self, words: &[u64]) -> Option<std::sync::Arc<[u64]>> {
        self.families.lock().unwrap().get(words).cloned()
    }

    /// Keep the reply of the total unifier to the request `words`.
    pub(super) fn store_family(&self, words: Box<[u64]>, reply: std::sync::Arc<[u64]>) {
        self.families.lock().unwrap().insert(words, reply);
    }

    /// The stored reply of the port to the request `key`, counted as a hit
    /// or a miss.
    pub(super) fn port_reply(&self, key: &[u64]) -> Option<std::sync::Arc<[u64]>> {
        use std::sync::atomic::Ordering;
        let stored = self.ports.lock().unwrap().replies.get(key).cloned();
        let counter = if stored.is_some() {
            &self.port_hits
        } else {
            &self.port_misses
        };
        counter.fetch_add(1, Ordering::Relaxed);
        stored
    }

    /// Keep the reply of the port to the request `key`. The store is emptied
    /// when it would outgrow [`PORT_MEMO_WORDS`].
    pub(super) fn store_port_reply(&self, key: Box<[u64]>, reply: std::sync::Arc<[u64]>) {
        let words = key.len() + reply.len();
        let mut ports = self.ports.lock().unwrap();
        if ports.words.saturating_add(words) > PORT_MEMO_WORDS {
            ports.replies.clear();
            ports.words = 0;
        }
        if ports.replies.insert(key, reply).is_none() {
            ports.words += words;
        }
    }

    /// The stored reply of the factored unifier to the request `key`.
    fn factored_reply(&self, key: &[u64]) -> Option<std::sync::Arc<[u64]>> {
        self.factored.lock().unwrap().replies.get(key).cloned()
    }

    /// Keep the reply of the factored unifier to the request `key`. The store
    /// is emptied when it would outgrow [`PORT_MEMO_WORDS`].
    fn store_factored_reply(&self, key: Box<[u64]>, reply: std::sync::Arc<[u64]>) {
        let words = key.len() + reply.len();
        let mut stored = self.factored.lock().unwrap();
        if stored.words.saturating_add(words) > PORT_MEMO_WORDS {
            stored.replies.clear();
            stored.words = 0;
        }
        if stored.replies.insert(key, reply).is_none() {
            stored.words += words;
        }
    }

    /// The stored replies of the port.
    #[cfg(test)]
    pub(crate) fn port_replies(&self) -> usize {
        self.ports.lock().unwrap().replies.len()
    }

    /// The stored verdict of the check on `words`.
    pub(super) fn check(&self, words: &[u64]) -> Option<super::unify_check::UnifyCheck> {
        self.checks.lock().unwrap().get(words).copied()
    }

    /// Keep the verdict of the check on `words`. The store is emptied when
    /// it holds [`NAMING_MEMO`] verdicts.
    pub(super) fn store_check(&self, words: Box<[u64]>, verdict: super::unify_check::UnifyCheck) {
        let mut checks = self.checks.lock().unwrap();
        if checks.len() >= NAMING_MEMO {
            checks.clear();
        }
        checks.insert(words, verdict);
    }
}

/// Whether the family a reply of the total unifier lists has a member, or
/// `None` for words that are no such reply.
///
/// The reply is the status row `[1]` and then, for each member, an empty row
/// and the rows of its bindings. A member therefore shows as a row after the
/// status row, and the empty family as the status row alone.
pub(super) fn family_has_member(reply: &[u64]) -> Option<bool> {
    let mut rows = rows_of(reply);
    if rows.next()?? != [1] {
        return None;
    }
    match rows.next() {
        None => Some(false),
        Some(row) => row?.is_empty().then_some(true),
    }
}

/// A name hint. Hints are interned, so two equal hints are usually one
/// copy, which is compared first; the comparison is by content.
#[derive(Clone, Copy, Eq)]
struct Hint(&'static str);

impl PartialEq for Hint {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.0, other.0) || self.0 == other.0
    }
}

// By content, as equality is.
impl std::hash::Hash for Hint {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

/// The caller's names of the variables of a request, for the naming export.
///
/// A request names a variable by the number of its row. `words` holds, for
/// each row in order, the identifier of the variable's name hint and its
/// index. The hint `x`, which the export gives to the variables it numbers
/// itself, has the identifier 0.
struct Labels {
    hints: ShortIdentityTable<Hint, SHORT_TABLE>,
    words: Vec<u64>,
}

impl Labels {
    fn of(packet: &Packet) -> Result<Self, Error> {
        let mut hints = ShortIdentityTable::with_capacity(SHORT_TABLE);
        let mut hint =
            |name: &'static str| hints.intern(Hint(name)).ok_or(Error::InvalidStatus(255));
        hint(LVar::new("x", LSort::Msg, 0).name)?;
        let mut words = Vec::with_capacity(2 * packet.variables.len());
        for v in packet.variables.values() {
            words.push(hint(v.name)?);
            words.push(v.idx);
        }
        Ok(Self { hints, words })
    }

    /// The rank of each hint identifier when the hints are sorted as names
    /// are: the order in which the caller compares two variables of one sort
    /// at one index.
    fn order(&self) -> Vec<u64> {
        let hints = self.hints.values();
        let mut ids: Vec<usize> = (0..hints.len()).collect();
        ids.sort_unstable_by(|&a, &b| hints[a].0.cmp(hints[b].0));
        let mut order = vec![0; hints.len()];
        for (rank, id) in ids.into_iter().enumerate() {
            order[id] = rank as u64;
        }
        order
    }
}

/// What the naming export is told of a reply of the unifier: the identifier
/// and sort words of the query variables, as the rows of the first arm list
/// them, and for each arm the identifier and sort words of the variables of
/// its range in the order of first occurrence.
///
/// Nothing depends on this being right. The export only chooses names with
/// it, and a reply is read through the export's tables by [`read_named`],
/// which fails on a variable the tables do not name.
fn shape(reply: &[u64], width: usize) -> Option<(Vec<u64>, Vec<Vec<u64>>)> {
    let mut rows = rows_of(reply);
    if rows.next()?? != [1] {
        return None;
    }
    let mut heads = Vec::with_capacity(2 * width);
    let mut ranges: Vec<Vec<u64>> = Vec::new();
    // The pairs of a long range, which a short one finds in itself.
    let mut seen = FxHashSet::default();
    for row in rows {
        let row = row?;
        let [key, sort, tokens @ ..] = row else {
            if !row.is_empty() {
                return None;
            }
            ranges.push(Vec::with_capacity(2 * SHORT_TABLE));
            seen.clear();
            continue;
        };
        if ranges.len() == 1 {
            heads.extend([*key, *sort]);
        }
        let range = ranges.last_mut()?;
        for &[kind, id, sort] in tokens.as_chunks::<3>().0 {
            if kind != 0 {
                continue;
            }
            let new = if range.len() < 2 * SHORT_TABLE {
                !range.as_chunks::<2>().0.contains(&[id, sort])
            } else {
                if seen.is_empty() {
                    seen.extend(range.as_chunks::<2>().0.iter().map(|&[i, s]| (i, s)));
                }
                seen.insert((id, sort))
            };
            if new {
                range.extend([id, sort]);
            }
        }
    }
    Some((heads, ranges))
}

/// What a table of the naming export makes of a range variable.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Target {
    /// The variable with this name hint and index, and its own sort.
    Name(u64, u64),
    /// The query variable in this row of the arm, whose binding is left out.
    Row(u64),
}

/// The targets of the range variables of one arm, by identifier and sort
/// word, sorted by those words with each pair once.
struct Table(Vec<((u64, u64), Target)>);

impl Table {
    fn get(&self, key: &(u64, u64)) -> Option<&Target> {
        let at = self.0.binary_search_by(|(k, _)| k.cmp(key)).ok()?;
        Some(&self.0[at].1)
    }
}

/// The tables of the naming export: the words of the query variables, and
/// for each arm it keeps the arm's position and the target of each of its
/// range variables by identifier and sort word.
type Tables<'a> = (&'a [u64], Vec<(u64, Table)>);

fn tables(words: &[u64]) -> Result<Tables<'_>, Error> {
    let mut rows = rows_of(words);
    match rows.next() {
        Some(Some([1])) => {}
        // The export declined to name the family.
        Some(Some([0])) => return Err(Error::FreshVariableOverflow),
        _ => return Err(Error::InvalidStatus(255)),
    }
    let heads = rows.next().flatten().ok_or(Error::InvalidStatus(255))?;
    let mut arms = Vec::new();
    for row in rows {
        let [arm, entries @ ..] = row.ok_or(Error::InvalidStatus(255))? else {
            return Err(Error::InvalidStatus(255));
        };
        let (entries, rest) = entries.as_chunks::<5>();
        if !rest.is_empty() {
            return Err(Error::InvalidStatus(255));
        }
        let mut table = Vec::with_capacity(entries.len());
        for &[id, sort, kind, a, b] in entries {
            let target = match kind {
                0 => Target::Name(a, b),
                1 => Target::Row(a),
                _ => return Err(Error::InvalidStatus(255)),
            };
            if sort > 4 {
                return Err(Error::InvalidStatus(255));
            }
            table.push(((id, sort), target));
        }
        table.sort_unstable_by_key(|(key, _)| *key);
        // One target for a variable.
        if table.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(Error::InvalidStatus(255));
        }
        arms.push((*arm, Table(table)));
    }
    Ok((heads, arms))
}

/// A reply of the unifier read through the tables of the naming export, as
/// the export's library specifies the reading (`UnifierNames.apply`).
///
/// An arm with a table lists the query variables as the tables do. A row
/// whose image is one range variable with the row itself as target is left
/// out. In every other row a variable token is the variable its target
/// names, and a token without a name is an error. An arm without a table
/// must hold a variable of the sort of natural numbers, in a module that has
/// no such sort.
fn read_named(
    packet: &Packet,
    labels: &Labels,
    reply: &[u64],
    tables: &[u64],
    nat: bool,
) -> Result<Substitutions, Error> {
    let malformed = Error::InvalidStatus(255);
    let (heads, tables) = self::tables(tables)?;
    let mut tables = tables.iter().peekable();
    let mut rows = rows_of(reply).peekable();
    if rows.next() != Some(Some(&[1])) {
        return Err(malformed);
    }
    let mut answers: Substitutions = Vec::new();
    let mut stack = Vec::new();
    let mut arm = 0u64;
    while let Some(separator) = rows.next() {
        cancellation::check().map_err(|_| Error::Cancelled)?;
        if !separator.ok_or(malformed)?.is_empty() {
            return Err(malformed);
        }
        let table = tables.next_if(|(listed, _)| *listed == arm);
        let mut member = Vec::with_capacity(heads.len() / 2);
        let mut has_nat = false;
        let mut row = 0u64;
        while let Some(binding) = rows.next_if(|r| r.is_some_and(|r| !r.is_empty())) {
            let [key, declared, tokens @ ..] = binding.ok_or(malformed)? else {
                return Err(malformed);
            };
            // Every arm lists the query variables as the tables do, in
            // whole tokens, also an arm that is not read.
            let (whole, rest) = tokens.as_chunks::<3>();
            let head = usize::try_from(2 * row)
                .ok()
                .and_then(|at| heads.get(at..at + 2));
            if head != Some(&[*key, *declared]) || !rest.is_empty() {
                return Err(malformed);
            }
            has_nat |= whole.iter().any(|&[kind, _, sort]| kind == 0 && sort == 4);
            if let Some((_, table)) = table {
                let stands = matches!(tokens, [0, id, sort]
                    if table.get(&(*id, *sort)) == Some(&Target::Row(row)));
                if !stands {
                    let var = packet
                        .variables
                        .get(*key)
                        .ok_or(Error::InvalidVariable(*key))?;
                    let (image, actual) = packet.read_image_on(
                        tokens,
                        |kind, id, aux| {
                            let Some(Target::Name(hint, idx)) = table.get(&(id, aux)).copied()
                            else {
                                return Err(Error::InvalidVariable(id));
                            };
                            let Hint(name) =
                                labels.hints.get(hint).ok_or(Error::InvalidVariable(id))?;
                            if kind != 0 {
                                return Err(Error::InvalidVariable(id));
                            }
                            Ok(LVar {
                                name,
                                sort: sort(aux)?,
                                idx,
                            })
                        },
                        &mut stack,
                    )?;
                    if sort_word(var.sort) != *declared
                        || !actual.is_some_and(|s| subsort(s, var.sort))
                    {
                        return Err(malformed);
                    }
                    member.push((var, image));
                }
            }
            row += 1;
        }
        if 2 * row != heads.len() as u64 {
            return Err(malformed);
        }
        match table {
            Some(_) => answers.push(member),
            None if !nat && has_nat => {}
            None => return Err(malformed),
        }
        arm += 1;
    }
    // Every table is the table of an arm.
    if tables.next().is_some() {
        return Err(malformed);
    }
    Ok(answers)
}

/// The reply of the total unifier for one request, which lists a complete
/// family of unifiers without names for the variables of its range. The
/// naming export gives it the tables it is read through.
pub(crate) struct Unifiers {
    packet: Packet,
    reply: std::sync::Arc<[u64]>,
    nat: bool,
}

impl Unifiers {
    /// The family of the reply `reply` of the total unifier to `packet`.
    pub(super) fn of_reply(packet: Packet, reply: std::sync::Arc<[u64]>) -> Result<Self, Error> {
        let nat = packet.theory()?.nat();
        Ok(Self { packet, reply, nat })
    }

    /// The family, read through the tables of the naming export.
    ///
    /// Without `targets` every range variable is called `x` and numbered
    /// above the indices of the request, and each member binds every
    /// variable of the request, in the order of their first occurrence.
    ///
    /// `targets[k]` proposes a name for each range variable of member `k`
    /// that the caller keeps, in the order of their first occurrence in the
    /// reply, which is the order of [`ArmView::witnesses`]. The export takes the
    /// names only if no two variables of a member get one name at one sort.
    /// The name of a request variable is not a name: the range variable
    /// then stands for that request variable, which is read only where it
    /// is the whole image of that variable, and the member has no binding
    /// for it. A proposal the export does not take is ignored, for the
    /// whole family.
    pub(crate) fn named(
        &self,
        targets: Option<&[Vec<LVar>]>,
        replies: Option<&UnifyReplies>,
    ) -> Result<Substitutions, Error> {
        let malformed = Error::InvalidStatus(255);
        // The empty family has nothing to name.
        if !family_has_member(&self.reply).ok_or(malformed)? {
            return Ok(Vec::new());
        }
        let mut labels = Labels::of(&self.packet)?;
        let (heads, ranges) = shape(&self.reply, self.packet.variables.len()).ok_or(malformed)?;
        let mut proposal = Vec::new();
        for member in targets.unwrap_or_default() {
            let mut row = Vec::with_capacity(2 * member.len());
            for target in member {
                row.push(labels.hints.intern(Hint(target.name)).ok_or(malformed)?);
                row.push(target.idx);
            }
            proposal.push(row);
        }
        let read = |proposal: &[Vec<u64>], low: bool| {
            let tables = name(&labels, &heads, &ranges, proposal, self.nat, low, replies)?;
            read_named(&self.packet, &labels, &self.reply, &tables, self.nat)
        };
        let mut family = read(&proposal, false);
        // The export tests a proposal without the reply. A proposal it takes
        // can still leave the reply without a reading, by the name of a
        // request variable for a variable that is more than the whole image
        // of that request variable. It is ignored like one the export does
        // not take.
        if !proposal.is_empty() && !matches!(family, Ok(_) | Err(Error::Cancelled)) {
            family = read(&[], false);
        }
        // A request at the top of the index space leaves no index above it.
        // The export then declines, and is asked for indices the request
        // does not use: the names are still no variable of the request.
        if family == Err(Error::FreshVariableOverflow) {
            family = read(&[], true);
        }
        family
    }

    /// The family, read through the tables of the naming export for the
    /// names the algebra library proposes itself from the reply, or `None`
    /// when it proposed none, the export did not take them, or the reply has
    /// no reading through them. Only a family with one member is proposed
    /// for.
    ///
    /// The proposal gives a range variable that is the whole image of one
    /// request variable and occurs nowhere else that variable's name, which
    /// leaves the variable unbound, and every other range variable the name
    /// of a request variable it is the image of, at an index above the
    /// request variables that are not left alone. Those are the names the
    /// Maude backend composes for a request its free unifier solves without
    /// leaving an AC or C equation; whether a request is one is for the
    /// caller to decide. As with [`Self::named`], the reading is that of the
    /// export's tables, whatever was proposed.
    pub(crate) fn self_named(
        &self,
        replies: Option<&UnifyReplies>,
    ) -> Result<Option<Substitutions>, Error> {
        let malformed = Error::InvalidStatus(255);
        if !family_has_member(&self.reply).ok_or(malformed)? {
            return Ok(Some(Vec::new()));
        }
        let Some(arm) = OneArm::of(&self.reply, self.packet.variables.len()).ok_or(malformed)?
        else {
            return Ok(None);
        };
        let labels = Labels::of(&self.packet)?;
        let order = labels.order();
        let Some(tables) = self_name(&labels, &order, &arm, self.nat, replies)? else {
            return Ok(None);
        };
        match read_named(&self.packet, &labels, &self.reply, &tables, self.nat) {
            Ok(family) => Ok(Some(family)),
            Err(Error::Cancelled) => Err(Error::Cancelled),
            Err(_) => Ok(None),
        }
    }

    /// What a proposer of names looks at in the members the caller keeps,
    /// under names of this function's own choosing for the range variables.
    /// Nothing may be answered from it: those names can coincide with
    /// variables the caller holds. `images` selects the request variables
    /// whose images are read as terms too.
    pub(crate) fn views(&self, images: impl Fn(&LVar) -> bool) -> Result<Vec<ArmView>, Error> {
        let malformed = Error::InvalidStatus(255);
        let mut rows = rows_of(&self.reply);
        if rows.next() != Some(Some(&[1])) {
            return Err(malformed);
        }
        let mut reserved: Vec<u64> = self
            .packet
            .variables
            .values()
            .iter()
            .map(|v| v.idx)
            .collect();
        reserved.sort_unstable();
        let hint = LVar::new("x", LSort::Msg, 0).name;
        let mut views: Vec<ArmView> = Vec::new();
        let mut names = Positions::default();
        let free = |i: &u64| reserved.binary_search(i).is_err();
        let mut unused = (0..=u64::MAX).filter(free);
        let mut has_nat = false;
        let close = |views: &mut Vec<ArmView>, has_nat: &mut bool| {
            // A member the caller does not keep.
            if !self.nat && std::mem::take(has_nat) {
                views.pop();
            }
        };
        for row in rows {
            cancellation::check().map_err(|_| Error::Cancelled)?;
            let [key, _, tokens @ ..] = row.ok_or(malformed)? else {
                close(&mut views, &mut has_nat);
                names.clear();
                unused = (0..=u64::MAX).filter(free);
                views.push(ArmView {
                    bindings: Vec::with_capacity(self.packet.variables.len()),
                    witnesses: Vec::with_capacity(SHORT_TABLE),
                    images: Vec::new(),
                });
                continue;
            };
            let view = views.last_mut().ok_or(malformed)?;
            let var = self
                .packet
                .variables
                .get(*key)
                .ok_or(Error::InvalidVariable(*key))?;
            let mut witness = |id: u64, aux: u64| -> Result<LVar, Error> {
                let at = match names.get(&(id, aux)) {
                    Some(at) => at,
                    None => {
                        let idx = unused.next().ok_or(Error::FreshVariableOverflow)?;
                        let sort = sort(aux)?;
                        names.push((id, aux));
                        view.witnesses.push((
                            LVar {
                                name: hint,
                                sort,
                                idx,
                            },
                            0,
                        ));
                        view.witnesses.len() - 1
                    }
                };
                view.witnesses[at].1 += 1;
                Ok(view.witnesses[at].0)
            };
            let mut single = None;
            for &[kind, id, sort] in tokens.as_chunks::<3>().0 {
                if kind == 0 {
                    has_nat |= sort == 4;
                    single = Some(witness(id, sort)?);
                }
            }
            if tokens.len() != 3 {
                single = None;
            }
            view.bindings.push((var, single));
            if images(&var) {
                let (image, _) = self.packet.read_image(tokens, |kind, id, aux| {
                    names
                        .get(&(id, aux))
                        .filter(|_| kind == 0)
                        .map(|at| view.witnesses[at].0)
                        .ok_or(Error::InvalidVariable(id))
                })?;
                view.images.push((var, image));
            }
        }
        close(&mut views, &mut has_nat);
        Ok(views)
    }
}

/// Pairs of words, each at the position it was pushed at: found by a scan
/// while there are few, and through a map once there are more.
#[derive(Default)]
struct Positions {
    keys: Vec<(u64, u64)>,
    /// Empty while there are at most `2 * SHORT_TABLE` keys.
    map: FxHashMap<(u64, u64), usize>,
}

impl Positions {
    fn get(&self, key: &(u64, u64)) -> Option<usize> {
        if self.keys.len() <= 2 * SHORT_TABLE {
            return self.keys.iter().position(|k| k == key);
        }
        self.map.get(key).copied()
    }

    /// Add a key that is not yet held.
    fn push(&mut self, key: (u64, u64)) {
        self.keys.push(key);
        if self.keys.len() > 2 * SHORT_TABLE {
            if self.map.is_empty() {
                self.map = self
                    .keys
                    .iter()
                    .enumerate()
                    .map(|(at, k)| (*k, at))
                    .collect();
            } else {
                self.map.insert(key, self.keys.len() - 1);
            }
        }
    }

    fn clear(&mut self) {
        self.keys.clear();
        self.map.clear();
    }
}

/// The tables of the naming export for a reply of the total unifier. Without
/// a proposal the export numbers the range above the request, or with `low`,
/// where no index is left there, by indices the request does not use.
///
/// The export is a function of the words it is sent, so `replies` answers a
/// request it has seen with the words the export returned then.
fn name(
    labels: &Labels,
    heads: &[u64],
    ranges: &[Vec<u64>],
    proposal: &[Vec<u64>],
    nat: bool,
    low: bool,
    replies: Option<&UnifyReplies>,
) -> Result<std::sync::Arc<[u64]>, Error> {
    // Everything the export reads, each part behind its length.
    let request = replies.map(|memo| {
        let rows = ranges.iter().chain(proposal);
        let mut words = Vec::with_capacity(
            6 + labels.words.len() + heads.len() + rows.clone().map(|r| r.len() + 1).sum::<usize>(),
        );
        words.extend([u64::from(nat), u64::from(low), labels.words.len() as u64]);
        words.extend(&labels.words);
        words.push(heads.len() as u64);
        words.extend(heads);
        for rows in [ranges, proposal] {
            words.push(rows.len() as u64);
            for row in rows {
                words.push(row.len() as u64);
                words.extend(row);
            }
        }
        (memo, words.into_boxed_slice())
    });
    if let Some((memo, words)) = &request
        && let Some(tables) = memo.names.lock().unwrap().get(words)
    {
        return Ok(tables.clone());
    }
    initialize()?;
    let ranges: Vec<_> = ranges.iter().map(|row| WordSlice::new(row)).collect();
    let proposal: Vec<_> = proposal.iter().map(|row| WordSlice::new(row)).collect();
    let tables: std::sync::Arc<[u64]> = LEAN_THREAD
        .with(|_| {
            // SAFETY: the shim takes owned copies of all slices and transfers its
            // output to MatchRows.
            let tables = MatchRows::new(unsafe {
                tamarin_lean_name_unifiers(
                    WordSlice::new(&labels.words),
                    WordSlice::new(heads),
                    ranges.as_ptr(),
                    ranges.len(),
                    proposal.as_ptr(),
                    proposal.len(),
                    u8::from(nat),
                    u8::from(low),
                )
            })?;
            reply_words(&tables)
        })?
        .into();
    if let Some((memo, words)) = request {
        let mut stored = memo.names.lock().unwrap();
        if stored.len() >= NAMING_MEMO {
            stored.clear();
        }
        stored.insert(words, tables.clone());
    }
    Ok(tables)
}

/// What the proposer of the algebra library is told of a reply of the
/// unifier with one member: the identifier and sort words of the query
/// variables as the rows list them, the range variables by identifier and
/// sort word in the order of first occurrence, for each row the position of
/// the range variable that is its whole image (`u64::MAX` for none), and the
/// occurrences of each range variable.
///
/// Nothing depends on this being right, as with [`shape`]: the reply is read
/// through the tables of the naming export, whatever was proposed.
struct OneArm {
    heads: Vec<u64>,
    range: Vec<u64>,
    singles: Vec<u64>,
    counts: Vec<u64>,
}

impl OneArm {
    /// `None` for words that are no reply with members, `Some(None)` for a
    /// reply with more than one.
    fn of(reply: &[u64], width: usize) -> Option<Option<Self>> {
        let mut rows = rows_of(reply);
        if rows.next()?? != [1] {
            return None;
        }
        if !rows.next()??.is_empty() {
            return None;
        }
        let mut arm = Self {
            heads: Vec::with_capacity(2 * width),
            range: Vec::with_capacity(2 * SHORT_TABLE),
            singles: Vec::with_capacity(width),
            counts: Vec::with_capacity(SHORT_TABLE),
        };
        // The positions of a long range, which a short one finds by a scan.
        let mut positions: FxHashMap<(u64, u64), usize> = FxHashMap::default();
        for row in rows {
            let [key, sort, tokens @ ..] = row? else {
                // A second member, or a malformed row.
                return row?.is_empty().then_some(None);
            };
            arm.heads.extend([*key, *sort]);
            let mut single = u64::MAX;
            for &[kind, id, sort] in tokens.as_chunks::<3>().0 {
                if kind != 0 {
                    continue;
                }
                let known = if arm.counts.len() <= 2 * SHORT_TABLE {
                    arm.range
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .position(|&w| w == [id, sort])
                } else {
                    if positions.is_empty() {
                        positions.extend(
                            arm.range
                                .as_chunks::<2>()
                                .0
                                .iter()
                                .enumerate()
                                .map(|(at, &[i, s])| ((i, s), at)),
                        );
                    }
                    positions.get(&(id, sort)).copied()
                };
                let at = match known {
                    Some(at) => at,
                    None => {
                        let at = arm.counts.len();
                        arm.range.extend([id, sort]);
                        arm.counts.push(0);
                        if !positions.is_empty() {
                            positions.insert((id, sort), at);
                        }
                        at
                    }
                };
                arm.counts[at] += 1;
                if tokens.len() == 3 {
                    single = at as u64;
                }
            }
            arm.singles.push(single);
        }
        Some(Some(arm))
    }
}

/// The tables of the naming export for the proposal the algebra library
/// makes for `arm`, or `None` when it made none or the export did not take
/// it ([`takes`]).
///
/// The export and the proposer are functions of the words they are sent, so
/// `replies` answers a request it has seen with the outcome of then.
fn self_name(
    labels: &Labels,
    order: &[u64],
    arm: &OneArm,
    nat: bool,
    replies: Option<&UnifyReplies>,
) -> Result<Option<std::sync::Arc<[u64]>>, Error> {
    // Everything the two read, each part behind its length.
    let request = replies.map(|memo| {
        let parts = [
            &labels.words[..],
            order,
            &arm.heads,
            &arm.range,
            &arm.singles,
            &arm.counts,
        ];
        let mut words = Vec::with_capacity(1 + parts.iter().map(|p| p.len() + 1).sum::<usize>());
        words.push(u64::from(nat));
        for part in parts {
            words.push(part.len() as u64);
            words.extend(part);
        }
        (memo, words.into_boxed_slice())
    });
    if let Some((memo, words)) = &request
        && let Some(tables) = memo.self_names.lock().unwrap().get(words)
    {
        return Ok(tables.clone());
    }
    initialize()?;
    let ranges = [WordSlice::new(&arm.range)];
    let (tables, proposal) = LEAN_THREAD.with(|_| {
        // SAFETY: the shim takes owned copies of all slices and transfers its
        // output, the tables and the proposal, to MatchRows.
        let named = MatchRows::new(unsafe {
            tamarin_lean_self_name_unifiers(
                WordSlice::new(&labels.words),
                WordSlice::new(&arm.heads),
                WordSlice::new(order),
                ranges.as_ptr(),
                ranges.len(),
                WordSlice::new(&arm.singles),
                WordSlice::new(&arm.counts),
                u8::from(nat),
                0,
            )
        })?;
        if named.count() != 2 {
            return Err(Error::InvalidStatus(255));
        }
        let tables = arm_words(&named, 0)?;
        let proposal = match named.rows(1) {
            0 => None,
            1 => {
                let size = named.raw_row_size(1, 0);
                if size == usize::MAX {
                    return Err(Error::InvalidStatus(255));
                }
                let mut row = vec![0; size];
                if size != 0 && named.copy_row(1, 0, &mut row)? != size {
                    return Err(Error::InvalidStatus(255));
                }
                Some(row)
            }
            _ => return Err(Error::InvalidStatus(255)),
        };
        Ok((tables, proposal))
    })?;
    let taken = proposal
        .is_some_and(|proposal| takes(labels, &arm.heads, &arm.range, &tables, &proposal))
        .then(|| std::sync::Arc::from(tables));
    if let Some((memo, words)) = request {
        let mut stored = memo.self_names.lock().unwrap();
        if stored.len() >= NAMING_MEMO {
            stored.clear();
        }
        stored.insert(words, taken.clone());
    }
    Ok(taken)
}

/// Whether `tables`, words of the naming export, are the tables of the
/// proposal `proposal` for a family with the one range `range`: each range
/// variable has the proposed label as its target, or the row of the query
/// variable with that label at its sort. Tables of another proposal, or the
/// export's own names, are not, unless they happen to give the same names.
fn takes(labels: &Labels, heads: &[u64], range: &[u64], tables: &[u64], proposal: &[u64]) -> bool {
    let Ok((listed, arms)) = self::tables(tables) else {
        return false;
    };
    let [(0, table)] = arms.as_slice() else {
        return false;
    };
    if listed != heads || proposal.len() != range.len() || 2 * table.0.len() != range.len() {
        return false;
    }
    let label = |row: u64| -> Option<[u64; 3]> {
        let at = usize::try_from(row).ok()?.checked_mul(2)?;
        let [key, sort] = *heads.get(at..at + 2)? else {
            return None;
        };
        let at = usize::try_from(key).ok()?.checked_mul(2)?;
        let [hint, idx] = *labels.words.get(at..at + 2)? else {
            return None;
        };
        Some([hint, idx, sort])
    };
    let (witnesses, _) = range.as_chunks::<2>();
    let (labelled, _) = proposal.as_chunks::<2>();
    witnesses
        .iter()
        .zip(labelled)
        .all(|(&[id, sort], &[hint, idx])| match table.get(&(id, sort)) {
            Some(Target::Name(a, b)) => [*a, *b] == [hint, idx],
            Some(Target::Row(row)) => label(*row) == Some([hint, idx, sort]),
            None => false,
        })
}

/// The complete family of unifiers of `eqs`, and whether its reply came from
/// `replies` instead of the export, or `None` when the request is outside the
/// theory's operators. The export stops, with [`Error::Cancelled`] or
/// [`Error::SearchBudget`], when the request is cancelled or its search takes
/// more than `work` steps (zero for no bound).
///
/// The reply of the unifier is not read here. It goes, as it is, to the
/// naming export ([`Unifiers::named`]), whose reply holds the family with
/// every range variable named.
pub(crate) fn unify(
    theory: &Arc<Theory>,
    eqs: &[Equal<LNTerm>],
    replies: Option<&UnifyReplies>,
    work: u64,
) -> Result<(Option<Unifiers>, bool), Error> {
    let Some(packet) = Packet::encode_total(theory, eqs.iter().flat_map(|e| [&e.lhs, &e.rhs]))?
    else {
        return Ok((None, false));
    };
    let (family, reused) = unify_packet(packet, replies, work)?;
    Ok((Some(family), reused))
}

/// [`unify`] on the request's packet.
pub(super) fn unify_packet(
    packet: Packet,
    replies: Option<&UnifyReplies>,
    work: u64,
) -> Result<(Unifiers, bool), Error> {
    let theory = packet.theory()?;
    let nat = theory.nat();
    let request = match replies {
        Some(memo) => Some((memo, packet.request_words()?)),
        None => None,
    };
    if let Some((memo, words)) = &request {
        let stored = memo.families.lock().unwrap().get(words).cloned();
        if let Some(reply) = stored {
            let family = Unifiers { packet, reply, nat };
            return Ok((family, true));
        }
    }
    initialize()?;
    let rows = packet.rows();
    let mut watch = Watch::new("unification", work);
    let reply: std::sync::Arc<[u64]> = LEAN_THREAD
        .with(|_| {
            // SAFETY: the shim consumes its own copies of all slices and writes
            // the watch, which outlives the call. MatchRows owns the single
            // output reference and releases it on every exit.
            let raw = unsafe {
                tamarin_lean_theory_unify(
                    theory.flags(),
                    WordSlice::new(theory.free()),
                    theory.ac(),
                    rows.as_ptr(),
                    rows.len(),
                    WordSlice::new(&packet.equations),
                    watch.raw(),
                )
            };
            // A stopped call returned no reply.
            watch.finish()?;
            reply_words(&MatchRows::new(raw)?)
        })?
        .into();
    drop(rows);
    // Only the reply of a call that finished is kept, with its status row.
    if family_has_member(&reply).is_none() {
        return Err(Error::InvalidStatus(255));
    }
    if let Some((memo, words)) = request {
        memo.families.lock().unwrap().insert(words, reply.clone());
    }
    let family = Unifiers { packet, reply, nat };
    Ok((family, false))
}

/// What the factored unifier made of a request ([`factored_unify`]).
pub(crate) enum FactoredReply {
    /// The family, and whether its reply came from the store.
    Family(Unifiers, bool),
    /// The port ran out of fuel, or an answer did not fit in words.
    GaveUp,
}

/// The Maude backend's unification of `eqs` through the proved export
/// `tamarin_theory_factored_unify`: that backend's free unifier, then the port
/// of Maude's unification algorithm on the equations it leaves, composed. The
/// reply has the form of the total unifier's ([`unify`]) and is read through
/// the naming export in the same way. `None` when the request is outside the
/// theory's operators.
///
/// `ranks` are the ranks of the session's operators ([`MaudeRanks`]); `skip`
/// says that the backend does not run its free unifier on `eqs`; `code` gives
/// the identifier the backend's conversion of the equations it leaves gives a
/// variable or a name (`xN`, `p(k)`). With the order of the variables, these
/// only decide which family is listed and in which order: whatever they are,
/// the reply lists a complete family of unifiers (`theoryFactoredUnify_correct`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn factored_unify(
    theory: &Arc<Theory>,
    ranks: &crate::maude_ranks::MaudeRanks,
    eqs: &[Equal<LNTerm>],
    skip: bool,
    code: impl Fn(&Lit<crate::lterm::Name, LVar>) -> Option<u64>,
    fuel: u64,
    replies: Option<&UnifyReplies>,
    work: u64,
) -> Result<Option<FactoredReply>, Error> {
    let Some(packet) = Packet::encode_total(theory, eqs.iter().flat_map(|e| [&e.lhs, &e.rhs]))?
    else {
        return Ok(None);
    };
    let variables = packet.variables.values();
    let mut order: Vec<usize> = (0..variables.len()).collect();
    order.sort_unstable_by_key(|&at| variables[at]);
    let mut places = vec![0u64; variables.len()];
    for (place, &at) in order.iter().enumerate() {
        places[at] = place as u64;
    }
    let extra: [Vec<u64>; 4] = [
        variables
            .iter()
            .map(|v| code(&Lit::Var(*v)).unwrap_or(0))
            .collect(),
        packet
            .names
            .values()
            .iter()
            .map(|n| code(&Lit::Con(*n)).unwrap_or(0))
            .collect(),
        places,
        vec![u64::from(skip)],
    ];
    // The reply is kept under the words of the request and these rows. Its
    // emptiness is kept under the words alone, as the existence export's
    // decision ([`unify_exists`]): a complete family is empty exactly when
    // the request has no unifier.
    let request = match replies {
        Some(memo) => {
            let words = packet.request_words()?;
            let mut key = words.to_vec();
            key.push(fuel);
            for row in &extra {
                key.push(row.len() as u64);
                key.extend(row);
            }
            Some((memo, words, key.into_boxed_slice()))
        }
        None => None,
    };
    let reply = match &request {
        Some((memo, _, key)) => memo.factored_reply(key),
        None => None,
    };
    let reused = reply.is_some();
    let reply = match reply {
        Some(reply) => reply,
        None => {
            let mut rank_rows: Vec<Vec<u64>> = ranks.rows(theory).into_iter().collect();
            rank_rows.extend(extra);
            let rank_slices: Vec<_> = rank_rows.iter().map(|r| WordSlice::new(r)).collect();
            initialize()?;
            let rows = packet.rows();
            let mut watch = Watch::new("unification", work);
            let reply: std::sync::Arc<[u64]> = LEAN_THREAD
                .with(|_| {
                    // SAFETY: the shim copies every slice, which outlives the
                    // call, and writes the watch, which outlives it too.
                    // MatchRows owns the single output reference and releases
                    // it on every exit.
                    let raw = unsafe {
                        tamarin_lean_theory_factored_unify(
                            theory.flags(),
                            WordSlice::new(theory.free()),
                            theory.ac(),
                            rank_slices.as_ptr(),
                            rank_slices.len(),
                            fuel,
                            rows.as_ptr(),
                            rows.len(),
                            WordSlice::new(&packet.equations),
                            watch.raw(),
                        )
                    };
                    // A stopped call returned no reply.
                    watch.finish()?;
                    reply_words(&MatchRows::new(raw)?)
                })?
                .into();
            drop(rows);
            if let Some((memo, words, key)) = request
                && let Some(found) = family_has_member(&reply)
            {
                memo.store_factored_reply(key, reply.clone());
                memo.exists.lock().unwrap().insert(words, found);
            }
            reply
        }
    };
    if rows_of(&reply).next() == Some(Some(&[3])) {
        return Ok(Some(FactoredReply::GaveUp));
    }
    // Only a reply of the total unifier's form is read.
    if family_has_member(&reply).is_none() {
        return Err(Error::InvalidStatus(255));
    }
    Ok(Some(FactoredReply::Family(
        Unifiers::of_reply(packet, reply)?,
        reused,
    )))
}

/// Decide whether [`unify`] would return a unifier, without listing the
/// family, and whether the decision came from `replies` instead of the
/// export. `None` when the request is outside the theory's operators.
///
/// A stored family answers by whether it has a row: the existence export is
/// proved to say "exists" exactly when a unifier exists, and the family
/// export's reply is a complete family, so the two agree.
///
/// The export stops like that of [`unify`], and then decides nothing.
pub(crate) fn unify_exists(
    theory: &Arc<Theory>,
    eqs: &[Equal<LNTerm>],
    replies: Option<&UnifyReplies>,
    work: u64,
) -> Result<(Option<bool>, bool), Error> {
    let Some(packet) = Packet::encode_total(theory, eqs.iter().flat_map(|e| [&e.lhs, &e.rhs]))?
    else {
        return Ok((None, false));
    };
    let request = match replies {
        Some(memo) => Some((memo, packet.request_words()?)),
        None => None,
    };
    if let Some((memo, words)) = &request {
        let listed = memo.families.lock().unwrap().get(words).cloned();
        let listed = match listed {
            Some(reply) => Some(family_has_member(&reply).ok_or(Error::InvalidStatus(255))?),
            None => None,
        };
        let stored = listed.or_else(|| memo.exists.lock().unwrap().get(words).copied());
        if let Some(found) = stored {
            return Ok((Some(found), true));
        }
    }
    initialize()?;
    let rows = packet.rows();
    let mut watch = Watch::new("unifiability decision", work);
    let found = LEAN_THREAD.with(|_| {
        // SAFETY: the shim takes owned copies of all slices, writes the
        // watch, which outlives the call, and returns a scalar.
        let status = unsafe {
            tamarin_lean_theory_unify_exists(
                theory.flags(),
                WordSlice::new(theory.free()),
                theory.ac(),
                rows.as_ptr(),
                rows.len(),
                WordSlice::new(&packet.equations),
                watch.raw(),
            )
        };
        // A stopped call decided nothing, whatever its status.
        watch.finish()?;
        match status {
            1 => Ok(true),
            2 => Ok(false),
            // 0 is a malformed packet; it is never read as "no unifier".
            status => Err(Error::InvalidStatus(status)),
        }
    })?;
    if let Some((memo, words)) = request {
        memo.exists.lock().unwrap().insert(words, found);
    }
    Ok((Some(found), false))
}

/// The rows of a reply's single arm, each behind its length.
pub(super) fn reply_words(reply: &MatchRows) -> Result<Vec<u64>, Error> {
    if reply.count() != 1 {
        return Err(Error::InvalidStatus(255));
    }
    arm_words(reply, 0)
}

/// The rows of one arm of a reply, each behind its length.
fn arm_words(reply: &MatchRows, arm: usize) -> Result<Vec<u64>, Error> {
    let mut words = Vec::new();
    for i in 0..reply.rows(arm) {
        cancellation::check().map_err(|_| Error::Cancelled)?;
        let size = reply.raw_row_size(arm, i);
        if size == usize::MAX {
            return Err(Error::InvalidStatus(255));
        }
        words.push(size as u64);
        let start = words.len();
        words.resize(start + size, 0);
        if size != 0 && reply.copy_row(arm, i, &mut words[start..])? != size {
            return Err(Error::InvalidStatus(255));
        }
    }
    Ok(words)
}

/// The rows of [`reply_words`], or `None` at a length that overruns them.
pub(super) fn rows_of(mut words: &[u64]) -> impl Iterator<Item = Option<&[u64]>> {
    std::iter::from_fn(move || {
        let (&size, rest) = words.split_first()?;
        let Some((row, rest)) = usize::try_from(size)
            .ok()
            .and_then(|n| rest.split_at_checked(n))
        else {
            words = &[];
            return Some(None);
        };
        words = rest;
        Some(Some(row))
    })
}

/// The packet of a match request, the pattern variables it may bind and
/// their ids in the packet, in increasing order.
fn match_request(
    theory: &Arc<Theory>,
    eqs: &[Equal<LNTerm>],
    bindable: impl Fn(&LVar) -> bool,
) -> Result<Option<(Packet, FxHashSet<LVar>, Vec<u64>)>, Error> {
    let Some(packet) = Packet::encode_total(theory, eqs.iter().flat_map(|e| [&e.lhs, &e.rhs]))?
    else {
        return Ok(None);
    };
    let keys: FxHashSet<_> = eqs
        .iter()
        .flat_map(|e| crate::lterm::frees(&e.lhs))
        .filter(bindable)
        .collect();
    let mut ids = keys
        .iter()
        .map(|v| packet.variables.id(*v).ok_or(Error::InvalidStatus(255)))
        .collect::<Result<Vec<_>, _>>()?;
    // The ids name a set of variables: in one order, a request has one key
    // in the memo of replies.
    ids.sort_unstable();
    Ok(Some((packet, keys, ids)))
}

/// The key of a match request in [`UnifyReplies`]: the words of the request
/// and the ids of the variables it may bind, which is all its exports read.
fn match_words(packet: &Packet, ids: &[u64]) -> Result<Box<[u64]>, Error> {
    let mut words = packet.request_words()?.into_vec();
    words.reserve(1 + ids.len());
    words.push(ids.len() as u64);
    words.extend(ids);
    Ok(words.into_boxed_slice())
}

/// Count a lookup of the match memos of `memo`.
fn count_match_lookup(memo: &UnifyReplies, hit: bool) {
    use std::sync::atomic::Ordering;
    let counter = if hit {
        &memo.match_hits
    } else {
        &memo.match_misses
    };
    counter.fetch_add(1, Ordering::Relaxed);
}

/// Equations have (pattern, subject) orientation. Subject variables keep their caller identities.
///
/// With `replies`, a reply of the export is kept under the words of its
/// request ([`match_words`]) and read again for a request with the same
/// words, through the request's own tables, as [`unify`] keeps its replies.
pub(crate) fn matches(
    theory: &Arc<Theory>,
    eqs: &[Equal<LNTerm>],
    bindable: impl Fn(&LVar) -> bool,
    replies: Option<&UnifyReplies>,
) -> Result<Outcome, Error> {
    let Some((packet, keys, ids)) = match_request(theory, eqs, bindable)? else {
        return Ok(Outcome::Unsupported);
    };
    let request = match replies {
        Some(memo) => Some((memo, match_words(&packet, &ids)?)),
        None => None,
    };
    if let Some((memo, words)) = &request {
        let stored = memo.matches.lock().unwrap().get(words).cloned();
        count_match_lookup(memo, stored.is_some());
        if let Some(reply) = stored {
            return decode(&packet, &reply, &keys).map(Outcome::Complete);
        }
    }
    initialize()?;
    let rows = packet.rows();
    let reply = LEAN_THREAD.with(|_| {
        // SAFETY: the shim takes owned copies and transfers its output to MatchRows.
        let reply = MatchRows::new(unsafe {
            tamarin_lean_theory_match(
                theory.flags(),
                WordSlice::new(theory.free()),
                theory.ac(),
                rows.as_ptr(),
                rows.len(),
                WordSlice::new(&packet.equations),
                WordSlice::new(&ids),
            )
        })?;
        reply_words(&reply)
    })?;
    drop(rows);
    let answers = decode(&packet, &reply, &keys)?;
    // Only a reply that decoded is kept.
    if let Some((memo, words)) = request {
        let mut stored = memo.matches.lock().unwrap();
        if stored.len() >= MATCH_MEMO {
            stored.clear();
        }
        stored.insert(words, reply.into());
    }
    Ok(Outcome::Complete(answers))
}

/// Decide whether the request of [`matches`] has an answer, without listing
/// the answers. `None` when the request is outside the theory's operators.
///
/// With `replies`, a decision is kept and read again as [`matches`] keeps
/// its replies.
pub(crate) fn has_match(
    theory: &Arc<Theory>,
    eqs: &[Equal<LNTerm>],
    bindable: impl Fn(&LVar) -> bool,
    replies: Option<&UnifyReplies>,
) -> Result<Option<bool>, Error> {
    let Some((packet, _, ids)) = match_request(theory, eqs, bindable)? else {
        return Ok(None);
    };
    let request = match replies {
        Some(memo) => Some((memo, match_words(&packet, &ids)?)),
        None => None,
    };
    if let Some((memo, words)) = &request {
        let stored = memo.match_exists.lock().unwrap().get(words).copied();
        count_match_lookup(memo, stored.is_some());
        if stored.is_some() {
            return Ok(stored);
        }
    }
    initialize()?;
    let rows = packet.rows();
    let found = LEAN_THREAD.with(|_| {
        // SAFETY: the shim takes owned copies of all slices and returns a scalar.
        match unsafe {
            tamarin_lean_theory_match_exists(
                theory.flags(),
                WordSlice::new(theory.free()),
                theory.ac(),
                rows.as_ptr(),
                rows.len(),
                WordSlice::new(&packet.equations),
                WordSlice::new(&ids),
            )
        } {
            1 => Ok(true),
            2 => Ok(false),
            // 0 is a malformed packet; it is never read as "no match".
            status => Err(Error::InvalidStatus(status)),
        }
    })?;
    if let Some((memo, words)) = request {
        let mut stored = memo.match_exists.lock().unwrap();
        if stored.len() >= MATCH_MEMO {
            stored.clear();
        }
        stored.insert(words, found);
    }
    Ok(Some(found))
}

impl Packet {
    /// The packet of `terms` over the operators of `theory`, with a root for
    /// each term in order. `None` when a term is outside the theory.
    pub(super) fn encode_total<'a>(
        theory: &Arc<Theory>,
        terms: impl IntoIterator<Item = &'a LNTerm>,
    ) -> Result<Option<Self>, Error> {
        let mut packet = Self::over(theory);
        let mut scratch = Default::default();
        for t in terms {
            cancellation::check().map_err(|_| Error::Cancelled)?;
            let Some(id) = packet.encode_theory_on(t, &mut scratch) else {
                return Ok(None);
            };
            packet.equations.push(id);
        }
        Ok(Some(packet))
    }

    /// The term of a row of postfix tokens `[kind, id, aux]` and its sort.
    /// `variable` reads a variable token: kind 0 names a variable by `id`
    /// with the sort `aux`, and the naming export writes kinds 5 to 9.
    pub(super) fn read_image(
        &self,
        tokens: &[u64],
        variable: impl FnMut(u64, u64, u64) -> Result<LVar, Error>,
    ) -> Result<(LNTerm, Option<LSort>), Error> {
        self.read_image_on(tokens, variable, &mut Vec::new())
    }

    /// [`Self::read_image`] on a stack the caller keeps for the next image.
    fn read_image_on(
        &self,
        tokens: &[u64],
        mut variable: impl FnMut(u64, u64, u64) -> Result<LVar, Error>,
        stack: &mut Vec<(LNTerm, Option<LSort>)>,
    ) -> Result<(LNTerm, Option<LSort>), Error> {
        let (tokens, rest) = tokens.as_chunks::<3>();
        if !rest.is_empty() {
            return Err(Error::InvalidStatus(255));
        }
        stack.clear();
        for &[k, id, aux] in tokens {
            let value = match k {
                0 | 5..=9 => {
                    let v = variable(k, id, aux)?;
                    (Term::Lit(Lit::Var(v)), Some(v.sort))
                }
                1 => {
                    let name = self.names.get(id).ok_or(Error::InvalidAtom(id))?;
                    let s = sort_of_name(&name);
                    if sort_word(s) != aux {
                        return Err(Error::InvalidAtom(id));
                    }
                    (Term::Lit(Lit::Con(name)), Some(s))
                }
                _ => {
                    let (f, arity, s) = self
                        .theory
                        .as_ref()
                        .and_then(|theory| theory.decode(k, id))
                        .ok_or(Error::InvalidStatus(255))?;
                    if aux != arity as u64 {
                        return Err(Error::InvalidStatus(255));
                    }
                    let start = stack
                        .len()
                        .checked_sub(arity)
                        .ok_or(Error::InvalidStatus(255))?;
                    let mut sorted = true;
                    let children = stack.drain(start..).map(|(t, actual)| {
                        sorted &= actual.is_some_and(|actual| subsort(actual, s));
                        t
                    });
                    // `f_app` keeps the arguments of a free operator as they
                    // are: they go straight into the term's slice.
                    let term = match f {
                        FunSym::NoEq(_) | FunSym::List => Term::App(f, children.collect()),
                        _ => f_app(f, children.collect()),
                    };
                    (term, sorted.then_some(s))
                }
            };
            stack.push(value);
        }
        if stack.len() != 1 {
            return Err(Error::InvalidStatus(255));
        }
        stack.pop().ok_or(Error::InvalidStatus(255))
    }

    /// The variable of the request that a token of kind 0 names.
    pub(super) fn input_variable(&self, kind: u64, id: u64, aux: u64) -> Result<LVar, Error> {
        let sort = sort(aux)?;
        self.variables
            .get(id)
            .filter(|v| kind == 0 && v.sort == sort)
            .ok_or(Error::InvalidVariable(id))
    }

    pub(super) fn read_term(&self, words: &[u64]) -> Result<LNTerm, Error> {
        self.read_image(words, |kind, id, aux| self.input_variable(kind, id, aux))
            .map(|(t, _)| t)
    }
}

fn sort(word: u64) -> Result<LSort, Error> {
    match word {
        0 => Ok(LSort::Pub),
        1 => Ok(LSort::Fresh),
        2 => Ok(LSort::Msg),
        3 => Ok(LSort::Node),
        4 => Ok(LSort::Nat),
        _ => Err(Error::InvalidStatus(255)),
    }
}

/// One arm of a matcher's reply: the binding of every packet variable, of
/// which those in `keys` are the matcher's answer and every other must be
/// left alone.
struct Arm<'a> {
    keys: &'a FxHashSet<LVar>,
    bindings: Vec<Option<LNTerm>>,
}
impl<'a> Arm<'a> {
    fn new(width: usize, keys: &'a FxHashSet<LVar>) -> Self {
        Self {
            keys,
            bindings: vec![None; width],
        }
    }

    fn binding(&mut self, packet: &Packet, words: &[u64]) -> Result<(), Error> {
        let [key, expected, tokens @ ..] = words else {
            return Err(Error::InvalidStatus(255));
        };
        let var = packet
            .variables
            .get(*key)
            .ok_or(Error::InvalidVariable(*key))?;
        if sort_word(var.sort) != *expected {
            return Err(Error::InvalidStatus(255));
        }
        let (term, actual) =
            packet.read_image(tokens, |kind, id, aux| packet.input_variable(kind, id, aux))?;
        let slot = self
            .bindings
            .get_mut(*key as usize)
            .ok_or(Error::InvalidVariable(*key))?;
        if !actual.is_some_and(|s| subsort(s, var.sort)) || slot.replace(term).is_some() {
            return Err(Error::InvalidStatus(255));
        }
        Ok(())
    }

    fn finish(self, packet: &Packet, answers: &mut Substitutions) -> Result<(), Error> {
        let images = self
            .bindings
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or(Error::InvalidStatus(255))?;
        let pairs = packet.variables.values().iter().copied().zip(images);
        let mut bindings = Vec::with_capacity(self.keys.len());
        for (var, image) in pairs {
            if self.keys.contains(&var) {
                bindings.push((var, image));
            } else if image != Term::Lit(Lit::Var(var)) {
                return Err(Error::InvalidStatus(255));
            }
        }
        bindings.sort_unstable_by_key(|(v, _)| *v);
        answers.push(bindings);
        Ok(())
    }
}

pub(super) fn header(reply: &MatchRows) -> Result<u64, Error> {
    if reply.count() != 1 || reply.row_size(0, 0)? != 1 {
        return Err(Error::InvalidStatus(255));
    }
    let mut word = [0];
    if reply.copy_row(0, 0, &mut word)? != 1 {
        return Err(Error::InvalidStatus(255));
    }
    Ok(word[0])
}

fn decode(packet: &Packet, reply: &[u64], keys: &FxHashSet<LVar>) -> Result<Substitutions, Error> {
    let mut rows = rows_of(reply);
    if rows.next() != Some(Some(&[1])) {
        return Err(Error::InvalidStatus(255));
    }
    let width = packet.variables.len();
    let mut answers = Vec::new();
    let mut current = None;
    for row in rows {
        cancellation::check().map_err(|_| Error::Cancelled)?;
        let row = row.ok_or(Error::InvalidStatus(255))?;
        if row.is_empty() {
            if let Some(arm) = current.replace(Arm::new(width, keys)) {
                arm.finish(packet, &mut answers)?;
            }
        } else {
            current
                .as_mut()
                .ok_or(Error::InvalidStatus(255))?
                .binding(packet, row)?;
        }
    }
    if let Some(arm) = current {
        arm.finish(packet, &mut answers)?;
    }
    Ok(answers)
}

#[cfg(test)]
#[path = "wire_tests.rs"]
mod wire_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn binding_rows_preserve_sharing_and_reject_invalid_terms_and_domains() {
        use crate::function_symbols::{AcSym, FunSym};
        // Multisets alone: union is the AC symbol with id 2.
        let theory = Arc::new(Theory::new(&crate::maude_sig::mset_maude_sig()).unwrap());
        let mut packet = Packet::over(&theory);
        let x = LVar::new("a", LSort::Msg, 0);
        let y = LVar::new("b", LSort::Msg, 0);
        packet.variables.intern(x).unwrap();
        packet.variables.intern(y).unwrap();
        // The matcher binds x; y is left alone.
        let keys = [x].into_iter().collect();
        let mut arm = Arm::new(2, &keys);
        for malformed in [
            vec![0, 2, 1, 9, 0],                            // unknown atom
            vec![0, 2, 4, 2, 2],                            // missing children
            vec![0, 2, 0, 1, 3],                            // y is not a Node
            vec![0, 2, 0, 9, 2],                            // unknown variable
            vec![0, 2, 0, 1, 2, 0, 1, 2],                   // two roots
            vec![1, 0, 0, 1, 2],                            // wrong key sort
            vec![2, 2, 0, 1, 2],                            // unknown key
            vec![0, 2, 0, 1, 2, 0, 1, 2, 4, 0, 2],          // mult, not in the theory
            vec![0, 2, 0, 1, 2, 0, 1, 2, 2, 2, 2],          // id 2 of another kind
            vec![0, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 4, 2, 3], // wrong arity
        ] {
            assert!(arm.binding(&packet, &malformed).is_err());
        }
        arm.binding(&packet, &[1, 2, 0, 1, 2]).unwrap();
        arm.binding(&packet, &[0, 2, 0, 1, 2, 0, 1, 2, 4, 2, 2])
            .unwrap();
        let mut answers = Vec::new();
        arm.finish(&packet, &mut answers).unwrap();
        let w = Term::Lit(Lit::Var(y));
        assert_eq!(
            answers,
            vec![vec![(
                x,
                f_app(FunSym::Ac(AcSym::Union), vec![w.clone(), w])
            )]]
        );
        let mut incomplete = Arm::new(2, &keys);
        incomplete.binding(&packet, &[0, 2, 0, 1, 2]).unwrap();
        assert!(incomplete.binding(&packet, &[0, 2, 0, 1, 2]).is_err());
        assert!(incomplete.finish(&packet, &mut answers).is_err());
        // A variable outside the keys must keep its own value.
        let mut moved = Arm::new(2, &keys);
        moved.binding(&packet, &[0, 2, 0, 1, 2]).unwrap();
        moved.binding(&packet, &[1, 2, 0, 0, 2]).unwrap();
        assert!(moved.finish(&packet, &mut answers).is_err());
    }
}
