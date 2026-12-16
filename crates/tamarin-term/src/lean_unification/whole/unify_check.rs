//! The check of a proposed family of unifiers (`tamarin_theory_unify_check`):
//! a family that Rust computed for a request of the total unifier is a
//! complete, sound, domain-restricted set of unifiers of that request when
//! the export accepts its rows (`theoryUnifyCheck_correct`).
//!
//! # What the rows say, and what the prover reads
//!
//! The export reads a member literally: each request variable listed in it
//! goes to the term of its row, simultaneously, every variable of a term is
//! the variable of its identifier, and nothing is renamed. The prover reads a
//! member of a unification answer ([`Substitutions`]) as a fresh
//! substitution (`SubstVFresh`): a request variable outside its domain stays
//! itself, and the variables of its range are fresh, in the member and apart
//! from the request, whatever their names. The consumers of an answer
//! rename them before they apply a member (`freshToFree`, or the uniform
//! renaming of `composeVFresh` and of the equation store's `applyBound`), or
//! only compare which places of the range share a variable (`isRenaming`).
//! `applyBound`'s lift of system variables looks at names: it takes a range
//! variable spelled like an unbound variable of the left sides of its own
//! request for that variable. On a family that is sound under the fresh
//! reading it has nothing to lift: the request's two sides share no
//! variable, AC and C are regular, so a member that left a left-side
//! variable unbound would keep it on one side only and not be a unifier.
//! Proved-only therefore refuses a nonempty lift as an error
//! (`refuse_lift_on_proved_only` in tamarin-theory's equation store), and the
//! fresh reading is the only one its families are used under.
//! So a variable of a range that happens to be spelled like a variable of
//! the request is not that variable: `{y ↦ x, z ↦ x}` with `x` unbound says
//! `y` and `z` are one fresh variable and `x` is free. The Maude backend
//! lists such members: `composeVFresh` renames the range of a free unifier
//! above the variables it binds or names, not above the request's others,
//! so a witness can land on the name of one of them.
//!
//! [`propose`] writes the rows of that fresh reading, so that the export's
//! literal reading of them is the member as the prover applies it:
//!
//! * every variable of the request has a row, under its identifier and sort
//!   in the request's packet, in the packet's order: its image where the
//!   member binds it, and the variable itself (`x ↦ x`) where it does not;
//! * every variable of a range, whatever its name, gets an identifier above
//!   all of the request's (the identifiers from the packet's number of
//!   variables on, one per distinct variable of the member's range), so it is
//!   read as a variable apart from the request, as the prover reads it. Only
//!   the row of an unbound variable names a variable of the request.
//!
//! A member whose domain has a variable outside the request is not written:
//! the export says nothing about that variable, and the prover would bind
//! it. Nor is a term outside the theory.
//!
//! The family the caller then uses is the one the rows read back to
//! ([`Proposal::family`]), compared with the family proposed, names and
//! all: a row that names its own variable as no binding, any other row as a
//! binding, each identifier above the request's as the variable of the
//! member it was written for, and a row that names a variable of the request
//! anywhere else as rows [`propose`] never writes. A family that does not
//! read back to itself is not proposed. The names the range variables keep
//! are the Maude backend's own: they decide the numbering of later
//! witnesses and the printed names, never which instances a member has, so
//! an accepted proposal is, read as the prover reads it, a complete set of
//! unifiers of the request.
use super::total::{family_has_member, reply_words, rows_of, Unifiers, UnifyReplies};
use super::Packet;
use crate::function_symbols::FunSym;
use crate::lean_unification::{
    initialize, sort_word, Error, MatchRows, Substitutions, Theory, Watch, WordSlice, LEAN_THREAD,
};
use crate::lterm::sort_of_name;
use crate::lterm::{LNTerm, LVar};
use crate::rewriting::Equal;
use crate::term::Term;
use crate::vterm::Lit;
use rustc_hash::FxHashMap;
use std::sync::Arc;
use tamarin_algebra_sys::{tamarin_lean_theory_unify_check, tamarin_lean_theory_unify_checked};

/// The most rows of a family that are proposed to the check. The export
/// reads the rows by a recursion as deep as their number: 21504 rows (a
/// family of 1024 members over 20 variables) were checked on a thread with
/// the default 2 MB stack and 46080 overflowed it. Its time grows faster
/// than the number of members, too (6.5 s for those 1024 without hints).
/// The largest family the corpus proposes has under 1000 rows.
pub(crate) const MAX_ROWS: usize = 8192;

/// What the check made of a proposed family.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum UnifyCheck {
    /// The family is a complete set of unifiers of the request.
    Accepted,
    /// Refused, with no guarantee: `reason` 1 the rows of member `member` do
    /// not name the request's variables as member 0 does, 2 a term of member
    /// `member` has no sort at or below its variable's, 3 member `member` is
    /// no unifier, 4 member `member` of the total unifier's family is an
    /// instance of no proposed member.
    Refused { reason: u64, member: u64 },
    /// The export did not read the request or the rows.
    Malformed,
    /// The export gave up. Its statement allows it; it never does.
    GaveUp,
}

/// The verdict of the check's reply row `row`.
fn verdict_of(row: Option<Option<&[u64]>>) -> Result<UnifyCheck, Error> {
    Ok(match row {
        Some(Some([1])) => UnifyCheck::Accepted,
        Some(Some(&[2, reason, member])) => UnifyCheck::Refused { reason, member },
        Some(Some([0])) => UnifyCheck::Malformed,
        Some(Some([3])) => UnifyCheck::GaveUp,
        _ => return Err(Error::InvalidStatus(255)),
    })
}

/// A family of unifiers written as the rows of the check for one request.
pub(crate) struct Proposal {
    packet: Packet,
    /// For each member an empty row, then a row `[id, sort, tokens…]` for
    /// each variable of the request, in the packet's order.
    rows: Vec<Vec<u64>>,
    /// The family the rows read back to, which is the family proposed.
    family: Substitutions,
}

/// The rows of `family` for the request `eqs` of the total unifier, each
/// member read as the prover reads it (see the module documentation), or
/// `None` where a member binds a variable outside the request, a term is
/// outside the theory, or the rows do not read back to `family`.
pub(crate) fn propose(
    theory: &Arc<Theory>,
    eqs: &[Equal<LNTerm>],
    family: &Substitutions,
) -> Result<Option<Proposal>, Error> {
    let Some(packet) = Packet::encode_total(theory, eqs.iter().flat_map(|e| [&e.lhs, &e.rhs]))?
    else {
        return Ok(None);
    };
    let mut rows = Vec::with_capacity(family.len() * (packet.variables.len() + 1));
    let mut witnesses = Vec::with_capacity(family.len());
    for member in family {
        tamarin_utils::cancellation::check().map_err(|_| Error::Cancelled)?;
        let Some(names) = write_member(&packet, theory, member, &mut rows) else {
            return Ok(None);
        };
        witnesses.push(names);
    }
    // The family proposed is the one the rows read back to, and it is
    // proposed only if that is the family the caller computed.
    let Some(family) = read_family(&packet, &rows, &witnesses)?.filter(|read| read == family)
    else {
        return Ok(None);
    };
    Ok(Some(Proposal {
        packet,
        rows,
        family,
    }))
}

/// Append the rows of `member` and return the variables of its range by
/// their identifiers above the request's, or `None` where it cannot be
/// written.
///
/// A variable of the range gets an identifier above the request's even
/// where it is spelled like a variable of the request: the prover reads it
/// as fresh, so the export must too.
fn write_member(
    packet: &Packet,
    theory: &Theory,
    member: &[(LVar, LNTerm)],
    rows: &mut Vec<Vec<u64>>,
) -> Option<Vec<LVar>> {
    // A binding of a variable outside the request is about nothing the
    // export sees.
    if member
        .iter()
        .any(|(v, _)| packet.variables.id(*v).is_none())
    {
        return None;
    }
    let first = packet.variables.len() as u64;
    let mut witnesses: Vec<LVar> = Vec::new();
    let mut ids: FxHashMap<LVar, u64> = FxHashMap::default();
    rows.push(Vec::new());
    for (id, x) in packet.variables.values().iter().enumerate() {
        let mut row = vec![id as u64, sort_word(x.sort)];
        match member.iter().find(|(v, _)| v == x) {
            None => row.extend([0, id as u64, sort_word(x.sort)]),
            Some((_, image)) => {
                let mut witness = |v: LVar| {
                    Some(*ids.entry(v).or_insert_with(|| {
                        witnesses.push(v);
                        first + witnesses.len() as u64 - 1
                    }))
                };
                write_term(packet, theory, image, &mut witness, &mut row)?;
            }
        }
        rows.push(row);
    }
    Some(witnesses)
}

/// Append the postfix tokens `[kind, id, aux]` of `t`: a variable as
/// `0, variable(v), sort`, a name as `1, id, sort`, an application as its
/// arguments and then `kind, id, arity`, a product modulo AC as nested binary
/// products.
fn write_term(
    packet: &Packet,
    theory: &Theory,
    t: &LNTerm,
    variable: &mut impl FnMut(LVar) -> Option<u64>,
    out: &mut Vec<u64>,
) -> Option<()> {
    match t {
        Term::Lit(Lit::Var(v)) => {
            if !theory.declares_sort(v.sort) {
                return None;
            }
            out.extend([0, variable(*v)?, sort_word(v.sort)]);
        }
        Term::Lit(Lit::Con(n)) => {
            out.extend([1, packet.names.id(*n)?, sort_word(sort_of_name(n))]);
        }
        Term::App(f, args) => {
            let (kind, id) = theory.encode(*f, args.len())?;
            match f {
                FunSym::Ac(_) => {
                    let (head, rest) = args.split_first()?;
                    write_term(packet, theory, head, variable, out)?;
                    for arg in rest {
                        write_term(packet, theory, arg, variable, out)?;
                        out.extend([kind, id, 2]);
                    }
                }
                _ => {
                    for arg in args.iter() {
                        write_term(packet, theory, arg, variable, out)?;
                    }
                    out.extend([kind, id, args.len() as u64]);
                }
            }
        }
    }
    Some(())
}

/// A form of `member` that two members share when one is the other up to an
/// injective renaming of the variables of their images and the order of the
/// arguments of AC and C operators, for the hints of the check: the image of
/// each variable of the request in the packet's order, with every variable
/// of an image written as the sorted list of the places where it occurs
/// (the request variable whose image holds it and the operators and
/// argument positions above it, any position below an AC or C operator) and
/// the arguments of AC and C operators sorted. Members with different forms
/// are not renamings of each other; members with one form may still not be
/// renamings, which costs a hint only its use. `None` for a member outside
/// the theory.
fn renamed_form(packet: &Packet, theory: &Theory, member: &[(LVar, LNTerm)]) -> Option<Vec<u64>> {
    /// Where each variable occurs: one path per occurrence.
    fn places(
        theory: &Theory,
        t: &LNTerm,
        path: &mut Vec<u64>,
        out: &mut FxHashMap<LVar, Vec<Vec<u64>>>,
    ) -> Option<()> {
        match t {
            Term::Lit(Lit::Var(v)) => out.entry(*v).or_default().push(path.clone()),
            Term::Lit(Lit::Con(_)) => {}
            Term::App(f, args) => {
                let (kind, id) = theory.encode(*f, args.len())?;
                let unordered = matches!(f, FunSym::Ac(_) | FunSym::C(_));
                for (i, arg) in args.iter().enumerate() {
                    path.extend([kind, id, if unordered { u64::MAX } else { i as u64 }]);
                    places(theory, arg, path, out)?;
                    path.truncate(path.len() - 3);
                }
            }
        }
        Some(())
    }
    /// The words of `t` with each variable as its class and the arguments of
    /// AC and C operators sorted, behind a length.
    fn write(
        packet: &Packet,
        theory: &Theory,
        t: &LNTerm,
        class: &FxHashMap<LVar, u64>,
        out: &mut Vec<u64>,
    ) -> Option<()> {
        match t {
            Term::Lit(Lit::Var(v)) => out.extend([0, *class.get(v)?, sort_word(v.sort)]),
            Term::Lit(Lit::Con(n)) => {
                out.extend([1, packet.names.id(*n)?, sort_word(sort_of_name(n))]);
            }
            Term::App(f, args) => {
                let (kind, id) = theory.encode(*f, args.len())?;
                let mut children = Vec::with_capacity(args.len());
                for arg in args.iter() {
                    let mut words = Vec::new();
                    write(packet, theory, arg, class, &mut words)?;
                    children.push(words);
                }
                if matches!(f, FunSym::Ac(_) | FunSym::C(_)) {
                    children.sort_unstable();
                }
                out.extend([2, kind, id, args.len() as u64]);
                for words in children {
                    out.push(words.len() as u64);
                    out.extend(words);
                }
            }
        }
        Some(())
    }
    let images: Vec<(u64, LNTerm)> = packet
        .variables
        .values()
        .iter()
        .enumerate()
        .map(|(id, x)| {
            let image = member
                .iter()
                .find(|(v, _)| v == x)
                .map_or_else(|| Term::Lit(Lit::Var(*x)), |(_, t)| t.clone());
            (id as u64, image)
        })
        .collect();
    let mut occurrences: FxHashMap<LVar, Vec<Vec<u64>>> = FxHashMap::default();
    let mut path = Vec::new();
    for (id, image) in &images {
        path.clear();
        path.push(*id);
        places(theory, image, &mut path, &mut occurrences)?;
    }
    // A variable's class is the rank of its sorted places among all of them.
    let mut signatures: Vec<(Vec<Vec<u64>>, LVar)> = occurrences
        .into_iter()
        .map(|(v, mut paths)| {
            paths.sort_unstable();
            (paths, v)
        })
        .collect();
    signatures.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let mut class: FxHashMap<LVar, u64> = FxHashMap::default();
    let mut rank = 0u64;
    for (i, (paths, v)) in signatures.iter().enumerate() {
        if i > 0 && signatures[i - 1].0 != *paths {
            rank += 1;
        }
        class.insert(*v, rank);
    }
    let mut out = Vec::new();
    for (id, image) in &images {
        let mut words = Vec::new();
        write(packet, theory, image, &class, &mut words)?;
        out.extend([*id, words.len() as u64]);
        out.extend(words);
    }
    Some(out)
}

/// The family the rows of [`propose`] read back to, the inverse of
/// [`write_member`]: the rows of each member, the row of `x` that names `x`
/// itself as no binding and any other row as a binding, an identifier above
/// the request's as the variable of `witnesses` it was written for, each
/// member's bindings in the order of their variables. `None` for rows that
/// are not such rows, among them a row that names a variable of the request
/// other than as its own unbound variable.
fn read_family(
    packet: &Packet,
    rows: &[Vec<u64>],
    witnesses: &[Vec<LVar>],
) -> Result<Option<Substitutions>, Error> {
    packet.theory()?;
    let first = packet.variables.len() as u64;
    let mut family: Substitutions = Vec::with_capacity(witnesses.len());
    for row in rows {
        tamarin_utils::cancellation::check().map_err(|_| Error::Cancelled)?;
        let [id, s, tokens @ ..] = row.as_slice() else {
            if !row.is_empty() {
                return Ok(None);
            }
            family.push(Vec::new());
            continue;
        };
        let at = family.len().wrapping_sub(1);
        let (Some(member), Some(names)) = (family.last_mut(), witnesses.get(at)) else {
            return Ok(None);
        };
        let Some(x) = packet
            .variables
            .get(*id)
            .filter(|x| sort_word(x.sort) == *s)
        else {
            return Ok(None);
        };
        // The row of an unbound variable, and the only row that names a
        // variable of the request.
        if tokens == [0, *id, *s] {
            continue;
        }
        let read = packet.read_image(tokens, |kind, v, aux| {
            let at = v.checked_sub(first).ok_or(Error::InvalidVariable(v))?;
            let var = *names.get(at as usize).ok_or(Error::InvalidVariable(v))?;
            if kind == 0 && sort_word(var.sort) == aux {
                Ok(var)
            } else {
                Err(Error::InvalidVariable(v))
            }
        });
        let image = match read {
            Ok((image, _)) => image,
            Err(Error::Cancelled) => return Err(Error::Cancelled),
            Err(_) => return Ok(None),
        };
        member.push((x, image));
    }
    for member in &mut family {
        member.sort_unstable_by_key(|(v, _)| *v);
    }
    Ok(Some(family))
}

impl Proposal {
    /// The number of rows written for the check.
    pub(crate) fn row_count(&self) -> usize {
        self.rows.len()
    }

    /// The family the rows read back to: the family proposed.
    pub(crate) fn family(&self) -> &Substitutions {
        &self.family
    }

    pub(crate) fn into_family(self) -> Substitutions {
        self.family
    }

    /// Hints for the check: for each member of `proved`, the family of the
    /// total unifier in its order, the proposed member to try first. That is
    /// a member whose rows are those of the proved member up to the names of
    /// the variables of its range (the member at the same place first), else
    /// one of the same shape (every variable written as one variable of its
    /// sort), else the member at the same place. Hints only order the
    /// export's search.
    pub(crate) fn hints(&self, proved: &Substitutions) -> Result<Vec<u64>, Error> {
        let theory = self.packet.theory()?;
        let first = self.packet.variables.len() as u64;
        // The rows of each proposed member, whose range variables are
        // numbered in the order of their first occurrence, and its shape.
        let mut rows: Vec<Vec<u64>> = Vec::with_capacity(self.family.len());
        let mut shapes: Vec<Vec<u64>> = Vec::with_capacity(self.family.len());
        for row in &self.rows {
            match row.as_slice() {
                [] => {
                    rows.push(Vec::new());
                    shapes.push(Vec::new());
                }
                [_, s, tokens @ ..] => {
                    let shape = shapes.last_mut().ok_or(Error::InvalidStatus(255))?;
                    shape.push(*s);
                    for &[kind, id, aux] in tokens.as_chunks::<3>().0 {
                        shape.extend([kind, if kind == 0 { 0 } else { id }, aux]);
                    }
                    let member = rows.last_mut().ok_or(Error::InvalidStatus(255))?;
                    member.extend_from_slice(row);
                }
                _ => return Err(Error::InvalidStatus(255)),
            }
        }
        // The first member with given rows, and with a given shape.
        let mut by_rows: FxHashMap<&[u64], usize> = FxHashMap::default();
        let mut by_shape: FxHashMap<&[u64], usize> = FxHashMap::default();
        for (j, (member, shape)) in rows.iter().zip(&shapes).enumerate() {
            by_rows.entry(member.as_slice()).or_insert(j);
            by_shape.entry(shape.as_slice()).or_insert(j);
        }
        // The first proposed member with a given form up to the names of
        // its range and the order of AC and C arguments ([`renamed_form`]).
        let forms: Vec<Option<Vec<u64>>> = self
            .family
            .iter()
            .map(|member| renamed_form(&self.packet, theory, member))
            .collect();
        let mut by_form: FxHashMap<&[u64], usize> = FxHashMap::default();
        for (j, form) in forms.iter().enumerate() {
            if let Some(form) = form {
                by_form.entry(form.as_slice()).or_insert(j);
            }
        }
        let mut hints = Vec::with_capacity(proved.len());
        for (at, member) in proved.iter().enumerate() {
            if let Some(form) = renamed_form(&self.packet, theory, member) {
                let hint = if forms.get(at).and_then(Option::as_ref) == Some(&form) {
                    Some(at)
                } else {
                    by_form.get(form.as_slice()).copied()
                };
                if let Some(hint) = hint {
                    hints.push(hint as u64);
                    continue;
                }
            }
            let mut written = Vec::new();
            let mut shape = Vec::new();
            let mut numbered: FxHashMap<LVar, u64> = FxHashMap::default();
            let mut fits = true;
            for (id, x) in self.packet.variables.values().iter().enumerate() {
                written.extend([id as u64, sort_word(x.sort)]);
                shape.push(sort_word(x.sort));
                match member.iter().find(|(v, _)| v == x) {
                    None => {
                        written.extend([0, id as u64, sort_word(x.sort)]);
                        shape.extend([0, 0, sort_word(x.sort)]);
                    }
                    Some((_, t)) => {
                        // Every variable of a range as a witness, as
                        // `write_member` numbers it.
                        let mut number = |v: LVar| {
                            let next = first + numbered.len() as u64;
                            Some(*numbered.entry(v).or_insert(next))
                        };
                        fits &= write_term(&self.packet, theory, t, &mut number, &mut written)
                            .is_some()
                            && write_term(&self.packet, theory, t, &mut |_| Some(0), &mut shape)
                                .is_some();
                    }
                }
            }
            let hint = if !fits || rows.get(at) == Some(&written) {
                at
            } else if let Some(&j) = by_rows.get(written.as_slice()) {
                j
            } else if shapes.get(at) == Some(&shape) {
                at
            } else {
                by_shape.get(shape.as_slice()).copied().unwrap_or(at)
            };
            hints.push(hint as u64);
        }
        Ok(hints)
    }

    /// Run the check with `hints`, or take its verdict from `replies`, and
    /// say which. The export stops, with [`Error::Cancelled`] or
    /// [`Error::SearchBudget`], when the request is cancelled or the check
    /// takes more than `work` steps (zero for no bound).
    pub(crate) fn check(
        &self,
        hints: &[u64],
        replies: Option<&UnifyReplies>,
        work: u64,
    ) -> Result<(UnifyCheck, bool), Error> {
        // The verdict is a function of the request and the rows: the hints
        // only order the search.
        let key = match replies {
            Some(memo) => {
                let words = self.check_words(self.packet.request_words()?);
                if let Some(verdict) = memo.check(&words) {
                    return Ok((verdict, true));
                }
                Some((memo, words))
            }
            None => None,
        };
        let theory = self.packet.theory()?;
        initialize()?;
        let rows = self.packet.rows();
        let family: Vec<_> = self.rows.iter().map(|r| WordSlice::new(r)).collect();
        let mut watch = Watch::new("unifier check", work);
        let words = LEAN_THREAD.with(|_| {
            // SAFETY: the shim copies every slice, which outlives the call,
            // and writes the watch, which outlives it too. MatchRows owns the
            // single output reference and releases it on every exit.
            let raw = unsafe {
                tamarin_lean_theory_unify_check(
                    theory.flags(),
                    WordSlice::new(theory.free()),
                    theory.ac(),
                    rows.as_ptr(),
                    rows.len(),
                    WordSlice::new(&self.packet.equations),
                    family.as_ptr(),
                    family.len(),
                    WordSlice::new(hints),
                    watch.raw(),
                )
            };
            // A stopped call returned no reply.
            watch.finish()?;
            reply_words(&MatchRows::new(raw)?)
        })?;
        let verdict = verdict_of(rows_of(&words).next())?;
        if let Some((memo, words)) = key {
            memo.store_check(words, verdict);
        }
        Ok((verdict, false))
    }

    /// The key of the verdict on these rows in [`UnifyReplies`]: the words
    /// of the request, `request`, then the rows, each behind its length.
    fn check_words(&self, request: Box<[u64]>) -> Box<[u64]> {
        let mut words = request.into_vec();
        words.push(self.rows.len() as u64);
        for row in &self.rows {
            words.push(row.len() as u64);
            words.extend(row);
        }
        words.into_boxed_slice()
    }

    /// The total unifier's family for the request of the proposal, as
    /// [`super::total::unify`] lists it, with the check's verdict on the
    /// proposal from the same run of the unifier, and whether the family
    /// came from `replies`.
    ///
    /// The export `tamarin_theory_unify_checked` replies the reply of
    /// `tamarin_theory_unify_check` on the rows, with hints of its own, and
    /// then the reply of `tamarin_theory_unify` (`theoryUnifyChecked_eq`).
    /// The check's reply is one row, so the first row is the verdict and the
    /// rows after it are the family.
    ///
    /// Where `replies` holds the family, it is read from there and the
    /// verdict is `None`: the caller checks only if it has to
    /// ([`Self::check`]). Where it holds the verdict and not the family, the
    /// family is asked of the total unifier alone. The export stops like
    /// that of [`Self::check`], with `work` its bound.
    pub(crate) fn unify_checked(
        &self,
        replies: Option<&UnifyReplies>,
        work: u64,
    ) -> Result<(Unifiers, Option<UnifyCheck>, bool), Error> {
        let request = self.packet.request_words()?;
        let mut key = None;
        if let Some(memo) = replies {
            if let Some(reply) = memo.family(&request) {
                return Ok((Unifiers::of_reply(self.packet.clone(), reply)?, None, true));
            }
            let words = self.check_words(request.clone());
            if let Some(verdict) = memo.check(&words) {
                let (family, reused) =
                    super::total::unify_packet(self.packet.clone(), replies, work)?;
                return Ok((family, Some(verdict), reused));
            }
            key = Some((memo, words));
        }
        let theory = self.packet.theory()?;
        initialize()?;
        let rows = self.packet.rows();
        let family: Vec<_> = self.rows.iter().map(|r| WordSlice::new(r)).collect();
        let mut watch = Watch::new("unifier check", work);
        let words = LEAN_THREAD.with(|_| {
            // SAFETY: the shim copies every slice, which outlives the call,
            // and writes the watch, which outlives it too. MatchRows owns the
            // single output reference and releases it on every exit.
            let raw = unsafe {
                tamarin_lean_theory_unify_checked(
                    theory.flags(),
                    WordSlice::new(theory.free()),
                    theory.ac(),
                    rows.as_ptr(),
                    rows.len(),
                    WordSlice::new(&self.packet.equations),
                    family.as_ptr(),
                    family.len(),
                    watch.raw(),
                )
            };
            // A stopped call returned no reply.
            watch.finish()?;
            reply_words(&MatchRows::new(raw)?)
        })?;
        drop(rows);
        // The verdict row, behind its length, then the family's rows.
        let (&size, rest) = words.split_first().ok_or(Error::InvalidStatus(255))?;
        let (row, reply) = usize::try_from(size)
            .ok()
            .and_then(|n| rest.split_at_checked(n))
            .ok_or(Error::InvalidStatus(255))?;
        let verdict = verdict_of(Some(Some(row)))?;
        let reply: Arc<[u64]> = reply.into();
        // Only the reply of a call that finished is kept, with its status row.
        if family_has_member(&reply).is_none() {
            return Err(Error::InvalidStatus(255));
        }
        if let Some((memo, words)) = key {
            memo.store_family(request, reply.clone());
            memo.store_check(words, verdict);
        }
        Ok((
            Unifiers::of_reply(self.packet.clone(), reply)?,
            Some(verdict),
            false,
        ))
    }

    /// The rows written for the check.
    #[cfg(test)]
    pub(crate) fn rows(&self) -> &[Vec<u64>] {
        &self.rows
    }
}

#[cfg(test)]
#[path = "unify_check_tests.rs"]
mod tests;
