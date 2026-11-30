//! The port of Maude's unification algorithm (`tamarin_theory_maude_unify`)
//! on the terms of a Maude `unify` command, under Maude's ranks
//! ([`crate::maude_ranks`]), with its reply as the substitutions Maude's
//! reply parses to.
//!
//! The request is the command's terms as the Maude backend writes them: a
//! variable `xN` of a sort is the variable with identifier `N` of that sort,
//! and a name constant `p(k)` (and `f`, `c`, `n`, `t`) is the name with
//! identifier `k` of that sort. The export lists the bindings of every
//! unifier in Maude's order and numbers the unifier's own variables in the
//! order of Maude's `#1, #2, …` from the least identifier above the
//! request's variables. The reply is read here into the parsed form of a
//! Maude reply: each unifier as the bindings `xN:Sort --> term` in order,
//! with `#k` as `FreshVar(k, sort)` and every application built as the reply
//! parser builds it ([`crate::term::f_app`]), so that the Maude backend's own
//! decoding takes it from there.
use super::total::{reply_words, rows_of, UnifyReplies};
use crate::function_symbols::FunSym;
use crate::lean_unification::LEAN_THREAD;
use crate::lean_unification::{initialize, sort_word, Error, MatchRows, Theory, Watch, WordSlice};
use crate::lterm::LSort;
use crate::maude_ranks::MaudeRanks;
use crate::maude_types::{MSubst, MTerm, MaudeLit};
use crate::term::{f_app, Term};
use tamarin_algebra_sys::tamarin_lean_theory_maude_unify;
use tamarin_utils::cancellation;

/// What the port made of a request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum PortReply {
    /// Maude's unifiers, in Maude's order, as its reply parses.
    Unifiers(Vec<MSubst>),
    /// The port ran out of fuel, or an answer did not fit in words.
    GaveUp,
    /// A term is outside the theory's operators.
    Unencodable,
}

/// The node rows of the terms of a request and the root of each term.
#[derive(Default)]
pub(super) struct Rows {
    pub(super) nodes: Vec<Vec<u64>>,
    /// Whether a fact's arguments (`list(cons(…))`) are written, as the row
    /// `5, children…`; otherwise such a term is outside the request.
    pub(super) lists: bool,
}

impl Rows {
    /// Append `t` in postorder and return its row, or `None` for a term
    /// outside the theory's operators.
    pub(super) fn term(&mut self, theory: &Theory, t: &MTerm) -> Option<u64> {
        let row = match t {
            Term::Lit(MaudeLit::MaudeVar(id, s)) => vec![0, *id, sort_word(*s)],
            Term::Lit(MaudeLit::MaudeConst(id, s)) => vec![1, *id, sort_word(*s)],
            Term::Lit(MaudeLit::FreshVar(..)) => return None,
            Term::App(FunSym::List, args) if self.lists => {
                let mut row = Vec::with_capacity(args.len() + 1);
                row.push(5);
                for a in args.iter() {
                    row.push(self.term(theory, a)?);
                }
                row
            }
            Term::App(f, args) => {
                let (kind, id) = theory.encode(*f, args.len())?;
                let mut row = Vec::with_capacity(args.len() + 2);
                row.extend([kind, id]);
                for a in args.iter() {
                    row.push(self.term(theory, a)?);
                }
                row
            }
        };
        self.nodes.push(row);
        Some(self.nodes.len() as u64 - 1)
    }
}

pub(super) fn sort(word: u64) -> Result<LSort, Error> {
    match word {
        0 => Ok(LSort::Pub),
        1 => Ok(LSort::Fresh),
        2 => Ok(LSort::Msg),
        3 => Ok(LSort::Node),
        4 => Ok(LSort::Nat),
        _ => Err(Error::InvalidStatus(255)),
    }
}

/// The variables of a request, by identifier and sort word, and the least
/// identifier above them.
pub(super) struct Scope {
    pub(super) query: rustc_hash::FxHashSet<(u64, u64)>,
    pub(super) fresh: u64,
}

impl Scope {
    pub(super) fn of(rows: &Rows) -> Self {
        let query: rustc_hash::FxHashSet<_> = rows
            .nodes
            .iter()
            .filter(|row| row[0] == 0)
            .map(|row| (row[1], row[2]))
            .collect();
        let fresh = query.iter().map(|(id, _)| id + 1).max().unwrap_or(0);
        Self { query, fresh }
    }

    /// The variable of a reply with identifier `id` and sort word `s`: the
    /// unifier's variable `#(id - fresh + 1)` from `fresh` on, below it a
    /// variable of the request, which it must be. So the reading renames the
    /// variables that are not the request's injectively and keeps the others.
    pub(super) fn variable(&self, id: u64, s: u64) -> Result<MTerm, Error> {
        if id >= self.fresh {
            Ok(Term::Lit(MaudeLit::FreshVar(id - self.fresh + 1, sort(s)?)))
        } else if self.query.contains(&(id, s)) {
            Ok(Term::Lit(MaudeLit::MaudeVar(id, sort(s)?)))
        } else {
            Err(Error::InvalidVariable(id))
        }
    }
}

/// The term of a binding row's postfix tokens `[kind, id, aux]`.
fn read_image(theory: &Theory, tokens: &[u64], scope: &Scope) -> Result<MTerm, Error> {
    let (tokens, rest) = tokens.as_chunks::<3>();
    if !rest.is_empty() {
        return Err(Error::InvalidStatus(255));
    }
    let mut stack: Vec<MTerm> = Vec::new();
    for &[kind, id, aux] in tokens {
        let term = match kind {
            0 => scope.variable(id, aux)?,
            1 => Term::Lit(MaudeLit::MaudeConst(id, sort(aux)?)),
            _ => {
                let (_, arity, _) = theory.decode(kind, id).ok_or(Error::InvalidStatus(255))?;
                if aux != arity as u64 {
                    return Err(Error::InvalidStatus(255));
                }
                let start = stack
                    .len()
                    .checked_sub(arity)
                    .ok_or(Error::InvalidStatus(255))?;
                let args: Vec<_> = stack.drain(start..).collect();
                application(theory, kind, id, args)?
            }
        };
        stack.push(term);
    }
    match <[MTerm; 1]>::try_from(stack) {
        Ok([t]) => Ok(t),
        Err(_) => Err(Error::InvalidStatus(255)),
    }
}

/// The application of the operator of `kind` and `id` to `args`, built as
/// the reply parser builds it: a product modulo AC of any number of factors
/// is flattened and sorted, and so are the arguments of a commutative
/// operator.
pub(super) fn application(
    theory: &Theory,
    kind: u64,
    id: u64,
    args: Vec<MTerm>,
) -> Result<MTerm, Error> {
    let (f, arity, _) = theory.decode(kind, id).ok_or(Error::InvalidStatus(255))?;
    let fits = match f {
        FunSym::Ac(_) => args.len() >= 2,
        _ => args.len() == arity,
    };
    if !fits {
        return Err(Error::InvalidStatus(255));
    }
    Ok(match f {
        // The reply parser keeps a free application's arguments.
        FunSym::NoEq(_) => Term::App(f, args.into()),
        _ => f_app(f, args),
    })
}

/// The unifiers of the reply words: after the status row, for each unifier
/// an empty row and then a row `[N, sort, tokens…]` for each variable `xN` of
/// the request. A unifier that binds a variable twice is malformed: the
/// prover would keep the last binding, a reader of the rows in order the
/// first.
pub(super) fn read_unifiers(
    theory: &Theory,
    words: &[u64],
    scope: &Scope,
) -> Result<Vec<MSubst>, Error> {
    let mut rows = rows_of(words);
    rows.next(); // the status row
    let mut unifiers: Vec<MSubst> = Vec::new();
    for row in rows {
        cancellation::check().map_err(|_| Error::Cancelled)?;
        let row = row.ok_or(Error::InvalidStatus(255))?;
        match row {
            [] => unifiers.push(Vec::new()),
            [id, s, tokens @ ..] => {
                if !scope.query.contains(&(*id, *s)) {
                    return Err(Error::InvalidVariable(*id));
                }
                let key = (sort(*s)?, *id);
                let unifier = unifiers.last_mut().ok_or(Error::InvalidStatus(255))?;
                if unifier.iter().any(|(bound, _)| *bound == key) {
                    return Err(Error::InvalidStatus(255));
                }
                unifier.push((key, read_image(theory, tokens, scope)?));
            }
            _ => return Err(Error::InvalidStatus(255)),
        }
    }
    Ok(unifiers)
}

/// The key of a request of the port in [`UnifyReplies`]: the fuel, then each
/// node row behind its length, then the roots of the equations.
///
/// The export's reply is a function of its arguments alone (it is a pure
/// Lean function): the theory's flags, free symbols and AC symbols, the rank
/// rows, the fuel, the node rows and the roots. The theory and the ranks are
/// fixed for the session whose replies the store keeps (both are built once
/// from the module every handle of the session loads), so the key holds the
/// rest. The variables of a request are the identifiers of the command's
/// `xN`, and the port names the unifier's own variables from the least
/// identifier above them, so the fresh names of a reply are a function of
/// the key too. Two more things end a call: the interrupt watch, which stops
/// it on cancellation or when it asked more than `work` questions, and the
/// fuel. A stopped call returns an error ([`Watch::finish`]) and nothing is
/// kept; a reply that gave up on the fuel, or whose answer did not fit in
/// words, is a function of the key and is kept like any other.
pub(super) fn port_key(rows: &Rows, equations: &[u64], fuel: u64) -> Box<[u64]> {
    let size = rows.nodes.iter().map(|row| row.len() + 1).sum::<usize>();
    let mut key = Vec::with_capacity(2 + size + equations.len());
    key.push(fuel);
    key.push(rows.nodes.len() as u64);
    for row in &rows.nodes {
        key.push(row.len() as u64);
        key.extend_from_slice(row);
    }
    key.extend_from_slice(equations);
    key.into_boxed_slice()
}

/// Run the port on the equations `sides` of a Maude `unify` command.
/// `fuel` bounds the port's recursion; `work` bounds the questions of the
/// call (zero for no bound), past which it is stopped like every other
/// interruptible export.
///
/// With `replies`, a reply is kept under [`port_key`] and read again for a
/// request with the same key, through the request's own tables.
pub(crate) fn maude_unify(
    theory: &Theory,
    ranks: &MaudeRanks,
    sides: &[(MTerm, MTerm)],
    fuel: u64,
    work: u64,
    replies: Option<&UnifyReplies>,
) -> Result<PortReply, Error> {
    let mut rows = Rows::default();
    let mut equations = Vec::with_capacity(2 * sides.len());
    for (lhs, rhs) in sides {
        for t in [lhs, rhs] {
            let Some(root) = rows.term(theory, t) else {
                return Ok(PortReply::Unencodable);
            };
            equations.push(root);
        }
    }
    let scope = Scope::of(&rows);
    let request = replies.map(|memo| (memo, port_key(&rows, &equations, fuel)));
    if let Some((memo, key)) = &request
        && let Some(words) = memo.port_reply(key)
    {
        return read_reply(theory, &words, &scope);
    }
    let rank_rows = ranks.rows(theory);
    let rank_slices: Vec<_> = rank_rows.iter().map(|r| WordSlice::new(r)).collect();
    let node_slices: Vec<_> = rows.nodes.iter().map(|r| WordSlice::new(r)).collect();
    initialize()?;
    let mut watch = Watch::new("Maude unification", work);
    let words = LEAN_THREAD.with(|_| {
        // SAFETY: the shim copies every slice, which outlives the call, and
        // writes the watch, which outlives it too. MatchRows owns the single
        // output reference and releases it on every exit.
        let raw = unsafe {
            tamarin_lean_theory_maude_unify(
                theory.flags(),
                WordSlice::new(theory.free()),
                theory.ac(),
                rank_slices.as_ptr(),
                rank_slices.len(),
                fuel,
                node_slices.as_ptr(),
                node_slices.len(),
                WordSlice::new(&equations),
                watch.raw(),
            )
        };
        // A stopped call returned no reply.
        watch.finish()?;
        reply_words(&MatchRows::new(raw)?)
    })?;
    let reply = read_reply(theory, &words, &scope)?;
    // Only a reply that was read is kept.
    if let Some((memo, key)) = request {
        memo.store_port_reply(key, words.into());
    }
    Ok(reply)
}

/// What the reply `words` of the port says, read through the tables `scope`
/// of its request.
fn read_reply(theory: &Theory, words: &[u64], scope: &Scope) -> Result<PortReply, Error> {
    match rows_of(words).next() {
        Some(Some([1])) => Ok(PortReply::Unifiers(read_unifiers(theory, words, scope)?)),
        Some(Some([3])) => Ok(PortReply::GaveUp),
        // 0 is a malformed packet, which the rows above never are.
        Some(Some([status])) => Err(Error::InvalidStatus(*status as u8)),
        _ => Err(Error::InvalidStatus(255)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::function_symbols::AcSym;
    use crate::maude_sig::{minimal_maude_sig, xor_maude_sig};
    use std::sync::Arc;

    fn var(id: u64, s: LSort) -> MTerm {
        Term::Lit(MaudeLit::MaudeVar(id, s))
    }

    fn fresh(k: u64) -> MTerm {
        Term::Lit(MaudeLit::FreshVar(k, LSort::Fresh))
    }

    fn xor(args: Vec<MTerm>) -> MTerm {
        f_app(FunSym::Ac(AcSym::Xor), args)
    }

    /// A command of a captured Maude 3.5.1 session on this module, and the
    /// reply Maude printed:
    ///
    /// ```text
    /// unify in MSG : tamxor(x0:Fresh,x1:Fresh) =? tamxor(x2:Msg,x3:Msg) .
    /// Unifier 1
    /// x0:Fresh --> #1:Fresh
    /// x1:Fresh --> #2:Fresh
    /// x2:Msg --> #1:Fresh
    /// x3:Msg --> #2:Fresh
    ///
    /// Unifier 2
    /// x0:Fresh --> #1:Fresh
    /// x1:Fresh --> #2:Fresh
    /// x2:Msg --> #2:Fresh
    /// x3:Msg --> #1:Fresh
    /// ```
    #[test]
    fn the_port_reads_as_maudes_reply() {
        let sig = minimal_maude_sig(false).merge(xor_maude_sig()).refresh();
        let theory = Arc::new(Theory::new(&sig).unwrap());
        let ranks = MaudeRanks::new(&sig);
        let sides = [(
            xor(vec![var(0, LSort::Fresh), var(1, LSort::Fresh)]),
            xor(vec![var(2, LSort::Msg), var(3, LSort::Msg)]),
        )];
        let reply = maude_unify(&theory, &ranks, &sides, 1 << 20, 0, None).expect("the port runs");
        let binding = |id, s, k| ((s, id), fresh(k));
        let (f, m) = (LSort::Fresh, LSort::Msg);
        assert_eq!(
            reply,
            PortReply::Unifiers(vec![
                vec![
                    binding(0, f, 1),
                    binding(1, f, 2),
                    binding(2, m, 1),
                    binding(3, m, 2)
                ],
                vec![
                    binding(0, f, 1),
                    binding(1, f, 2),
                    binding(2, m, 2),
                    binding(3, m, 1)
                ],
            ])
        );
        // The parser reads Maude's own reply to the same.
        let printed = b"Unifier 1\nx0:Fresh --> #1:Fresh\nx1:Fresh --> #2:Fresh\n\
            x2:Msg --> #1:Fresh\nx3:Msg --> #2:Fresh\n\nUnifier 2\nx0:Fresh --> #1:Fresh\n\
            x1:Fresh --> #2:Fresh\nx2:Msg --> #2:Fresh\nx3:Msg --> #1:Fresh\n";
        let parsed = crate::maude_parse::parse_unify_reply_with_sig(printed, &sig).unwrap();
        assert_eq!(reply, PortReply::Unifiers(parsed));
    }

    /// The store of replies gives a repeated request the reply the port
    /// gives, keeps a request with other fuel apart, and keeps nothing of a
    /// call the watch stopped.
    #[test]
    fn a_kept_reply_is_the_ports_reply() {
        use std::sync::atomic::Ordering;
        let sig = minimal_maude_sig(false).merge(xor_maude_sig()).refresh();
        let theory = Arc::new(Theory::new(&sig).unwrap());
        let ranks = MaudeRanks::new(&sig);
        let sides = [(
            xor(vec![var(0, LSort::Fresh), var(1, LSort::Fresh)]),
            xor(vec![var(2, LSort::Msg), var(3, LSort::Msg)]),
        )];
        let port = |fuel, work, memo| maude_unify(&theory, &ranks, &sides, fuel, work, memo);
        let alone = port(1 << 20, 0, None).expect("the port runs");
        let memo = UnifyReplies::default();
        let counts = |memo: &UnifyReplies| {
            (
                memo.port_hits.load(Ordering::Relaxed),
                memo.port_misses.load(Ordering::Relaxed),
            )
        };
        assert_eq!(port(1 << 20, 0, Some(&memo)), Ok(alone.clone()));
        assert_eq!(counts(&memo), (0, 1));
        assert_eq!(port(1 << 20, 0, Some(&memo)), Ok(alone.clone()));
        assert_eq!(counts(&memo), (1, 1));
        // Fuel is part of the key: the same terms with other fuel are
        // another request, kept apart from the first.
        assert_eq!(port(1, 0, Some(&memo)), port(1, 0, None));
        assert_eq!(counts(&memo), (1, 2));
        assert_eq!(memo.port_replies(), 2);
        // A call stopped by its work bound replies nothing and keeps nothing.
        let stopped = UnifyReplies::default();
        assert!(matches!(
            port(1 << 20, 1, Some(&stopped)),
            Err(Error::SearchBudget { .. })
        ));
        assert_eq!(stopped.port_replies(), 0);
    }

    /// Applications in an image are built as the reply parser builds them.
    #[test]
    fn images_are_built_as_the_parser_builds_them() {
        let sig = minimal_maude_sig(false).merge(xor_maude_sig()).refresh();
        let theory = Arc::new(Theory::new(&sig).unwrap());
        // x0 --> tamxor(#2:Msg, tamXCFUpair(#1:Msg, f(5)), #1:Msg) with the
        // unifier's variables from 7 on.
        let (xor_kind, xor_id) = theory.encode(FunSym::Ac(AcSym::Xor), 2).unwrap();
        let pair = crate::function_symbols::FunSym::NoEq(crate::function_symbols::pair_sym());
        let (pair_kind, pair_id) = theory.encode(pair, 2).unwrap();
        let tokens = [
            0, 8, 2, // #2
            0, 7, 2, // #1
            1, 5, 1, // f(5)
            pair_kind, pair_id, 2, xor_kind, xor_id, 2, 0, 7, 2, // #1
            xor_kind, xor_id, 2,
        ];
        let scope = Scope {
            query: [(0, 2)].into_iter().collect(),
            fresh: 7,
        };
        let read = read_image(&theory, &tokens, &scope).unwrap();
        let printed = b"Unifier 1\nx0:Msg --> tamxor(#2:Msg, tamXCFUpair(#1:Msg, f(5)), #1:Msg)\n";
        let parsed = crate::maude_parse::parse_unify_reply_with_sig(printed, &sig).unwrap();
        assert_eq!(parsed, vec![vec![((LSort::Msg, 0), read)]]);
    }

    /// A variable below the unifier's own must be one of the request, with
    /// its sort: no other reading keeps the variables apart.
    #[test]
    fn a_variable_below_the_witnesses_is_one_of_the_request() {
        let sig = minimal_maude_sig(false).merge(xor_maude_sig()).refresh();
        let theory = Arc::new(Theory::new(&sig).unwrap());
        let scope = Scope {
            query: [(0, 2)].into_iter().collect(),
            fresh: 7,
        };
        assert_eq!(
            read_image(&theory, &[0, 0, 2], &scope),
            Ok(var(0, LSort::Msg))
        );
        assert_eq!(read_image(&theory, &[0, 7, 1], &scope), Ok(fresh(1)));
        assert_eq!(
            read_image(&theory, &[0, 3, 2], &scope),
            Err(Error::InvalidVariable(3))
        );
        assert_eq!(
            read_image(&theory, &[0, 0, 1], &scope),
            Err(Error::InvalidVariable(0))
        );
    }

    /// A unifier that binds a variable of the request twice is malformed.
    #[test]
    fn a_repeated_binding_is_malformed() {
        let sig = minimal_maude_sig(false).merge(xor_maude_sig()).refresh();
        let theory = Arc::new(Theory::new(&sig).unwrap());
        let scope = Scope {
            query: [(0, 2), (1, 2)].into_iter().collect(),
            fresh: 7,
        };
        // Rows: the status, an empty row opening a unifier, then
        // `[id, sort, tokens…]`, each preceded by its length.
        let words = |bindings: &[[u64; 5]]| {
            let mut words = vec![1, 1, 0];
            for binding in bindings {
                words.push(5);
                words.extend(binding);
            }
            words
        };
        let (x0, x1) = ([0, 2, 0, 7, 2], [1, 2, 0, 8, 2]);
        let image = |k| Term::Lit(MaudeLit::FreshVar(k, LSort::Msg));
        assert_eq!(
            read_unifiers(&theory, &words(&[x0, x1]), &scope),
            Ok(vec![vec![
                ((LSort::Msg, 0), image(1)),
                ((LSort::Msg, 1), image(2))
            ]])
        );
        assert_eq!(
            read_unifiers(&theory, &words(&[x0, x1, [0, 2, 0, 8, 2]]), &scope),
            Err(Error::InvalidStatus(255))
        );
    }

    /// A term with a wrapper outside the theory is not sent.
    #[test]
    fn a_fact_wrapper_is_unencodable() {
        let sig = minimal_maude_sig(false).merge(xor_maude_sig()).refresh();
        let theory = Arc::new(Theory::new(&sig).unwrap());
        let ranks = MaudeRanks::new(&sig);
        let list = Term::App(FunSym::List, vec![var(0, LSort::Msg)].into());
        let sides = [(list.clone(), list)];
        assert_eq!(
            maude_unify(&theory, &ranks, &sides, 1 << 20, 0, None),
            Ok(PortReply::Unencodable)
        );
    }
}
