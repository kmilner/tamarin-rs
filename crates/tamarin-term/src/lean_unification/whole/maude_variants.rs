//! The contract export of Maude's `get variants` listings in the algebra
//! library (`tamarin_theory_maude_variants`, [`proved_maude_variants`]), on
//! the query of a Maude `get variants` command and the equations of the
//! module the Maude backend writes, under Maude's ranks
//! ([`crate::maude_ranks`]), with its reply as the substitutions Maude's
//! reply parses to.
//!
//! The export runs the generator of Maude's listings, with every answer of
//! its matcher checked. Its family needs no checker: on a canonical table it
//! is a complete set of variants of the query (`theoryMaudeVariants_correct`).
//! The request is the observations of the command's term and the module's
//! equations in the order the module text lists them, each with the variables
//! the text gives it. The reply lists, for each variant in Maude's order, the
//! binding of every query variable in Maude's order; the variant's variable
//! `k` is Maude's `#(k+1)` (or `%(k+1)`), which the reply parser reads as
//! `FreshVar(k + 1, sort)`. It is read here into the parsed form of Maude's
//! reply, so that the Maude backend's own decoding takes it from there.
use super::maude_unify::{application, sort, Rows, Scope};
use super::reduction::ReductionTable;
use super::total::{reply_words, rows_of};
use crate::function_symbols::FunSym;
use crate::lean_unification::LEAN_THREAD;
use crate::lean_unification::{initialize, Error, MatchRows, Theory, Watch, WordSlice};
use crate::lterm::Name;
use crate::maude_ranks::MaudeRanks;
use crate::maude_sig::MaudeSig;
use crate::maude_types::{lterm_to_mterm_global, ConvCtx, MSubst, MTerm, MaudeLit};
use crate::term::Term;
use tamarin_algebra_sys::tamarin_lean_theory_maude_variants;

/// What the contract export made of a request.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum VariantsReply {
    /// Maude's variants, in Maude's order, as its reply parses.
    Variants(Vec<MSubst>),
    /// The export gave up, and says why.
    GaveUp(GaveUp),
    /// A term is outside the theory's operators.
    Unencodable,
    /// The table does not number the name constants of the equations as the
    /// request does ([`crate::maude_types::equation_names`]), so a name
    /// could be one atom in the table and another in the request. The
    /// session's table never does; this is a guard.
    Named,
}

/// Why the contract export gave up: the reason word `r` of its reply
/// `#[3, r]`. It is advice, which no statement of the export specifies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GaveUp {
    /// The search ran out of its fuel or its work bound (`1`). The same
    /// search with the same bounds runs out again.
    Exhausted,
    /// The module's equations are not AC-coherent, or an observation has a
    /// kind-level product of an operator at the top of a left side (`2`).
    Incoherent,
    /// The module's equations and the table's rules are not instances of
    /// each other (`3`).
    Rules,
    /// A structural check of the module, the search or its family failed
    /// (`4`).
    Check,
    /// Anything else (`5`).
    Other,
}

impl GaveUp {
    fn of_word(word: u64) -> Result<Self, Error> {
        Ok(match word {
            1 => Self::Exhausted,
            2 => Self::Incoherent,
            3 => Self::Rules,
            4 => Self::Check,
            5 => Self::Other,
            _ => return Err(Error::InvalidStatus(255)),
        })
    }
}

/// The equations of the module of `sig` in the order the module text lists
/// them, each side converted as the text writes it (`emit_rrule`: one
/// context for both sides, left side first), except that the name constants
/// of the equations are numbered once for all of them, as in the table and
/// the query ([`ConvCtx::with_names`]). Without such names, which is every
/// theory the Maude backend can load, that is the module text.
pub(crate) fn module_equations(sig: &MaudeSig) -> Vec<(MTerm, MTerm)> {
    let names = crate::maude_types::equation_names(sig);
    sig.rrules()
        .iter()
        .map(|rule| {
            let mut ctx = ConvCtx::with_names(&names);
            let lhs = lterm_to_mterm_global(&rule.lhs, &mut ctx);
            let rhs = lterm_to_mterm_global(&rule.rhs, &mut ctx);
            (lhs, rhs)
        })
        .collect()
}

/// The identifier of a variant's variable `k` in a reply of the contract
/// export: `2^63 + k`, Maude's `#(k+1)`.
const VARIANT_VARIABLES: u64 = 1 << 63;

/// Run the contract export `tamarin_theory_maude_variants` on the term
/// `query` of a `get variants` command: the observations of the certificate
/// checker's request (the arguments of a fact, or the term itself) over the
/// session's rewrite `table`, with Maude's `ranks` of the module, its
/// `equations` ([`module_equations`]) in the order the module text lists
/// them, and the `fuel` of every recursion of the search and of its number of
/// layers; `work` bounds the questions of the call (zero for no bound), past
/// which it gives up.
///
/// A family it lists is, on a canonical table, a complete set of variants of
/// the observations with exactly the listed substitutions, without a run of
/// the checker (`theoryMaudeVariants_correct`). With Maude's ranks and module
/// it is Maude's listing, in Maude's order and numbering, and it is read into
/// the parsed form of Maude's reply.
///
/// The observations are written with the identifiers the command gives its
/// variables and names, so that
/// the export orders them as Maude does. The table's rules are schematic, so
/// only a name could mean one thing in the table and another in the request.
/// The export reads a name of the request that the table has as that table
/// name and any other as a name of its own (`SessionWire.name`), so the
/// command converts the name constants of the equations, `names`
/// ([`crate::maude_types::equation_names`]), to the identifiers the table
/// gives them ([`ConvCtx::with_names`]), and so do the module's `equations`.
/// A table that numbers its names otherwise is [`VariantsReply::Named`]
/// here, and a term outside the theory is [`VariantsReply::Unencodable`].
///
/// A give-up says why ([`GaveUp`]); a call stopped by its work bound gave
/// up for [`GaveUp::Exhausted`].
pub(crate) fn proved_maude_variants(
    table: &ReductionTable,
    ranks: &MaudeRanks,
    equations: &[(MTerm, MTerm)],
    names: &[Name],
    query: &MTerm,
    fuel: u64,
    work: u64,
) -> Result<VariantsReply, Error> {
    let packet = table.packet();
    let theory = packet.theory()?;
    if packet.names.values() != names {
        return Ok(VariantsReply::Named);
    }
    let observations = match query {
        Term::App(FunSym::List, args) => args.as_ref(),
        other => std::slice::from_ref(other),
    };
    let mut rows = Rows::default();
    let mut roots = Vec::with_capacity(observations.len());
    for observation in observations {
        let Some(root) = rows.term(theory, observation) else {
            return Ok(VariantsReply::Unencodable);
        };
        roots.push(root);
    }
    let scope = Scope {
        fresh: VARIANT_VARIABLES,
        ..Scope::of(&rows)
    };
    let mut module = Rows::default();
    let mut sides = Vec::with_capacity(2 * equations.len());
    for (lhs, rhs) in equations {
        for side in [lhs, rhs] {
            let Some(root) = module.term(theory, side) else {
                return Ok(VariantsReply::Unencodable);
            };
            sides.push(root);
        }
    }
    let rank_rows = ranks.rows(theory);
    let list_row = ranks.list_row();
    let rank_slices: Vec<_> = rank_rows
        .iter()
        .chain(std::iter::once(&list_row))
        .map(|r| WordSlice::new(r))
        .collect();
    let table_rows = packet.rows();
    let extra: Vec<_> = rows.nodes.iter().map(|r| WordSlice::new(r)).collect();
    let module_rows: Vec<_> = module.nodes.iter().map(|r| WordSlice::new(r)).collect();
    initialize()?;
    let mut watch = Watch::new("proved Maude variants", work);
    let words = LEAN_THREAD.with(|_| {
        // SAFETY: the shim copies every slice, which outlives the call, and
        // writes the watch, which outlives it too. MatchRows owns the single
        // output reference and releases it on every exit.
        let raw = unsafe {
            tamarin_lean_theory_maude_variants(
                theory.flags(),
                WordSlice::new(theory.free()),
                theory.ac(),
                table_rows.as_ptr(),
                table_rows.len(),
                WordSlice::new(&packet.equations),
                extra.as_ptr(),
                extra.len(),
                WordSlice::new(&roots),
                rank_slices.as_ptr(),
                rank_slices.len(),
                fuel,
                module_rows.as_ptr(),
                module_rows.len(),
                WordSlice::new(&sides),
                watch.raw(),
            )
        };
        // A stopped call returned no reply. A call stopped by its work
        // bound gave up; a cancelled one is the caller's to report.
        match watch.finish() {
            Err(Error::SearchBudget { .. }) => return Ok(None),
            other => other?,
        }
        reply_words(&MatchRows::new(raw)?).map(Some)
    })?;
    let Some(words) = words else {
        return Ok(VariantsReply::GaveUp(GaveUp::Exhausted));
    };
    let mut reply = rows_of(&words);
    match reply.next() {
        Some(Some(&[1, more])) => {
            let nodes: Vec<&[u64]> = rows
                .nodes
                .iter()
                .map(Vec::as_slice)
                .chain(
                    (0..more)
                        .map(|_| reply.next().flatten())
                        .collect::<Option<Vec<_>>>()
                        .ok_or(Error::InvalidStatus(255))?,
                )
                .collect();
            read_family(theory, &nodes, reply, &scope).map(VariantsReply::Variants)
        }
        Some(Some(&[3, reason])) => Ok(VariantsReply::GaveUp(GaveUp::of_word(reason)?)),
        // 0 is a malformed request, which the rows above never are.
        Some(Some([status])) => Err(Error::InvalidStatus(*status as u8)),
        _ => Err(Error::InvalidStatus(255)),
    }
}

/// The variants of the family rows `family` of the contract export, over
/// the request's rows followed by the reply's further rows (`nodes`): each
/// row the (variable, image) node pairs of the query's variables, in Maude's
/// order. A node is read as [`super::maude_unify::read_unifiers`] reads a
/// token, so that a variant reads as Maude's reply parses.
///
/// `theoryMaudeVariants_correct` is about the members as the export writes
/// them, read literally: a variable of the query inside an image is that
/// variable, and a variable the member does not key keeps itself. The prover
/// reads a member as a substitution with a fresh range, and keeps the last
/// binding of a repeated variable. The two readings agree when every member
/// keys each variable of the query exactly once and no image has a variable
/// of the query, so a reply with any other member is malformed. The pinned
/// export writes every member so (`TheoryMaudeVariants.emitD`); this reading
/// does not rely on it.
fn read_family<'a>(
    theory: &Theory,
    nodes: &[&[u64]],
    family: impl Iterator<Item = Option<&'a [u64]>>,
    scope: &Scope,
) -> Result<Vec<MSubst>, Error> {
    // Children precede their parents. `open[i]` says whether the term of
    // node `i` has a variable of the query.
    let mut terms: Vec<MTerm> = Vec::with_capacity(nodes.len());
    let mut open: Vec<bool> = Vec::with_capacity(nodes.len());
    for row in nodes {
        let (term, has_query_variable) = match **row {
            [0, id, s] => {
                let variable = scope.variable(id, s)?;
                let query = matches!(variable, Term::Lit(MaudeLit::MaudeVar(..)));
                (variable, query)
            }
            [1, id, s] => (Term::Lit(MaudeLit::MaudeConst(id, sort(s)?)), false),
            [kind, id, ref children @ ..] => {
                let mut query = false;
                let args = children
                    .iter()
                    .map(|&child| {
                        let child = usize::try_from(child)
                            .ok()
                            .filter(|child| *child < terms.len())
                            .ok_or(Error::InvalidStatus(255))?;
                        query |= open[child];
                        Ok(terms[child].clone())
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                (application(theory, kind, id, args)?, query)
            }
            _ => return Err(Error::InvalidStatus(255)),
        };
        terms.push(term);
        open.push(has_query_variable);
    }
    let node = |at: u64| {
        usize::try_from(at)
            .ok()
            .filter(|at| *at < terms.len())
            .ok_or(Error::InvalidStatus(255))
    };
    let mut variants = Vec::new();
    let mut keyed = rustc_hash::FxHashSet::default();
    for row in family {
        tamarin_utils::cancellation::check().map_err(|_| Error::Cancelled)?;
        let (pairs, []) = row.ok_or(Error::InvalidStatus(255))?.as_chunks::<2>() else {
            return Err(Error::InvalidStatus(255));
        };
        keyed.clear();
        let mut variant = Vec::with_capacity(pairs.len());
        for &[key, image] in pairs {
            let key = match *nodes[node(key)?] {
                [0, id, s] if scope.query.contains(&(id, s)) && keyed.insert((id, s)) => {
                    (sort(s)?, id)
                }
                _ => return Err(Error::InvalidStatus(255)),
            };
            let image = node(image)?;
            if open[image] {
                return Err(Error::InvalidStatus(255));
            }
            variant.push((key, terms[image].clone()));
        }
        if keyed.len() != scope.query.len() {
            return Err(Error::InvalidStatus(255));
        }
        variants.push(variant);
    }
    Ok(variants)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::function_symbols::{exp_sym, fst_sym, pmult_sym, FunSym};
    use crate::lterm::LSort;
    use crate::maude_sig::{dh_maude_sig, minimal_maude_sig, pair_maude_sig};
    use crate::maude_types::MaudeLit;
    use crate::term::Term;
    use std::sync::Arc;

    fn module(sig: &MaudeSig) -> (Arc<Theory>, MaudeRanks, Vec<(MTerm, MTerm)>) {
        (
            Arc::new(Theory::new(sig).unwrap()),
            MaudeRanks::new(sig),
            module_equations(sig),
        )
    }

    fn table(sig: &MaudeSig, theory: &Arc<Theory>) -> ReductionTable {
        ReductionTable::new(theory, sig).unwrap().unwrap()
    }

    fn var(id: u64) -> MTerm {
        Term::Lit(MaudeLit::MaudeVar(id, LSort::Msg))
    }

    fn app(f: FunSym, args: Vec<MTerm>) -> MTerm {
        Term::App(f, args.into())
    }

    /// A command of a captured Maude 3.5.1 session (the Tutorial theory) and
    /// Maude's reply: the contract export's reply parses to the same
    /// substitutions.
    ///
    /// ```text
    /// get variants in MSG : list(cons(x0:Msg,cons(tamXCFUfst(x0:Msg),cons(tamXCFUfst(x0:Msg),nil)))) .
    /// ```
    #[test]
    fn a_pairing_query_reads_as_maudes_reply() {
        let sig = minimal_maude_sig(false).merge(pair_maude_sig()).refresh();
        let (theory, ranks, equations) = module(&sig);
        let fst = || app(FunSym::NoEq(fst_sym()), vec![var(0)]);
        let query = app(FunSym::List, vec![var(0), fst(), fst()]);
        let reply = proved_maude_variants(
            &table(&sig, &theory),
            &ranks,
            &equations,
            &[],
            &query,
            1 << 20,
            0,
        )
        .unwrap();
        let maude = crate::maude_parse::parse_variants_reply(
            b"\nVariant 1\nrewrites: 0\n\
              TOP: list(cons(#1:Msg, cons(tamXCFUfst(#1:Msg), cons(tamXCFUfst(#1:Msg), nil))))\n\
              x0:Msg --> #1:Msg\n\nVariant 2\nrewrites: 2\n\
              TOP: list(cons(tamXCFUpair(%1:Msg, %2:Msg), cons(%1:Msg, cons(%1:Msg, nil))))\n\
              x0:Msg --> tamXCFUpair(%1:Msg, %2:Msg)\n\nNo more variants.\nrewrites: 2\n",
            &sig,
        )
        .unwrap();
        assert_eq!(reply, VariantsReply::Variants(maude));
    }

    /// A command of a captured Maude 3.5.1 session on Diffie-Hellman (the
    /// `native_shared_exponent` fixture), whose six variants come from two
    /// layers of narrowing, and Maude's reply: products come back as the
    /// reply parser builds them. A term outside the theory is not sent.
    ///
    /// ```text
    /// get variants in MSG : list(cons(x0:Fresh,cons(x1:Msg,cons(tamXCFUexp(p(2),x1:Msg),
    ///   cons(tamXCFUexp(tamXCFUexp(p(2),x1:Msg),x0:Fresh),nil))))) .
    /// ```
    #[test]
    fn a_diffie_hellman_query_reads_as_maudes_reply() {
        let sig = minimal_maude_sig(false)
            .merge(dh_maude_sig())
            .merge(pair_maude_sig())
            .refresh();
        let (theory, ranks, equations) = module(&sig);
        let exp = |a, b| app(FunSym::NoEq(exp_sym()), vec![a, b]);
        let g = || Term::Lit(MaudeLit::MaudeConst(2, LSort::Pub));
        let x0 = Term::Lit(MaudeLit::MaudeVar(0, LSort::Fresh));
        let query = app(
            FunSym::List,
            vec![
                x0.clone(),
                var(1),
                exp(g(), var(1)),
                exp(exp(g(), var(1)), x0),
            ],
        );
        let table = table(&sig, &theory);
        let reply =
            proved_maude_variants(&table, &ranks, &equations, &[], &query, 1 << 20, 0).unwrap();
        let maude = crate::maude_parse::parse_variants_reply(
            b"\nVariant 1\nrewrites: 1\nTOP: t\nx0:Fresh --> #1:Fresh\nx1:Msg --> #2:Msg\n\
              \nVariant 2\nrewrites: 8\nTOP: t\nx0:Fresh --> %1:Fresh\nx1:Msg --> tamXCFUone\n\
              \nVariant 3\nrewrites: 8\nTOP: t\nx0:Fresh --> %2:Fresh\n\
              x1:Msg --> tammult(%1:Msg, tamXCFUinv(%2:Fresh))\n\
              \nVariant 4\nrewrites: 8\nTOP: t\nx0:Fresh --> %1:Fresh\nx1:Msg --> tamXCFUinv(%1:Fresh)\n\
              \nVariant 5\nrewrites: 8\nTOP: t\nx0:Fresh --> %3:Fresh\n\
              x1:Msg --> tammult(%1:Msg, tamXCFUinv(tammult(%2:Msg, %3:Fresh)))\n\
              \nVariant 6\nrewrites: 8\nTOP: t\nx0:Fresh --> %2:Fresh\n\
              x1:Msg --> tamXCFUinv(tammult(%1:Msg, %2:Fresh))\n\
              \nNo more variants.\nrewrites: 8\n",
            &sig,
        )
        .unwrap();
        assert_eq!(maude.len(), 6);
        assert_eq!(reply, VariantsReply::Variants(maude));
        // Out of fuel, the contract export gives up, and says so; so does
        // its search out of work.
        assert_eq!(
            proved_maude_variants(&table, &ranks, &equations, &[], &query, 1, 0),
            Ok(VariantsReply::GaveUp(GaveUp::Exhausted))
        );
        assert_eq!(
            proved_maude_variants(&table, &ranks, &equations, &[], &query, 1 << 20, 1),
            Ok(VariantsReply::GaveUp(GaveUp::Exhausted))
        );
        let foreign = app(FunSym::NoEq(pmult_sym()), vec![var(0), var(1)]);
        assert_eq!(
            proved_maude_variants(&table, &ranks, &equations, &[], &foreign, 1 << 20, 0),
            Ok(VariantsReply::Unencodable)
        );
    }

    /// A reply of the contract export is read only if each member keys every
    /// variable of the query exactly once and no image has a variable of the
    /// query, the members on which the export's literal reading and the
    /// prover's agree.
    #[test]
    fn a_member_is_read_only_where_both_readings_agree() {
        use crate::function_symbols::pair_sym;
        let sig = minimal_maude_sig(false).merge(pair_maude_sig()).refresh();
        let theory = Theory::new(&sig).unwrap();
        // The request: the observations x0 and x1.
        let mut rows = Rows::default();
        let x0 = rows.term(&theory, &var(0)).unwrap();
        let x1 = rows.term(&theory, &var(1)).unwrap();
        let scope = Scope {
            fresh: VARIANT_VARIABLES,
            ..Scope::of(&rows)
        };
        // The reply's rows: #1, #2, pair(#1, #2), pair(x0, #1).
        let fresh = |k: u64| var(VARIANT_VARIABLES + k);
        let f1 = rows.term(&theory, &fresh(0)).unwrap();
        let f2 = rows.term(&theory, &fresh(1)).unwrap();
        let pair = |a, b| app(FunSym::NoEq(pair_sym()), vec![a, b]);
        let closed = rows.term(&theory, &pair(fresh(0), fresh(1))).unwrap();
        let open = rows.term(&theory, &pair(var(0), fresh(0))).unwrap();
        let nodes: Vec<&[u64]> = rows.nodes.iter().map(Vec::as_slice).collect();
        let read = |family: &[Vec<u64>]| {
            read_family(
                &theory,
                &nodes,
                family.iter().map(|row| Some(row.as_slice())),
                &scope,
            )
        };
        let fresh_var = |k| Term::Lit(MaudeLit::FreshVar(k, LSort::Msg));
        let key = |id| (LSort::Msg, id);
        assert_eq!(
            read(&[vec![x0, f1, x1, f2], vec![x1, closed, x0, f1]]),
            Ok(vec![
                vec![(key(0), fresh_var(1)), (key(1), fresh_var(2))],
                vec![
                    (key(1), pair(fresh_var(1), fresh_var(2))),
                    (key(0), fresh_var(1))
                ],
            ])
        );
        let malformed = Err(Error::InvalidStatus(255));
        // A repeated key: the export reads the first binding, the prover
        // the last.
        assert_eq!(read(&[vec![x0, f1, x1, f2, x0, closed]]), malformed);
        // A query variable left out: the export reads it as kept, the
        // prover as fresh.
        assert_eq!(read(&[vec![x0, f1]]), malformed);
        // A query variable inside an image, at the top or below it.
        assert_eq!(read(&[vec![x0, f1, x1, x0]]), malformed);
        assert_eq!(read(&[vec![x0, f1, x1, open]]), malformed);
        // A key that is no variable of the query.
        assert_eq!(read(&[vec![x0, f1, x1, f2, f1, f2]]), malformed);
    }

    /// `f(x, ~'c') = x`: the name `~'c'` is the same constant in the table,
    /// the module's equations and the query, so the export narrows the query
    /// `LIST(y, z, f(y, z))` with the equation and lists the variant
    /// `z = ~'c'`, which reads back as that name, and another name of the
    /// query (`~'d'`) is an atom of its own, which no equation rewrites. A
    /// table that numbers its names otherwise is not asked.
    #[test]
    fn a_name_of_the_equations_is_one_constant_in_table_module_and_query() {
        use crate::builtin::msg_var;
        use crate::function_symbols::{Constructability, NoEqSym, Privacy};
        use crate::lterm::{fresh_term, LNTerm};
        use crate::maude_types::{equation_names, lterm_to_mterm_global, ConvCtx};
        use crate::rewriting::RRule;
        use crate::term::{f_app, f_app_no_eq};
        use crate::vterm::Lit;
        let f = NoEqSym::new(
            b"f".to_vec(),
            2,
            Privacy::Public,
            Constructability::Constructor,
        );
        let mut sig = minimal_maude_sig(false);
        sig.st_fun_syms.insert(f);
        let x = msg_var("x", 0);
        let c: LNTerm = fresh_term("c");
        let d: LNTerm = fresh_term("d");
        sig.st_rules.insert(
            crate::subterm_rule::rrule_to_ctxt_st_rule(&RRule::new(
                f_app_no_eq(f, vec![x.clone(), c.clone()]),
                x,
            ))
            .unwrap(),
        );
        let sig = sig.refresh();
        let (theory, ranks, equations) = module(&sig);
        let table = table(&sig, &theory);
        let names = equation_names(&sig);
        let Term::Lit(Lit::Con(name_c)) = c else {
            unreachable!()
        };
        assert_eq!(names, vec![name_c]);
        let constant_c = MaudeLit::MaudeConst(0, LSort::Fresh);
        let (y, z) = (msg_var("y", 0), msg_var("z", 0));
        let ask = |t: &LNTerm, names: &[crate::lterm::Name]| {
            let mut ctx = ConvCtx::with_names(&equation_names(&sig));
            let mt = lterm_to_mterm_global(t, &mut ctx);
            let reply = proved_maude_variants(&table, &ranks, &equations, names, &mt, 1 << 20, 0);
            (reply, ctx)
        };
        let open = f_app(
            FunSym::List,
            vec![y.clone(), z.clone(), f_app_no_eq(f, vec![y.clone(), z])],
        );
        let (reply, ctx) = ask(&open, &names);
        let Ok(VariantsReply::Variants(family)) = reply else {
            panic!("{reply:?}")
        };
        assert_eq!(family.len(), 2, "{family:?}");
        assert!(
            family.iter().any(|member| member
                .iter()
                .any(|(_, image)| *image == Term::Lit(constant_c.clone()))),
            "{family:?}"
        );
        assert_eq!(ctx.bindings().get(&constant_c), Some(&Lit::Con(name_c)));
        // `f(y, ~'d')` is its own only variant.
        let closed = f_app(
            FunSym::List,
            vec![y.clone(), f_app_no_eq(f, vec![y.clone(), d])],
        );
        let (reply, _) = ask(&closed, &names);
        let Ok(VariantsReply::Variants(family)) = reply else {
            panic!("{reply:?}")
        };
        assert_eq!(family.len(), 1, "{family:?}");
        // The guard: names the table does not number as the request does.
        assert_eq!(ask(&open, &[]).0, Ok(VariantsReply::Named));
    }

    /// `LIST(em(x, pmult(y, z)))` over bilinear pairing: the contract export
    /// narrows it for minutes. A cancelled request stops it at once, without
    /// a reply.
    #[test]
    fn the_contract_export_stops_when_its_request_is_cancelled() {
        use std::time::{Duration, Instant};
        use tamarin_utils::cancellation::{CancellationGuard, CancellationToken};
        let sig = crate::maude_sig::dh_maude_sig()
            .merge(crate::maude_sig::bp_maude_sig())
            .refresh();
        let (theory, ranks, equations) = module(&sig);
        let table = table(&sig, &theory);
        let query = app(
            FunSym::List,
            vec![crate::term::f_app(
                FunSym::C(crate::function_symbols::CSym::EMap),
                vec![var(0), app(FunSym::NoEq(pmult_sym()), vec![var(1), var(2)])],
            )],
        );
        let token = CancellationToken::default();
        let _guard = CancellationGuard::new(Some(token.clone()));
        let canceller = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(300));
            token.request_cancel();
            Instant::now()
        });
        let reply = proved_maude_variants(&table, &ranks, &equations, &[], &query, 1 << 20, 0);
        let returned = Instant::now();
        let latency = returned.saturating_duration_since(canceller.join().unwrap());
        assert_eq!(reply, Err(Error::Cancelled));
        assert!(
            latency < Duration::from_secs(2),
            "returned {latency:?} after the request"
        );
    }
}
