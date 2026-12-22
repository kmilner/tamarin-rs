//! The witnesses of contradictions and of derived formulas.

use super::*;

/// The fields with which a branch closed by a contradiction records it, as
/// a proof leaf does: `method` as Tamarin prints the method, `unsupported`
/// for a kind that the checker does not have, and `witness`.
pub(crate) fn contradiction_fields(
    ctx: &crate::constraint::solver::context::ProofContext,
    sys: &crate::constraint::system::System,
    kind: Option<&crate::constraint::solver::contradictions::Contradiction>,
) -> Result<Vec<(&'static str, Value)>, crate::prove::ProveError> {
    let (witness, unsupported) = contradiction_evidence(ctx, sys, kind)?;
    let mut out = contradiction_method_fields(kind, unsupported);
    out.push(("witness", witness));
    Ok(out)
}

/// The step of a relation `from < to` of `rawLessRel`, with what gives it:
/// `{"less": reason}`, `{"edge": [c, p]}`, `{"chain": [c, p]}`.
pub(crate) fn order_step(
    sys: &crate::constraint::system::System,
    (from, to): &(LVar, LVar),
) -> Value {
    let mut by = Vec::new();
    for l in sys.less_atoms.iter() {
        if l.smaller == *from && l.larger == *to {
            by.push(object([("less", reason(l.reason).into())]));
        }
    }
    for e in sys.edges.iter() {
        if e.src.0 == *from && e.tgt.0 == *to {
            let edge = Value::Array(vec![conc_pos(&e.src), prem_pos(&e.tgt)]);
            by.push(object([("edge", edge)]));
        }
    }
    for (c, p) in sys.unsolved_chains() {
        if c.0 == *from && p.0 == *to {
            let chain = Value::Array(vec![conc_pos(&c), prem_pos(&p)]);
            by.push(object([("chain", chain)]));
        }
    }
    object([
        ("from", var(from)),
        ("to", var(to)),
        ("by", Value::Array(by)),
    ])
}

/// Certificate export: a substitution `σ` of the local variables of
/// `unifier` (the variables of its range) with `unifier(x)σ = subst(x)` for
/// every `x` of its domain, modulo AC and C (`subst(x)` is `x` outside the
/// domain of `subst`); `None` if the search finds none within its budget.
/// The search is a plain matching modulo AC and C, and its answer is
/// checked by applying it.
pub(crate) fn instance_of(
    unifier: &crate::tools::equation_store::LNSubstVFresh,
    subst: &crate::tools::equation_store::LNSubst,
) -> Option<Vec<(LVar, LNTerm)>> {
    use std::cell::Cell;
    use tamarin_term::subst::apply_vterm;
    type Bind = BTreeMap<LVar, LNTerm>;
    type K<'k> = &'k mut dyn FnMut(Bind) -> Option<Bind>;

    fn sort_ok(w: &LVar, t: &LNTerm) -> bool {
        let st = tamarin_term::lterm::sort_of_lnterm(t);
        st == w.sort
            || tamarin_term::lterm::sort_compare(st, w.sort) == Some(std::cmp::Ordering::Less)
    }

    fn m(p: &LNTerm, t: &LNTerm, b: &Bind, budget: &Cell<usize>, k: K<'_>) -> Option<Bind> {
        if budget.get() == 0 {
            return None;
        }
        budget.set(budget.get() - 1);
        match p {
            Term::Lit(Lit::Var(w)) => match b.get(w) {
                Some(v) => (v == t).then(|| k(b.clone())).flatten(),
                None if sort_ok(w, t) => {
                    let mut b2 = b.clone();
                    b2.insert(*w, t.clone());
                    k(b2)
                }
                None => None,
            },
            Term::Lit(_) => (p == t).then(|| k(b.clone())).flatten(),
            Term::App(f, ps) => {
                let Term::App(g, ts) = t else {
                    return None;
                };
                if f != g {
                    return None;
                }
                match f {
                    FunSym::Ac(sym) => {
                        let ps: Vec<&LNTerm> = ps.iter().collect();
                        m_ac(*sym, &ps, ts.to_vec(), b, budget, k)
                    }
                    FunSym::C(_) if ps.len() == 2 && ts.len() == 2 => {
                        let ps: Vec<&LNTerm> = ps.iter().collect();
                        let straight: Vec<&LNTerm> = ts.iter().collect();
                        let swapped = vec![&ts[1], &ts[0]];
                        // `k` is tried with both orders
                        let mut first = m_list(&ps, &straight, b, budget, &mut *k);
                        if first.is_none() {
                            first = m_list(&ps, &swapped, b, budget, k);
                        }
                        first
                    }
                    _ if ps.len() == ts.len() => {
                        let ps: Vec<&LNTerm> = ps.iter().collect();
                        let ts: Vec<&LNTerm> = ts.iter().collect();
                        m_list(&ps, &ts, b, budget, k)
                    }
                    _ => None,
                }
            }
        }
    }

    fn m_list(
        ps: &[&LNTerm],
        ts: &[&LNTerm],
        b: &Bind,
        budget: &Cell<usize>,
        k: K<'_>,
    ) -> Option<Bind> {
        match (ps.split_first(), ts.split_first()) {
            (None, None) => k(b.clone()),
            (Some((p, prest)), Some((t, trest))) => m(p, t, b, budget, &mut |b2| {
                m_list(prest, trest, &b2, budget, &mut *k)
            }),
            _ => None,
        }
    }

    /// Remove one occurrence of each of `items` from `from`.
    fn remove_all(from: &[LNTerm], items: &[LNTerm]) -> Option<Vec<LNTerm>> {
        let mut rest = from.to_vec();
        for it in items {
            let at = rest.iter().position(|x| x == it)?;
            rest.remove(at);
        }
        Some(rest)
    }

    fn m_ac(
        sym: AcSym,
        ps: &[&LNTerm],
        ts: Vec<LNTerm>,
        b: &Bind,
        budget: &Cell<usize>,
        k: K<'_>,
    ) -> Option<Bind> {
        if budget.get() == 0 {
            return None;
        }
        budget.set(budget.get() - 1);
        if ps.is_empty() {
            return ts.is_empty().then(|| k(b.clone())).flatten();
        }
        let f = FunSym::Ac(sym);
        let unbound = |p: &LNTerm| matches!(p, Term::Lit(Lit::Var(w)) if !b.contains_key(w));
        // a pattern that is not an unbound variable takes one argument (or,
        // a bound variable whose value is an application of the symbol, its
        // arguments)
        if let Some(at) = ps.iter().position(|p| !unbound(p)) {
            let p0 = ps[at];
            let mut prest = ps.to_vec();
            prest.remove(at);
            if let Term::Lit(Lit::Var(w)) = p0 {
                let v = &b[w];
                let items: Vec<LNTerm> = match v {
                    Term::App(g, vs) if *g == f => vs.to_vec(),
                    _ => vec![v.clone()],
                };
                let rest = remove_all(&ts, &items)?;
                return m_ac(sym, &prest, rest, b, budget, k);
            }
            let mut tried: Vec<&LNTerm> = Vec::new();
            for (i, t) in ts.iter().enumerate() {
                if tried.contains(&t) {
                    continue;
                }
                tried.push(t);
                let mut rest = ts.clone();
                rest.remove(i);
                let found = m(p0, t, b, budget, &mut |b2| {
                    m_ac(sym, &prest, rest.clone(), &b2, budget, &mut *k)
                });
                if found.is_some() {
                    return found;
                }
            }
            return None;
        }
        // only unbound variables: the first takes a nonempty part of the
        // arguments (as often as it occurs), the others the rest
        let Term::Lit(Lit::Var(w)) = ps[0] else {
            return None;
        };
        let times = ps.iter().filter(|p| **p == ps[0]).count();
        let prest: Vec<&LNTerm> = ps.iter().copied().filter(|p| *p != ps[0]).collect();
        let distinct_rest = {
            let mut d: Vec<&&LNTerm> = prest.iter().collect();
            d.dedup();
            d.len()
        };
        if ts.len() > 16 {
            return None;
        }
        let n = ts.len();
        let mut seen: std::collections::BTreeSet<Vec<LNTerm>> = std::collections::BTreeSet::new();
        for mask in 1u32..(1u32 << n) {
            let mut part: Vec<LNTerm> = (0..n)
                .filter(|i| mask & (1 << i) != 0)
                .map(|i| ts[i].clone())
                .collect();
            part.sort();
            if seen.contains(&part) {
                continue;
            }
            seen.insert(part.clone());
            let mut rest = Some(ts.clone());
            for _ in 0..times {
                rest = rest.and_then(|r| remove_all(&r, &part));
            }
            let Some(rest) = rest else { continue };
            if rest.len() < distinct_rest || (prest.is_empty() && !rest.is_empty()) {
                continue;
            }
            let value = match part.len() {
                1 => part[0].clone(),
                _ => tamarin_term::term::f_app_ac(sym, part.clone()),
            };
            if !sort_ok(w, &value) {
                continue;
            }
            let mut b2 = b.clone();
            b2.insert(*w, value);
            let found = m_ac(sym, &prest, rest, &b2, budget, &mut *k);
            if found.is_some() {
                return found;
            }
            if budget.get() == 0 {
                return None;
            }
        }
        None
    }

    let pairs: Vec<(LNTerm, LNTerm)> = unifier
        .iter()
        .map(|(x, p)| (p.clone(), apply_vterm(subst, Term::Lit(Lit::Var(*x)))))
        .collect();
    let budget = Cell::new(200_000usize);
    fn all(pairs: &[(LNTerm, LNTerm)], b: &Bind, budget: &Cell<usize>) -> Option<Bind> {
        match pairs.split_first() {
            None => Some(b.clone()),
            Some(((p, t), rest)) => m(p, t, b, budget, &mut |b2| all(rest, &b2, budget)),
        }
    }
    let found = all(&pairs, &Bind::new(), &budget)?;
    // checked by applying it
    let sigma =
        tamarin_term::subst::Subst::from_list(found.clone().into_iter().collect::<Vec<_>>());
    pairs
        .iter()
        .all(|(p, t)| apply_vterm(&sigma, p.clone()) == *t)
        .then(|| found.into_iter().collect())
}

/// A path of order steps (see [`order_step`]) from `from` to `to` in the
/// relation `adj` of `sys` (`build_always_before_adj`); `null` if none.
pub(crate) fn order_path(
    sys: &crate::constraint::system::System,
    adj: &crate::constraint::system::PrebuiltAdj,
    from: &LVar,
    to: &LVar,
) -> Value {
    match crate::constraint::solver::contradictions::find_path(adj.map(), from, to) {
        Some(path) => Value::Array(path.iter().map(|s| order_step(sys, s)).collect()),
        None => Value::Null,
    }
}

/// The witness of `ForbiddenExp` at the `d_exp` node `i`, and the reason
/// unless the checker has the contradiction: a node concluding a power
/// `KD(g^c)` whose base `g` has no message variable (Tamarin's test then
/// needs no earlier `KU` of one). The witness and the decision read the
/// same conclusion.
fn forbidden_exp_evidence(
    sys: &crate::constraint::system::System,
    i: &NodeId,
) -> (Value, Option<String>) {
    use crate::constraint::solver::contradictions::Contradiction;
    let witness = json!({"node": var(i)});
    let unsupported = unsupported_contradiction(Some(&Contradiction::ForbiddenExp));
    let Some(conc) = sys
        .node_rule_safe(i)
        .and_then(|r| r.conclusions.first())
        .and_then(|f| f.terms().first())
    else {
        return (witness, unsupported);
    };
    let base = match conc {
        Term::App(FunSym::NoEq(s), args) if s.is_exp_sym() && args.len() == 2 => &args[0],
        _ => return (witness, unsupported),
    };
    let msg_var = tamarin_term::lterm::frees(base)
        .into_iter()
        .any(|v| tamarin_term::lterm::is_msg_var(&Term::Lit(Lit::Var(v))));
    (witness, if msg_var { unsupported } else { None })
}

/// The edge and the place of `j`'s fact of an injective-fact triple
/// `(i, j, k)`, as Tamarin's `nonInjectiveFactInstances` finds them: the
/// first edge `i -> k` (in the edge order) out of a conclusion with an
/// injective tag that a premise or conclusion of `j` shares, with its first
/// term (`[[i, c], [k, p]]`), and the first such premise of `j`, else
/// conclusion (`{"prem": idx}` or `{"conc": idx}`); both `null` if none.
pub(crate) fn injective_edge_at(
    ctx: &crate::constraint::solver::context::ProofContext,
    sys: &crate::constraint::system::System,
    rules: &crate::constraint::system::NodeRuleMap<'_>,
    i: &NodeId,
    j: &NodeId,
    k: &NodeId,
) -> (Value, Value) {
    let mut edges: Vec<_> = sys
        .edges
        .iter()
        .filter(|e| e.src.0 == *i && e.tgt.0 == *k)
        .collect();
    edges.sort();
    let found = edges.into_iter().find_map(|e| {
        let fa = rules.get(i)?.conclusions.get(e.src.1 .0)?;
        if !ctx.is_injective_tag(&fa.tag) {
            return None;
        }
        let same =
            |g: &crate::fact::LNFact| g.tag == fa.tag && g.terms().first() == fa.terms().first();
        let jr = rules.get(j)?;
        let at = match jr.premises.iter().position(same) {
            Some(p) => json!({"prem": p}),
            None => json!({"conc": jr.conclusions.iter().position(same)?}),
        };
        Some((json!([conc_pos(&e.src), prem_pos(&e.tgt)]), at))
    });
    found.unwrap_or((Value::Null, Value::Null))
}

/// The place of a fact argument (`term_place` shape) in which `pred` holds,
/// searched in the premises, then the conclusions, then the actions of `r`.
pub(crate) fn find_place(r: &RuleACInst, pred: impl Fn(&LNTerm) -> bool) -> Value {
    for (key, list) in [
        ("prem", &r.premises),
        ("conc", &r.conclusions),
        ("act", &r.actions),
    ] {
        for (fact, f) in list.iter().enumerate() {
            for (arg, t) in f.terms().iter().enumerate() {
                if pred(t) {
                    return json!({key: fact, "arg": arg});
                }
            }
        }
    }
    Value::Null
}

/// The place of a term in a rule instance: `{"prem"|"conc"|"act": fact,
/// "arg": arg}` or `{"newVar": idx}`.
pub(crate) fn term_place(place: &crate::constraint::solver::contradictions::TermPlace) -> Value {
    use crate::constraint::solver::contradictions::TermPlace;
    match *place {
        TermPlace::Prem { fact, arg } => json!({"prem": fact, "arg": arg}),
        TermPlace::Conc { fact, arg } => json!({"conc": fact, "arg": arg}),
        TermPlace::Act { fact, arg } => json!({"act": fact, "arg": arg}),
        TermPlace::NewVar(idx) => json!({"newVar": idx}),
    }
}

/// The witness and, for an unsupported contradiction, the certificate reason.
fn contradiction_evidence(
    ctx: &crate::constraint::solver::context::ProofContext,
    sys: &crate::constraint::system::System,
    kind: Option<&crate::constraint::solver::contradictions::Contradiction>,
) -> Result<(Value, Option<String>), crate::prove::ProveError> {
    use crate::constraint::solver::contradictions::{Contradiction, Witness};
    let Some(kind) = kind else {
        return Ok((Value::Null, None));
    };
    let evidence = |witness| Ok((witness, unsupported_contradiction(Some(kind))));
    match kind {
        // (the checker finds the formula `false` itself)
        Contradiction::FormulasFalse => return evidence(Value::Null),
        Contradiction::NonInjectiveFactInstance(i, j, k) => {
            // whether the detector's other test (`k` the last node, the
            // rules of `j` and `k` not unifiable) is the one that holds
            let last_incompatible =
                crate::constraint::solver::contradictions::non_injective_by_last(ctx, sys, j, k)?;
            let (edge, at) = injective_edge_at(ctx, sys, &sys.node_rule_map(), i, j, k);
            return evidence(json!({
                "i": var(i), "j": var(j), "k": var(k), "lastIncompatible": last_incompatible,
                "edge": edge, "at": at,
            }));
        }
        Contradiction::SuperfluousLearn(t, i) => {
            return evidence(json!({"term": term(t), "node": var(i)}));
        }
        _ => {}
    }
    let found = crate::constraint::solver::contradictions::witness(ctx, sys, kind)?;
    let witness = match found {
        None => Value::Null,
        Some(Witness::Cycle(steps)) => {
            json!({"cycle": steps.iter().map(|s| order_step(sys, s)).collect::<Vec<_>>()})
        }
        Some(Witness::NonNormal {
            node,
            place,
            subterm,
        }) => {
            let redex = crate::constraint::solver::contradictions::non_normal_redex(ctx, &subterm)?;
            json!({"node": var(&node), "place": term_place(&place), "subterm": term(&redex)})
        }
        Some(Witness::ForbiddenKd {
            node,
            conc,
            term: t,
        }) => {
            json!({"node": var(&node), "conc": conc, "term": term(&t)})
        }
        Some(Witness::ImpossibleChain { c, p }) => json!({
            "c": conc_pos(&c), "p": prem_pos(&p),
        }),
        Some(Witness::ForbiddenChain { c, p, start, ku }) => json!({
            "c": conc_pos(&c), "p": prem_pos(&p), "start": term(&start), "ku": var(&ku),
        }),
        Some(Witness::Node(n)) if matches!(kind, Contradiction::ForbiddenExp) => {
            return Ok(forbidden_exp_evidence(sys, &n));
        }
        Some(Witness::Node(n)) => json!({"node": var(&n)}),
        Some(Witness::Nodes(ns)) => json!({"nodes": ns.iter().map(var).collect::<Vec<_>>()}),
        Some(Witness::EmptyDisj(id)) => json!({"disj": id}),
        Some(Witness::AfterLast { last, after, path }) => json!({
            "last": var(&last),
            "after": var(&after),
            "path": path.iter().map(|s| order_step(sys, s)).collect::<Vec<_>>(),
            "inTrace": in_trace(sys, &after),
        }),
    };
    evidence(witness)
}

/// `method` and `unsupported` of a contradiction.
fn contradiction_method_fields(
    kind: Option<&crate::constraint::solver::contradictions::Contradiction>,
    unsupported: Option<String>,
) -> Vec<(&'static str, Value)> {
    use crate::constraint::solver::proof_method::{ProofMethod, Result as MethodResult};
    let method = ProofMethod::Finished(MethodResult::Contradictory(kind.cloned()));
    let mut out = vec![(
        "method",
        json!(crate::pretty_theory::pretty_proof_method_doc(&method).render()),
    )];
    if let Some(unsupported) = unsupported {
        out.push(("unsupported", json!(unsupported)));
    }
    out
}
