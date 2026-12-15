//! Typed constructors of the graph, chain and exploit events that the
//! solver records (other events are still built at their hook); the format
//! of each is in `docs/certificate-format.md` §6.

use super::*;

// ---------------------------------------------------------------------------
// The graph (§6.2)
// ---------------------------------------------------------------------------

/// `edges`: the edge from `c` to `p` (its facts are equated by the `eqs`
/// that follow).
pub(crate) fn edge(c: &NodeConc, p: &NodePrem) -> Value {
    object([
        ("ev", "edges".into()),
        ("edges", json!([[conc_pos(c), prem_pos(p)]])),
    ])
}

/// `last`: the atom `last(node)`, where `was` is the last node before it.
pub(crate) fn last(node: &NodeId, was: Option<&NodeId>) -> Value {
    object([
        ("ev", "last".into()),
        ("node", var(node)),
        ("was", was.map_or(Value::Null, var)),
    ])
}

/// `nodeMerge`: the nodes `ids` became one by the substitution.
pub(crate) fn node_merge(ids: &[NodeId]) -> Value {
    object([
        ("ev", "nodeMerge".into()),
        ("ids", ids.iter().map(var).collect()),
    ])
}

// ---------------------------------------------------------------------------
// Chains (§6.2)
// ---------------------------------------------------------------------------

/// `chainDirect`: the chain from `c` ends at `p` by an edge.
pub(crate) fn chain_direct(c: &NodeConc, p: &NodePrem) -> Value {
    object([
        ("ev", "chainDirect".into()),
        ("c", conc_pos(c)),
        ("p", prem_pos(p)),
    ])
}

/// `chainExt`: the chain from `c` to `p` is extended by the destructor
/// node `j`.
pub(crate) fn chain_ext(c: &NodeConc, p: &NodePrem, j: &LVar) -> Value {
    object([
        ("ev", "chainExt".into()),
        ("c", conc_pos(c)),
        ("p", prem_pos(p)),
        ("j", var(j)),
    ])
}

/// `chainUnion`: the chain from `c` to `p`, which starts at a multiset
/// union of `args`, continues at the node `j` of `rule`, which takes out
/// component `k`.
pub(crate) fn chain_union(
    c: &NodeConc,
    p: &NodePrem,
    j: &LVar,
    k: usize,
    args: &[LNTerm],
    rule: &RuleACInst,
) -> Value {
    object([
        ("ev", "chainUnion".into()),
        ("c", conc_pos(c)),
        ("p", prem_pos(p)),
        ("j", var(j)),
        ("new", Value::Array(vec![var(j)])),
        ("k", k.into()),
        ("args", args.iter().map(term).collect()),
        ("prems", rule.premises.iter().map(fact).collect()),
        ("concs", rule.conclusions.iter().map(fact).collect()),
    ])
}

// ---------------------------------------------------------------------------
// Exploited premises (§6.2)
// ---------------------------------------------------------------------------

/// `exploitFr`: the `Fr` premise `prem` of `id` gets the fresh-rule node
/// `j`; `n` is the fresh variable that its message is narrowed to, if it
/// is not one already.
pub(crate) fn exploit_fr(id: &NodeId, prem: usize, j: &LVar, n: Option<&LVar>) -> Value {
    object([
        ("ev", "exploitFr".into()),
        ("id", var(id)),
        ("j", var(j)),
        ("prem", prem.into()),
        ("new", std::iter::once(j).chain(n).map(var).collect()),
    ])
}

/// `exploitIn`: the `In` premise `prem` of `id` gets the `ISend` node `j`.
pub(crate) fn exploit_in(id: &NodeId, prem: usize, j: &LVar) -> Value {
    object([
        ("ev", "exploitIn".into()),
        ("id", var(id)),
        ("j", var(j)),
        ("prem", prem.into()),
        ("new", Value::Array(vec![var(j)])),
    ])
}

/// `exploitKU`: the `KU` premise `prem` of `id` becomes an action goal at
/// the new node `vk`, before `id`.
pub(crate) fn exploit_ku(id: &NodeId, prem: usize, vk: &LVar) -> Value {
    object([
        ("ev", "exploitKU".into()),
        ("id", var(id)),
        ("prem", prem.into()),
        ("vk", var(vk)),
        ("new", Value::Array(vec![var(vk)])),
    ])
}
