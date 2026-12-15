// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of `Theory.Constraint.System.JSON` — serialise the graph part of a
//! constraint [`System`] to the JSON graph format the interactive frontend
//! consumes (`<dot-graph-viz dotsrc=".../json/...">`).
//!
//! See `lib/theory/src/Theory/Constraint/System/JSON.hs`.
//!
//! Only the `sequentsToJSONPretty` variant (JSON.hs) is ported: it is
//! the one both the web handler (`src/Web/Handler.hs`) and the batch
//! trace export (`src/Main/Mode/Batch.hs`) call, so the HS `pretty` flag is
//! always `True` here — every fact carries its `prettyLNFact` rendering and
//! every outermost term its `show`n form.
//!
//! The bytes come out of `to_pretty_string`, a port of aeson-pretty's
//! `encodePretty` at `defConfig` (4-space indent, `": "` between key and
//! value, empty containers inline, no trailing newline) over
//! `Data.Aeson.Text`'s string escaper — aeson-pretty's `fromValue` hands
//! every scalar to `Aeson.encodeToTextBuilder` — followed by
//! `removePseudoUnicode` (JSON.hs).  That escaper differs from
//! `serde_json`'s: 0x08 and 0x0c take the generic `\u00xx` form where
//! `serde_json` emits `\b` / `\f`, so the encoder cannot be delegated to
//! `serde_json`.  `<`, `>` and `&` all reach the wire literally
//! (oracle-verified: a pub name `'a&b'` arrives as a literal `&`), so
//! `removePseudoUnicode` can only bite payload text that itself spells out
//! the six characters of a `\u003c` / `\u003e` escape.  Object keys are
//! emitted in the ascending order `Data.Aeson.Object` serialises them in,
//! which is what `serde_json::Map`'s `BTreeMap` iteration yields.

use serde_json::{Map, Value};

use tamarin_term::function_symbols::{plain_show_bytes, show_acfct_sym, AcSym, FunSym};
use tamarin_term::lterm::{LNTerm, LVar, Name};
use tamarin_term::term::{show_term, Term};
use tamarin_term::vterm::Lit;

use crate::constraint::constraints::{Goal, NodeConc, NodeId, NodePrem, Reason};
use crate::fact::{
    fact_tag_multiplicity, is_proto_fact, show_fact_tag, show_fact_tag_derived, LNFact,
    Multiplicity,
};
use crate::pretty_hpj::{fsep, punctuate, Doc, DEFAULT_LINE_LENGTH, DEFAULT_RIBBON};
use crate::rule::{
    is_constr_rule, is_destr_rule, is_irecv_rule_info, is_isend_rule_info, rule_name_string,
    ConcIdx, PremIdx, ProtoRuleName, RuleACInst, RuleInfo,
};

use crate::constraint::system::graph::abbreviation::order_abbreviations_for_json;
use crate::constraint::system::graph::color::{
    build_node_color_map, fact_doc_of, reason_color, NodeColorMap,
};
use crate::constraint::system::graph::options::GraphOptions;
use crate::constraint::system::graph::repr::{Cluster, GEdge, GNode, MissingHint, NodeType};
use crate::constraint::system::graph::{
    edge_fact_check, resolve_node_conc_fact, resolve_node_prem_fact, system_to_graph, Graph,
};
use crate::constraint::system::{NodeRuleMap, System};

// ---------------------------------------------------------------------
// String helpers
// ---------------------------------------------------------------------

/// Port of `cleanString` (JSON.hs) — flatten a rendered pretty-printer
/// document onto one line.
///
/// The HS equations rewrite and then RE-EXAMINE the rewritten prefix:
///
/// ```text
/// cleanString (' ':'\n':' ':xs) = cleanString (' ':xs)
/// cleanString ('\n':xs)         = cleanString xs
/// cleanString (' ':' ':xs)      = cleanString (' ':xs)
/// cleanString (c:xs)            = c : cleanString xs
/// ```
///
/// so a space is consed back onto the remaining input and matched again.  The
/// only equations a re-consed space can match are the first and the third, so
/// a space keeps absorbing `"\n "` and `" "` and is then emitted by the last
/// equation — which is what the inner loop does.
fn clean_string(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::with_capacity(chars.len());
    let mut i = 0usize;
    while let Some(&c) = chars.get(i) {
        i += 1;
        match c {
            '\n' => {}
            ' ' => {
                loop {
                    match (chars.get(i), chars.get(i + 1)) {
                        (Some('\n'), Some(' ')) => i += 2,
                        (Some(' '), _) => i += 1,
                        _ => break,
                    }
                }
                out.push(' ');
            }
            _ => out.push(c),
        }
    }
    out
}

/// Port of `pps` (JSON.hs) — `cleanString . render`.
///
/// HS `render` is HughesPJ's default `style` (PageMode, `lineLength = 100`,
/// `ribbonsPerLine = 1.5` ⇒ ribbon `round (100/1.5) = 67`), so a wide fact
/// wraps before `cleanString` flattens it back onto one line.
fn pps(d: Doc) -> String {
    clean_string(&d.render_with(DEFAULT_LINE_LENGTH, DEFAULT_RIBBON))
}

/// Derived `Show` of `ACSym` (FunctionSymbols.hs).  The `ACfct`
/// constructor's argument is a tuple, whose `showsPrec` ignores the operator
/// precedence, so no extra parentheses are added around it.
fn show_ac_sym(o: &AcSym) -> String {
    match o {
        AcSym::Union => "Union".to_string(),
        AcSym::Mult => "Mult".to_string(),
        AcSym::Xor => "Xor".to_string(),
        AcSym::NatPlus => "NatPlus".to_string(),
        AcSym::AcFct(sym) => format!("ACfct {}", show_acfct_sym(sym)),
    }
}

/// `show` of an `LNTerm` literal: `instance Show (Lit c v)` (VTerm.hs)
/// delegating to `instance Show LVar` (LTerm.hs) and `instance Show
/// Name` (LTerm.hs), both of which are the `Display` impls in
/// `tamarin_term::pretty`.
///
/// `Show Name` covers `FreshName` (`~'x'`), `PubName` (`'x'`), `NodeName`
/// (`#'x'`), `NatName` (`%'x'`) and `AbbrevName` (`x` — the bare id, see
/// tamarin-server's `web_utils_abbrev`).
fn show_lit(l: &Lit<Name, LVar>) -> String {
    l.to_string()
}

// ---------------------------------------------------------------------
// Rule / edge classification
// ---------------------------------------------------------------------

/// Port of `getRuleType` (JSON.hs).  Guard ORDER is significant: the
/// generic `isIntruderRule` / `isProtocolRule` tests come last.
fn get_rule_type(ru: &RuleACInst) -> &'static str {
    match &ru.info {
        RuleInfo::Intr(i) => {
            if is_destr_rule(i) {
                "isDestrRule"
            } else if is_constr_rule(i) {
                "isConstrRule"
            } else if is_irecv_rule_info(i) {
                "isIRecvRule"
            } else if is_isend_rule_info(i) {
                "isISendRule"
            } else {
                "isIntruderRule"
            }
        }
        RuleInfo::Proto(p) => {
            if p.name == ProtoRuleName::Fresh {
                "isFreshRule"
            } else {
                "isProtocolRule"
            }
        }
    }
}

/// The single classification `graphEdgeToJSONGraphEdge` (JSON.hs) needs
/// per edge.
///
/// `getRelationType` (JSON.hs) and `colorEdge` (JSON.hs) walk
/// the IDENTICAL `check` cascade over a `SystemEdge`'s endpoint facts and
/// differ only in the string each arm yields, so an edge is classified once
/// and both strings are read off the result.
enum EdgeClass {
    SystemK,
    SystemPersistent,
    SystemProto,
    SystemDefault,
    UnsolvedChain,
    Less(Reason),
}

impl EdgeClass {
    /// `colorEdge` (JSON.hs).
    fn color(&self) -> &'static str {
        match self {
            EdgeClass::SystemK => "orangered2",
            EdgeClass::SystemPersistent => "gray50",
            EdgeClass::SystemProto => "black",
            EdgeClass::SystemDefault => "gray30",
            EdgeClass::UnsolvedChain => "green",
            EdgeClass::Less(r) => reason_color(*r),
        }
    }

    /// `jgeRelation` (JSON.hs): `getRelationType` for a `SystemEdge`,
    /// a literal for the other two edge kinds.
    fn relation(&self) -> &'static str {
        match self {
            EdgeClass::SystemK => "KFact",
            EdgeClass::SystemPersistent => "PersistentFact",
            EdgeClass::SystemProto => "ProtoFact",
            EdgeClass::SystemDefault => "default",
            EdgeClass::UnsolvedChain => "unsolvedChain",
            EdgeClass::Less(_) => "LessAtoms",
        }
    }
}

fn classify_edge(edge: &GEdge, rules: &NodeRuleMap<'_>) -> EdgeClass {
    match edge {
        GEdge::System(src, tgt) => {
            let prem = resolve_node_prem_fact(tgt, rules);
            let conc = resolve_node_conc_fact(src, rules);
            if edge_fact_check(prem, conc, LNFact::is_k_fact) {
                EdgeClass::SystemK
            } else if edge_fact_check(prem, conc, LNFact::is_persistent) {
                EdgeClass::SystemPersistent
            } else if edge_fact_check(prem, conc, is_proto_fact) {
                EdgeClass::SystemProto
            } else {
                EdgeClass::SystemDefault
            }
        }
        GEdge::UnsolvedChain(_, _) => EdgeClass::UnsolvedChain,
        GEdge::Less(la) => EdgeClass::Less(la.reason),
    }
}

// ---------------------------------------------------------------------
// JSON construction
// ---------------------------------------------------------------------

/// Build a JSON object from `(key, value)` pairs inserted in the alphabetical
/// order `Data.Aeson` emits.
fn object<'a>(fields: impl IntoIterator<Item = (&'a str, Value)>) -> Value {
    let mut m = Map::new();
    for (k, v) in fields {
        m.insert(k.to_string(), v);
    }
    Value::Object(m)
}

/// Port of `lntermToJSONGraphNodeTerm` (JSON.hs) at `pretty = True`.
///
/// `jgnShow` is populated for the OUTERMOST term only and omitted entirely
/// when empty (JSON.hs), so nested subterms carry just `jgnFunct` /
/// `jgnParams`.  Terms that are neither a literal nor a `NoEq`/`AC`
/// application fall into HS's catch-all `Const ("unknown term type: " ++ show
/// t)`.
fn json_term(t: &LNTerm, outermost: bool) -> Value {
    let params =
        |ts: &[LNTerm]| -> Value { Value::Array(ts.iter().map(|a| json_term(a, false)).collect()) };
    let funct = |name: String, ts: &[LNTerm]| -> Value {
        let mut fields = vec![("jgnFunct", Value::String(name)), ("jgnParams", params(ts))];
        if outermost {
            fields.push(("jgnShow", Value::String(show_term(t))));
        }
        object(fields)
    };
    match t {
        Term::Lit(l) => object([("jgnConst", Value::String(show_lit(l)))]),
        Term::App(FunSym::NoEq(s), ts) => funct(plain_show_bytes(s.name), ts),
        Term::App(FunSym::Ac(o), ts) => funct(show_ac_sym(o), ts),
        _ => object([(
            "jgnConst",
            Value::String(format!("unknown term type: {}", show_term(t))),
        )]),
    }
}

/// Port of `itemToJSONGraphNodeFact` (JSON.hs) at `pretty = True`.
fn json_fact(id: String, f: &LNFact) -> Value {
    // `jgnFactTag = if isProtoFact f then "ProtoFact" else show (factTag f)`,
    // the derived `Show FactTag` (Theory/Model/Fact.hs).
    let tag = if is_proto_fact(f) {
        "ProtoFact".to_string()
    } else {
        show_fact_tag_derived(&f.tag)
    };
    let mult = match fact_tag_multiplicity(&f.tag) {
        Multiplicity::Linear => "",
        Multiplicity::Persistent => "!",
    };
    object([
        ("jgnFactId", Value::String(id)),
        ("jgnFactMult", Value::String(mult.to_string())),
        ("jgnFactName", Value::String(show_fact_tag(&f.tag))),
        ("jgnFactShow", Value::String(pps(fact_doc_of(f)))),
        ("jgnFactTag", Value::String(tag)),
        (
            "jgnFactTerms",
            Value::Array(f.terms().iter().map(|t| json_term(t, true)).collect()),
        ),
    ])
}

/// Port of `premFactId` (JSON.hs): the JSON id of a premise,
/// `<node id>:p<premise index>`.
fn prem_fact_id((n, PremIdx(idx)): &NodePrem) -> String {
    format!("{n}:p{idx}")
}

/// Port of `concFactId` (JSON.hs): the JSON id of a conclusion,
/// `<node id>:c<conclusion index>`.
fn conc_fact_id((n, ConcIdx(idx)): &NodeConc) -> String {
    format!("{n}:c{idx}")
}

/// Port of `actionFactId` (JSON.hs): each unsolved action has its own goal
/// number, even at a shared timepoint, so its id is `<node id>:a<gsNr>`.
///
/// HS looks the goal up with `M.!`, which cannot miss here: the graph's
/// unsolved actions come from the compressed copy of `sys`, and compression
/// only removes goals (`compress_system`).
fn action_fact_id(sys: &System, i: &NodeId, fa: &LNFact) -> String {
    let status = sys
        .goals
        .iter()
        .find_map(|(goal, status)| {
            matches!(goal, Goal::Action(j, f) if j == i && f == fa).then_some(status)
        })
        .expect("HS `sGoals M.! ActionG i fa`: an unsolved action of the graph is a goal");
    format!("{i}:a{}", status.nr)
}

/// Port of `goalGraphTarget` (JSON.hs): the JSON id of the premise or
/// unsolved action that a goal solves, which the web UI puts on the goal's
/// proof-method link (`data-goal`) for the interactive graph.
pub fn goal_graph_target(sys: &System, goal: &Goal) -> Option<String> {
    match goal {
        Goal::Premise(prem, _) | Goal::Chain(_, prem) => Some(prem_fact_id(prem)),
        Goal::Action(i, fa) => Some(action_fact_id(sys, i, fa)),
        Goal::Split(_) | Goal::Disj(_) | Goal::Subterm(_) => None,
    }
}

/// `jgnActs` of a rule instance (JSON.hs): every rule action carries the
/// constant id "action"; only premises, conclusions and unsolved actions get
/// an id of their own.
fn json_action_facts(facts: &[LNFact]) -> Value {
    Value::Array(
        facts
            .iter()
            .map(|f| json_fact("action".to_string(), f))
            .collect(),
    )
}

/// Port of `nodeToJSONGraphNodeMetadata` (JSON.hs).
fn json_metadata(n: &NodeId, ru: &RuleACInst) -> Value {
    // HS `indexedFacts factId facts`: each fact under its 0-based port id.
    fn indexed_facts(facts: &[LNFact], fact_id: impl Fn(usize) -> String) -> Value {
        Value::Array(
            facts
                .iter()
                .enumerate()
                .map(|(i, f)| json_fact(fact_id(i), f))
                .collect(),
        )
    }
    object([
        ("jgnActs", json_action_facts(&ru.actions)),
        (
            "jgnConcs",
            indexed_facts(&ru.conclusions, |i| conc_fact_id(&(*n, ConcIdx(i)))),
        ),
        (
            "jgnPrems",
            indexed_facts(&ru.premises, |i| prem_fact_id(&(*n, PremIdx(i)))),
        ),
    ])
}

/// A `JSONGraphNodeFact` with only its id set — the stub HS emits for a node
/// referenced by an edge but absent from `sNodes` (JSON.hs).
fn json_stub_fact(id: String) -> Value {
    object([
        ("jgnFactId", Value::String(id)),
        ("jgnFactMult", Value::String(String::new())),
        ("jgnFactName", Value::String(String::new())),
        ("jgnFactShow", Value::String(String::new())),
        ("jgnFactTag", Value::String(String::new())),
        ("jgnFactTerms", Value::Array(Vec::new())),
    ])
}

/// Port of `graphNodeToJSONGraphNode` (JSON.hs).  `jgnMetadata` and
/// `jgnColor` are omitted when absent (JSON.hs).  `sys` is the graph's
/// backing system (HS `get gSystem graph`), the uncompressed one.
fn json_node(node: &GNode, sys: &System, color_map: &NodeColorMap) -> Value {
    let nid = node.id.to_string();
    match &node.ty {
        NodeType::System(ru) => {
            let mut fields: Vec<(&str, Value)> = Vec::with_capacity(5);
            if let Some(rgb) = color_map.lookup_node(&node.id) {
                fields.push((
                    "jgnColor",
                    Value::String(tamarin_utils::color::rgb_to_hex(rgb)),
                ));
            }
            fields.push(("jgnId", Value::String(nid)));
            fields.push(("jgnLabel", Value::String(rule_name_string(ru))));
            fields.push(("jgnMetadata", json_metadata(&node.id, ru)));
            fields.push(("jgnType", Value::String(get_rule_type(ru).to_string())));
            object(fields)
        }
        NodeType::UnsolvedAction(facts) => {
            // `pps $ fsep $ punctuate comma $ map prettyLNFact facts`.
            let label = pps(fsep(punctuate(
                Doc::char(','),
                facts.iter().map(fact_doc_of).collect(),
            )));
            object([
                ("jgnId", Value::String(nid)),
                ("jgnLabel", Value::String(label)),
                (
                    "jgnMetadata",
                    object([
                        (
                            "jgnActs",
                            Value::Array(
                                facts
                                    .iter()
                                    .map(|fa| json_fact(action_fact_id(sys, &node.id, fa), fa))
                                    .collect(),
                            ),
                        ),
                        ("jgnConcs", Value::Array(Vec::new())),
                        ("jgnPrems", Value::Array(Vec::new())),
                    ]),
                ),
                ("jgnType", Value::String("unsolvedActionAtom".to_string())),
            ])
        }
        NodeType::LastAction => object([
            ("jgnId", Value::String(nid.clone())),
            ("jgnLabel", Value::String(nid)),
            ("jgnType", Value::String("lastAtom".to_string())),
        ]),
        NodeType::Missing(hint) => {
            // HS ignores the recorded conclusion/premise index and always
            // emits `c0` / `p0` here (the two `MissingNode` branches,
            // JSON.hs, and the `a.d. TODO` comment that says so).
            let stub = |id: String| Value::Array(vec![json_stub_fact(id)]);
            let (ty, concs, prems) = match hint {
                MissingHint::Conc(_) => (
                    "missingNodeConc",
                    stub(conc_fact_id(&(node.id, ConcIdx(0)))),
                    Value::Array(Vec::new()),
                ),
                MissingHint::Prem(_) => (
                    "missingNodePrem",
                    Value::Array(Vec::new()),
                    stub(prem_fact_id(&(node.id, PremIdx(0)))),
                ),
            };
            object([
                ("jgnId", Value::String(nid)),
                ("jgnLabel", Value::String(String::new())),
                (
                    "jgnMetadata",
                    object([
                        ("jgnActs", Value::Array(Vec::new())),
                        ("jgnConcs", concs),
                        ("jgnPrems", prems),
                    ]),
                ),
                ("jgnType", Value::String(ty.to_string())),
            ])
        }
    }
}

/// Port of `graphEdgeToJSONGraphEdge` (JSON.hs).  Less-edges address
/// their endpoints by bare node id; the other two kinds use record ports.
fn json_edge(edge: &GEdge, rules: &NodeRuleMap<'_>) -> Value {
    let class = classify_edge(edge, rules);
    let color = Value::String(class.color().to_string());
    let relation = Value::String(class.relation().to_string());
    match edge {
        GEdge::System(src, tgt) | GEdge::UnsolvedChain(src, tgt) => object([
            ("jgeColor", color),
            ("jgeRelation", relation),
            ("jgeSource", Value::String(conc_fact_id(src))),
            ("jgeTarget", Value::String(prem_fact_id(tgt))),
        ]),
        GEdge::Less(la) => object([
            ("jgeColor", color),
            ("jgeRelation", relation),
            ("jgeSource", Value::String(la.smaller.to_string())),
            ("jgeTarget", Value::String(la.larger.to_string())),
        ]),
    }
}

/// Port of `graphClusterToJSONGraphCluster` (JSON.hs).
fn json_cluster(
    cluster: &Cluster,
    sys: &System,
    rules: &NodeRuleMap<'_>,
    color_map: &NodeColorMap,
) -> Value {
    object([
        (
            "jgcEdges",
            Value::Array(cluster.edges.iter().map(|e| json_edge(e, rules)).collect()),
        ),
        ("jgcName", Value::String(cluster.name.clone())),
        (
            "jgcNodes",
            Value::Array(
                cluster
                    .nodes
                    .iter()
                    .map(|n| json_node(n, sys, color_map))
                    .collect(),
            ),
        ),
    ])
}

/// Port of `sequentToJSONGraph` (JSON.hs).
fn json_graph(label: &str, graph: &Graph<'_>, color_map: &NodeColorMap) -> Value {
    // One index over the original system's nodes for every edge of this graph.
    let rules = graph.system.node_rule_map();
    object([
        (
            "jgAbbrevs",
            Value::Array(
                order_abbreviations_for_json(&graph.abbreviations)
                    .into_iter()
                    // `graphAbbrevtoJSONGraphAbbrev` (JSON.hs).
                    .map(|(term, abbrev, expansion)| {
                        object([
                            ("jgaAbbrev", json_term(abbrev, true)),
                            ("jgaExpansion", json_term(expansion, true)),
                            ("jgaTerm", json_term(term, true)),
                        ])
                    })
                    .collect(),
            ),
        ),
        (
            "jgClusters",
            Value::Array(
                graph
                    .repr
                    .clusters
                    .iter()
                    .map(|c| json_cluster(c, graph.system, &rules, color_map))
                    .collect(),
            ),
        ),
        ("jgDirected", Value::Bool(true)),
        (
            "jgEdges",
            Value::Array(
                graph
                    .repr
                    .edges
                    .iter()
                    .map(|e| json_edge(e, &rules))
                    .collect(),
            ),
        ),
        ("jgLabel", Value::String(label.to_string())),
        (
            "jgNodes",
            Value::Array(
                graph
                    .repr
                    .nodes
                    .iter()
                    .map(|n| json_node(n, graph.system, color_map))
                    .collect(),
            ),
        ),
        (
            "jgType",
            Value::String("Tamarin prover constraint system".to_string()),
        ),
    ])
}

/// Port of `sequentsToJSONPretty` (JSON.hs).
///
/// Renders `{"graphs": [...]}` with aeson-pretty's default 4-space indent and
/// NO trailing newline.  The node colour palette is keyed off each system's
/// RAW `sNodes` (`nodeColorMap (M.elems $ get sNodes system)`), i.e. before
/// compression/simplification.
///
/// Upstream keeps the encoder's output a `ByteString` all the way to
/// `BL.writeFile` (JSON.hs, `src/Web/Theory.hs`), so the
/// wire bytes are the document's own UTF-8 — which is what writing this
/// `String` out as UTF-8 produces.
pub fn sequents_to_json_pretty(
    graph_options: &GraphOptions,
    systems: &[(String, &System)],
) -> String {
    let mut out = Vec::new();
    write_sequents_json_pretty(
        graph_options,
        systems.iter().map(|(l, s)| (l.as_str(), *s)),
        &mut out,
    )
    .expect("Vec<u8> writes are infallible");
    // The writer emits only `escape_into`-escaped strings and ASCII frame
    // bytes, so the document is valid UTF-8 by construction.
    String::from_utf8(out).expect("the JSON writer emits UTF-8")
}

/// [`sequents_to_json_pretty`] streamed into a writer, one graph at a time —
/// the batch `--output-json` path (HS `BL.writeFile`, Batch.hs),
/// where holding every graph's `Value` tree plus the finished document would
/// scale peak RSS with total output size instead of the largest graph.
///
/// Byte-identical to rendering the whole document at once: the frame bytes
/// around each graph contain no `\`, so a `removePseudoUnicode` needle
/// (see [`remove_pseudo_unicode`]) can never straddle a chunk boundary, and
/// applying the rewrite per graph chunk equals applying it to the whole
/// document.
pub fn write_sequents_json_pretty<L, R, W>(
    graph_options: &GraphOptions,
    systems: impl IntoIterator<Item = (L, R)>,
    w: &mut W,
) -> std::io::Result<()>
where
    L: AsRef<str>,
    R: std::borrow::Borrow<System>,
    W: std::io::Write,
{
    // The frame `write_value` gives `object([("graphs", Value::Array(…))])`:
    // root object at level 0, the array's elements at level 2.
    w.write_all(b"{\n    \"graphs\": [")?;
    let mut first = true;
    for (label, system) in systems {
        let system = system.borrow();
        let graph = system_to_graph(system, graph_options);
        let color_map = build_node_color_map(&system.nodes);
        let val = json_graph(label.as_ref(), &graph, &color_map);
        let mut chunk = String::new();
        if !first {
            chunk.push(',');
        }
        chunk.push('\n');
        chunk.push_str(INDENT);
        chunk.push_str(INDENT);
        write_value(&mut chunk, &val, 2);
        w.write_all(remove_pseudo_unicode(chunk).as_bytes())?;
        first = false;
    }
    if first {
        // `write_compound` collapses an empty array to `[]`.
        w.write_all(b"]\n}")
    } else {
        w.write_all(b"\n    ]\n}")
    }
}

/// aeson-pretty's indentation unit at `defConfig` (`confIndent = Spaces 4`).
const INDENT: &str = "    ";

/// Port of `Data.Aeson.Text.string` (aeson 2.1.2.1) — the escaper
/// aeson-pretty's `fromValue` reaches for every string scalar and every
/// object key by handing them to `Aeson.encodeToTextBuilder`.
///
/// Only `"`, `\` and the C0 controls are escaped at all: `"`, `\`, `\n`,
/// `\r` and `\t` get short forms, and every other character below 0x20 —
/// including `\x08` and `\x0c`, which JSON also spells `\b` and `\f` —
/// takes the `\u00xx` form with LOWERCASE hex digits (`showHex`).
/// Everything at or above 0x20 is passed through verbatim, so `<`, `>`,
/// `&`, DEL and astral-plane characters all reach the wire as themselves;
/// `removePseudoUnicode` therefore has no encoder-produced escape to undo
/// (see [`to_pretty_string`]).
///
/// Escapes are rare enough in this schema that the pass-through characters are
/// copied a run at a time: `clean` tracks the start of the verbatim span still
/// owed to `out`, and only an escaped character flushes it.
fn escape_into(out: &mut String, s: &str) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push('"');
    let mut clean = 0;
    for (i, c) in s.char_indices() {
        let short = match c {
            '"' => Some("\\\""),
            '\\' => Some("\\\\"),
            '\n' => Some("\\n"),
            '\r' => Some("\\r"),
            '\t' => Some("\\t"),
            // The remaining C0 controls take the generic `\u00xx` form.
            _ if c < '\u{20}' => None,
            // Verbatim: extend the clean run.
            _ => continue,
        };
        out.push_str(&s[clean..i]);
        match short {
            Some(esc) => out.push_str(esc),
            None => {
                let b = c as u32;
                out.push_str("\\u00");
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0xf) as usize] as char);
            }
        }
        clean = i + c.len_utf8();
    }
    out.push_str(&s[clean..]);
    out.push('"');
}

/// Port of aeson-pretty's `fromValue` / `fromCompound` at `defConfig`: an
/// item list is `pNewline`-separated and indented one level deeper than its
/// brackets, the closing bracket sits at the parent's indent, and an EMPTY
/// container collapses to `[]` / `{}` with no newline inside.
///
/// The schema this module builds holds only strings, arrays, objects and the
/// single `jgDirected: true`; `null` and numbers cannot occur in it.  Their
/// arms below (numbers through `serde_json`'s own `Display`, which is not
/// aeson-pretty's `confNumFormat` rendering) keep the writer total over
/// `Value`.
fn write_value(out: &mut String, v: &Value, level: usize) {
    match v {
        Value::Object(m) => {
            write_compound(out, level, ('{', '}'), m, |out, (k, val), level| {
                escape_into(out, k);
                out.push_str(": ");
                write_value(out, val, level);
            });
        }
        Value::Array(a) => {
            write_compound(out, level, ('[', ']'), a, |out, item, level| {
                write_value(out, item, level);
            });
        }
        Value::String(s) => escape_into(out, s),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Null => out.push_str("null"),
        Value::Number(n) => out.push_str(&n.to_string()),
    }
}

/// `fromCompound` (aeson-pretty): the bracket/indent frame shared by objects
/// and arrays.  `item` writes one element at the already-indented cursor, at
/// nesting depth `level + 1`.
fn write_compound<T>(
    out: &mut String,
    level: usize,
    (open, close): (char, char),
    items: impl IntoIterator<Item = T>,
    mut item: impl FnMut(&mut String, T, usize),
) {
    out.push(open);
    let mut empty = true;
    for (i, elem) in items.into_iter().enumerate() {
        empty = false;
        if i > 0 {
            out.push(',');
        }
        out.push('\n');
        for _ in 0..=level {
            out.push_str(INDENT);
        }
        item(out, elem, level + 1);
    }
    if !empty {
        out.push('\n');
        for _ in 0..level {
            out.push_str(INDENT);
        }
    }
    out.push(close);
}

/// HS `removePseudoUnicode` (JSON.hs), applied to `encodePretty`'s
/// (aeson-pretty at `defConfig`) output:
/// two literal byte-substring rewrites over the chunk, applied in the
/// order the HS composition gives them: `\u003c` → `<` first, then
/// `\u003e` → `>`.  Neither is string-aware, so a source string holding the
/// six characters `\u003c` is escaped to `\\u003c` and then rewritten to the
/// invalid-JSON `\<` — reproduced here rather than avoided.  Since the
/// encoder itself never emits a `\u003c` / `\u003e` escape, that mangling is
/// the pass's only observable effect.  Each rewrite is therefore guarded by a
/// scan for its needle, which keeps the usual whole-chunk copy off the path.
fn remove_pseudo_unicode(mut s: String) -> String {
    if s.contains("\\u003c") {
        s = s.replace("\\u003c", "<");
    }
    if s.contains("\\u003e") {
        s = s.replace("\\u003e", ">");
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fact::{Fact, FactTag};
    use tamarin_term::function_symbols::{AcFctSym, Constructability, NdcState, NoEqSym, Privacy};
    use tamarin_term::lterm::{LSort, NameTag};
    use tamarin_term::term::{f_app_no_eq, lit};

    fn var(name: &str, sort: LSort) -> LNTerm {
        lit(Lit::Var(LVar::new(name, sort, 0)))
    }

    fn sym(name: &str, arity: usize) -> NoEqSym {
        NoEqSym::new(
            name.as_bytes().to_vec(),
            arity,
            Privacy::Public,
            Constructability::Constructor,
        )
    }

    // `cleanString` collapses the wrapped output of the pretty-printer: a
    // `" \n "` run becomes a single space (and is re-examined, so a following
    // space collapses too), a bare newline vanishes, and doubled spaces
    // collapse.
    #[test]
    fn clean_string_flattens_wrapped_render() {
        assert_eq!(clean_string("a \n b"), "a b");
        assert_eq!(clean_string("a\nb"), "ab");
        assert_eq!(clean_string("a    b"), "a b");
        assert_eq!(clean_string("a \n    b"), "a b");
        assert_eq!(clean_string(""), "");
        // A leading `\n` is dropped, then the re-consed space collapses with
        // the indentation that follows.
        assert_eq!(clean_string("\n   x"), " x");
    }

    // `show` of a term is NOT `prettyLNTerm`: arguments are comma-separated
    // without spaces and pairs stay in `pair(a,b)` form.
    #[test]
    fn raw_show_matches_haskell_show_instance() {
        let pair = f_app_no_eq(
            tamarin_term::function_symbols::pair_sym(),
            vec![
                lit(Lit::Con(Name::new(NameTag::Pub, "3"))),
                var("nr", LSort::Fresh),
            ],
        );
        let pk = f_app_no_eq(sym("pk", 1), vec![var("ltkA", LSort::Fresh)]);
        let t = f_app_no_eq(sym("aenc", 2), vec![pair, pk]);
        assert_eq!(show_term(&t), "aenc(pair('3',~nr),pk(~ltkA))");
        // A nullary NoEq symbol shows as the bare name (no parentheses).
        let nullary: LNTerm = f_app_no_eq(sym("g", 0), vec![]);
        assert_eq!(show_term(&nullary), "g");
    }

    // `jgnShow` is present on the OUTERMOST term only, and omitted entirely
    // (rather than emitted as "") on nested subterms and on literals.
    #[test]
    fn jgn_show_only_on_outermost_term() {
        let t = f_app_no_eq(sym("pk", 1), vec![var("ltkA", LSort::Fresh)]);
        let v = json_term(&t, true);
        assert_eq!(v["jgnShow"], Value::String("pk(~ltkA)".into()));
        assert_eq!(v["jgnParams"][0].get("jgnShow"), None);
        assert_eq!(v["jgnParams"][0]["jgnConst"], Value::String("~ltkA".into()));
        assert_eq!(json_term(&t, false).get("jgnShow"), None);
    }

    // The document reaches the wire as its own UTF-8, so the `⊕` an xor term's
    // pretty form carries is the three bytes `E2 8A 95` — not the `C3 A2 C2 8A
    // C2 95` a `String` round-trip would produce.
    #[test]
    fn json_body_keeps_non_ascii_label_in_utf8() {
        let out = sequents_to_json_pretty(
            &GraphOptions::default(),
            &[("Theory: ⊕".to_string(), &System::default())],
        );
        assert!(
            out.as_bytes().windows(3).any(|w| w == b"\xe2\x8a\x95"),
            "label must carry the UTF-8 ⊕"
        );
        assert!(
            !out.as_bytes()
                .windows(6)
                .any(|w| w == b"\xc3\xa2\xc2\x8a\xc2\x95"),
            "the doubly-encoded form must not appear"
        );
    }

    // Derived `Show ACSym`: the plain constructors are bare names, `ACfct`
    // renders its `(name,(privacy,constructability,ndc))` tuple argument.
    #[test]
    fn ac_sym_show_matches_derived_show() {
        assert_eq!(show_ac_sym(&AcSym::Mult), "Mult");
        assert_eq!(show_ac_sym(&AcSym::NatPlus), "NatPlus");
        let f = AcFctSym::new(
            b"bar".to_vec(),
            Privacy::Public,
            Constructability::Constructor,
            NdcState::NotNdc,
        );
        assert_eq!(
            show_ac_sym(&AcSym::AcFct(f)),
            "ACfct (\"bar\",(Public,Constructor,NotNDC))"
        );
    }

    // The empty system serialises to the `root.json` fixture captured from the
    // Haskell oracle: 4-space indent, alphabetical keys, empty arrays inline,
    // and no trailing newline.
    #[test]
    fn empty_system_matches_root_fixture() {
        let out = sequents_to_json_pretty(
            &GraphOptions::default(),
            &[(
                "Theory: NSPK3 Lemma: injective_agree".to_string(),
                &System::default(),
            )],
        );
        assert_eq!(out, include_str!("../../../tests/assets/hsjson_root.json"));
    }

    // A single unsolved action atom reproduces the `simplify.json` fixture:
    // node id / label / metadata layout, `jgnFactTag` "ProtoFact", and the
    // `prettyLNFact` spacing in `jgnFactShow`.  The fact's id is its goal's
    // `<node>:a<gsNr>` (upstream #994), here `#i:a0` for the default status.
    #[test]
    fn unsolved_action_atom_matches_simplify_fixture() {
        use crate::constraint::system::GoalStatus;
        let mut sys = System::default();
        let nid = LVar::new("i", LSort::Node, 0);
        let fa: LNFact = Fact::new(
            FactTag::Proto(
                Multiplicity::Linear,
                tamarin_term::intern::intern_str("Commit"),
                3,
            ),
            vec![
                var("actor", LSort::Msg),
                var("peer", LSort::Msg),
                var("params", LSort::Msg),
            ],
        );
        sys.goals_mut()
            .push((Goal::Action(nid, fa), GoalStatus::default()));
        let out = sequents_to_json_pretty(
            &GraphOptions::default(),
            &[("Theory: NSPK3 Lemma: injective_agree".to_string(), &sys)],
        );
        assert_eq!(
            out,
            include_str!("../../../tests/assets/hsjson_simplify.json")
        );
    }

    fn proto_fact(name: &str, args: &[&str]) -> LNFact {
        Fact::new(
            FactTag::Proto(
                Multiplicity::Linear,
                tamarin_term::intern::intern_str(name),
                args.len(),
            ),
            args.iter().map(|a| var(a, LSort::Msg)).collect(),
        )
    }

    // `goalGraphTarget`: premise and chain goals name the premise they
    // solve, an action goal names its own `<node>:a<gsNr>` (two actions at
    // one timepoint get distinct ids), and the case-split goals name nothing.
    #[test]
    fn goal_graph_target_names_the_solved_graph_element() {
        use crate::constraint::system::GoalStatus;
        use crate::tools::equation_store::SplitId;
        let i = LVar::new("i", LSort::Node, 0);
        let j = LVar::new("j", LSort::Node, 1);
        let (fa, fb) = (proto_fact("A", &["x"]), proto_fact("B", &["y"]));
        let status = |nr| GoalStatus {
            nr,
            ..GoalStatus::default()
        };
        let mut sys = System::default();
        sys.goals_mut()
            .push((Goal::Action(i, fa.clone()), status(4)));
        sys.goals_mut()
            .push((Goal::Action(i, fb.clone()), status(6)));
        let cases = [
            (Goal::Action(i, fa), Some("#i:a4")),
            (Goal::Action(i, fb), Some("#i:a6")),
            (
                Goal::Premise((j, PremIdx(2)), proto_fact("C", &[])),
                Some("#j.1:p2"),
            ),
            (
                Goal::Chain((i, ConcIdx(0)), (j, PremIdx(1))),
                Some("#j.1:p1"),
            ),
            (Goal::Split(SplitId(3)), None),
            (
                Goal::Subterm((var("s", LSort::Msg), var("t", LSort::Msg))),
                None,
            ),
        ];
        for (goal, want) in cases {
            assert_eq!(goal_graph_target(&sys, &goal).as_deref(), want, "{goal:?}");
        }
    }

    // An unsolved-action node lists each fact under its own goal's id
    // (`actionFactId`, upstream #994), while rule actions keep "action".
    #[test]
    fn unsolved_actions_at_one_node_get_their_goal_ids() {
        use crate::constraint::system::GoalStatus;
        let i = LVar::new("i", LSort::Node, 0);
        let mut sys = System::default();
        for (name, nr) in [("A", 9), ("B", 2)] {
            sys.goals_mut().push((
                Goal::Action(i, proto_fact(name, &["x"])),
                GoalStatus {
                    nr,
                    ..GoalStatus::default()
                },
            ));
        }
        let out = sequents_to_json_pretty(&GraphOptions::default(), &[("L".to_string(), &sys)]);
        let ids: Vec<&str> = out
            .lines()
            .filter_map(|l| l.trim().strip_prefix("\"jgnFactId\": \""))
            .map(|l| l.trim_end_matches("\","))
            .collect();
        assert_eq!(ids, ["#i:a9", "#i:a2"], "{out}");
    }

    /// The label's bytes on the wire, as rows `(label, jgLabel bytes, the
    /// document is valid JSON)`.  `Data.Aeson.Text.string` short-forms only
    /// `\"`, `\\`, `\n`, `\r` and `\t`; `<`, `>` and `&` reach the wire
    /// literally.  0x08 and 0x0c take the generic `\u00xx` form rather than
    /// JSON's `\b` / `\f`, and the hex digits are lowercase.
    /// `removePseudoUnicode` is then a raw byte rewrite over the WHOLE
    /// document, not a string-aware pass: a label holding the six characters
    /// `\u003c` is escaped to `\\u003c` and the pass eats the tail of that
    /// escape, leaving the invalid-JSON `\<`.  HS emits exactly this.
    #[test]
    fn escapes_match_data_aeson_text() {
        let rows = [
            (
                "a&b<c>d\"e\\f\ng\rh\ti\u{0}j\u{8}k\u{c}l\u{1f}m",
                "a&b<c>d\\\"e\\\\f\\ng\\rh\\ti\\u0000j\\u0008k\\u000cl\\u001fm",
                true,
            ),
            ("x\\u003cy\\u003ez", "x\\<y\\>z", false),
        ];
        for (label, wire, valid) in rows {
            let out = sequents_to_json_pretty(
                &GraphOptions::default(),
                &[(label.to_string(), &System::default())],
            );
            let expected = concat!(
                "{\n",
                "    \"graphs\": [\n",
                "        {\n",
                "            \"jgAbbrevs\": [],\n",
                "            \"jgClusters\": [],\n",
                "            \"jgDirected\": true,\n",
                "            \"jgEdges\": [],\n",
                "            \"jgLabel\": \"LABEL\",\n",
                "            \"jgNodes\": [],\n",
                "            \"jgType\": \"Tamarin prover constraint system\"\n",
                "        }\n",
                "    ]\n",
                "}",
            );
            assert_eq!(out, expected.replace("LABEL", wire), "{label}");
            assert_eq!(
                serde_json::from_str::<Value>(&out).is_ok(),
                valid,
                "{label}"
            );
        }
    }

    // `roleCluster` groups a rule's nodes under `<role>_Session_<n>`, and
    // `sequentToJSONGraph` (JSON.hs) then serialises them through
    // `graphClusterToJSONGraphCluster` (JSON.hs) instead of the
    // top-level node list.  Every other pin in this module renders an
    // UNCLUSTERED system, so `jgClusters` is `[]` in all of them and the
    // cluster writer is unexercised.
    //
    // Oracle shape, read off `--prove --output-json` of the pinned v1.13.0
    // binary on `examples/sapic/fast/basic/channels1.spthy` (roles `P`,
    // `Process`, `Q`): top-level `jgNodes` is EMPTY while three clusters
    // carry every node, each cluster object is exactly
    // `{jgcEdges, jgcName, jgcNodes}` in that order, and `jgcName` is the
    // cluster's FULL name (`P_Session_1`) — `extractBaseName` picks the
    // colour, never the name.
    #[test]
    fn clustered_system_serialises_through_jg_clusters() {
        use crate::fact::out_fact;
        use crate::rule::{ProtoRuleACInstInfo, ProtoRuleName, Rule, RuleAttributes, RuleInfo};
        let k = lit(Lit::Var(LVar::new("k", LSort::Fresh, 0)));
        let mk = |name: &'static str, role: &str| {
            Rule::new(
                RuleInfo::Proto(ProtoRuleACInstInfo {
                    name: ProtoRuleName::Stand(name),
                    attributes: RuleAttributes {
                        role: Some(role.to_string()),
                        ..Default::default()
                    },
                    loop_breakers: Vec::new(),
                }),
                Vec::new(),
                vec![out_fact(k.clone())],
                vec![out_fact(k.clone())],
            )
        };
        let mut sys = System::empty();
        sys.add_node(LVar::new("a", LSort::Node, 1), mk("InitA", "P"));
        sys.add_node(LVar::new("b", LSort::Node, 2), mk("InitB", "Q"));
        let out = sequents_to_json_pretty(&GraphOptions::default(), &[("L".to_string(), &sys)]);
        assert!(
            out.contains("            \"jgNodes\": [],\n"),
            "clustered nodes must leave the top-level list empty:\n{out}"
        );
        for (name, node) in [("P_Session_1", "#a.1"), ("Q_Session_1", "#b.2")] {
            let block = format!(
                "                {{\n\
                 \x20                   \"jgcEdges\": [],\n\
                 \x20                   \"jgcName\": \"{name}\",\n\
                 \x20                   \"jgcNodes\": [\n\
                 \x20                       {{\n\
                 \x20                           \"jgnColor\": \""
            );
            assert!(out.contains(&block), "{name} cluster object:\n{out}");
            assert!(
                out.contains(&format!("\"jgnId\": \"{node}\",")),
                "{name} must carry its node {node}:\n{out}"
            );
        }
        // This checks the cluster order, which the `contains` checks above
        // cannot see.  HS builds the clusters from `Map.toList nodesByGroup`
        // (GraphRepr.hs) over the `Map String [Node]` that
        // `groupNodesByRole` accumulates.  Data.Map lists its keys
        // in ascending order.  The roles therefore go into the output sorted
        // by name.
        let p = out
            .find("\"jgcName\": \"P_Session_1\"")
            .expect("P_Session_1 cluster");
        let q = out
            .find("\"jgcName\": \"Q_Session_1\"")
            .expect("Q_Session_1 cluster");
        assert!(
            p < q,
            "clusters must reach the wire in ascending role order:\n{out}"
        );
    }
}
