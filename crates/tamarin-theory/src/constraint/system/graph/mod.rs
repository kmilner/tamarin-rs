// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Graph representation, simplification, abbreviations.
//!
//! This module itself is the top-level `Graph.hs`: it holds [`Graph`] and
//! [`system_to_graph`], the single pipeline both renderers
//! ([`super::dot`] -> `Dot.hs`, [`super::json`] -> `JSON.hs`) consume.  The
//! rest mirrors the layout of
//! `lib/theory/src/Theory/Constraint/System/Graph/`:
//!
//! - [`repr`]         -> `GraphRepr.hs`
//! - [`simplify`]     -> `Simplification.hs`
//! - [`abbreviation`] -> `Abbreviation.hs`
//! - [`options`]      -> the `Graph.hs` `GraphOptions` record (reading it out
//!                       of a web request's query parameters is HS
//!                       `getOptions`, `Web/Handler.hs`, and stays in
//!                       `tamarin-server`).
//!
//! and [`color`] holds the `nodeColorMap` palette both renderers key node
//! fills off (`Dot.hs`).

pub mod abbreviation;
pub mod color;
pub mod options;
pub mod render_system;
pub mod repr;
pub mod simplify;

// The three names consumers reach for by the short `graph::` path; everything
// else in the submodules is addressed through the submodule itself.
pub use options::GraphOptions;
pub use render_system::RenderSystem;
pub use simplify::SimplificationLevel;

use abbreviation::{compute_abbreviations, AbbreviationOptions, Abbreviations};
// `Graph.hs` builds on `computeBasicGraphRepr` without exporting it.
use repr::{
    add_cluster_by_role, add_intelligent_cluster_using_similar_names, compute_basic_graph_repr,
    GraphRepr,
};
use simplify::{compress_system, simplify_system};

use crate::constraint::system::System;

/// HS `resolveNodePremFact` (System.hs), as both renderers reach it
/// through Graph.hs.
pub(crate) fn resolve_node_prem_fact<'a>(
    prem: &crate::constraint::constraints::NodePrem,
    rules: &crate::constraint::system::NodeRuleMap<'a>,
) -> Option<&'a crate::fact::LNFact> {
    rules.get(&prem.0).and_then(|ru| ru.premises.get(prem.1 .0))
}

/// HS `resolveNodeConcFact` (System.hs), as both renderers reach it
/// through Graph.hs.
pub(crate) fn resolve_node_conc_fact<'a>(
    conc: &crate::constraint::constraints::NodeConc,
    rules: &crate::constraint::system::NodeRuleMap<'a>,
) -> Option<&'a crate::fact::LNFact> {
    rules
        .get(&conc.0)
        .and_then(|ru| ru.conclusions.get(conc.1 .0))
}

/// HS `check p = maybe False p (resolveNodePremFact tgt graph) || maybe
/// False p (resolveNodeConcFact src graph)`, shared by `dotEdge` (Dot.hs) and
/// `getRelationType`/`colorEdge` (JSON.hs): the target premise's fact is
/// tested first, then the source conclusion's.
pub(crate) fn edge_fact_check(
    prem: Option<&crate::fact::LNFact>,
    conc: Option<&crate::fact::LNFact>,
    p: fn(&crate::fact::LNFact) -> bool,
) -> bool {
    prem.is_some_and(p) || conc.is_some_and(p)
}

/// Mirror of HS `Graph` (Graph.hs) restricted to the fields the two
/// renderers read.
pub struct Graph<'a> {
    /// HS `_gSystem`: the ORIGINAL, un-compressed/un-simplified system handed
    /// to [`system_to_graph`].  `resolveNodePremFact`/`resolveNodeConcFact`
    /// (Graph.hs) look facts up in it, so BOTH renderers type and colour
    /// an edge from this system's rules — `dotEdge`'s `check` (System/Dot.hs)
    /// and `getRelationType`/`colorEdge` (JSON.hs) — even for an
    /// endpoint the compression hid.
    pub system: &'a System,
    /// HS `_gRepr`.
    pub repr: GraphRepr,
    /// HS `_gAbbreviations`.
    pub abbreviations: Abbreviations,
}

/// Port of `systemToGraph` (Graph.hs).
///
/// Abbreviations are computed unconditionally: `goAbbreviate` gates only their
/// APPLICATION — in the DOT renderer at `renderLNFact` (System/Dot.hs) and at
/// `when abbreviate generateLegend` (System/Dot.hs), and not at all in the JSON
/// export, which lists them verbatim while leaving node terms unabbreviated
/// (the frontend performs the substitution).
pub fn system_to_graph<'a>(sys: &'a System, options: &GraphOptions) -> Graph<'a> {
    // SL0/SL1 without compression are read-only, so project the graph directly
    // from the prover system. Mutating modes cross the clone-for-render
    // boundary and remain sealed in RenderSystem.
    let working = if options.compress
        || matches!(
            options.simplification_level,
            SimplificationLevel::SL2 | SimplificationLevel::SL3
        ) {
        let working = RenderSystem::from_prover(sys.clone());
        let working = if options.compress {
            compress_system(working)
        } else {
            working
        };
        Some(simplify_system(options.simplification_level, working))
    } else {
        None
    };
    let simplified = working.as_deref().unwrap_or(sys);
    let mut repr = compute_basic_graph_repr(simplified);
    if options.simplification_level == SimplificationLevel::SL3 {
        repr::collapse_adversary_steps(&mut repr);
    }
    if options.clustering_similar_names {
        add_intelligent_cluster_using_similar_names(&mut repr);
    } else {
        add_cluster_by_role(&mut repr);
    }
    let abbreviations = compute_abbreviations(&repr, &AbbreviationOptions::default());
    Graph {
        system: sys,
        repr,
        abbreviations,
    }
}
