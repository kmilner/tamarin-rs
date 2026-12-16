// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of the `GraphOptions` record from `Graph.hs`.
//!
//! Reading the record out of a render request's query parameters is HS
//! `getOptions` (`src/Web/Handler.hs`) and lives with the web handlers, in
//! `tamarin-server`.

use super::simplify::SimplificationLevel;

/// Options for graph generation.  Mirror of `GraphOptions`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GraphOptions {
    pub simplification_level: SimplificationLevel,
    pub show_auto_source: bool,
    /// If `true`, cluster by similar rule names; if `false`, cluster
    /// by role.  Matches Haskell `goClustering`.
    pub clustering_similar_names: bool,
    pub abbreviate: bool,
    pub compress: bool,
    /// Render intruder and fresh rules as simple nodes in DOT.
    pub compact: bool,
}

impl Default for GraphOptions {
    fn default() -> Self {
        // Mirror of `defaultGraphOptions` (Graph.hs).
        GraphOptions {
            simplification_level: SimplificationLevel::default(),
            show_auto_source: false,
            clustering_similar_names: false,
            abbreviate: true,
            compress: true,
            compact: true,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn defaults_match_haskell() {
        let o = GraphOptions::default();
        assert_eq!(o.simplification_level, SimplificationLevel::SL2);
        assert!(!o.show_auto_source);
        assert!(!o.clustering_similar_names);
        assert!(o.abbreviate);
        assert!(o.compress);
    }
}
