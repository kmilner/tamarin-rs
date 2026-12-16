// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! SAPIC process checks before type inference (`Sapic.Warnings`).

use tamarin_theory::sapic::PlainProcess;
use tamarin_theory::wellformedness::WfError;

use crate::bindings::captured_variables;
use crate::exceptions::WfError as ProcessError;
use crate::locks::check_locks;

pub(crate) const SAPIC_PROCESS_TOPIC: &str = "Wellformedness-error in Process";

/// `warnProcess` reports repeated bindings first, then at most one lock
/// warning. Each body counts separately under the shared topic header.
pub(crate) fn check_wellformedness(p: &PlainProcess) -> Vec<WfError> {
    captured_variables(p)
        .into_iter()
        .map(ProcessError::BoundTwice)
        .chain(check_locks(p))
        .map(|body| WfError::new(SAPIC_PROCESS_TOPIC, format!("  {body}")))
        .collect()
}

#[cfg(test)]
mod tests {
    use tamarin_term::lterm::{LSort, LVar};
    use tamarin_theory::sapic::SapicLVar;

    /// The test covers every branch of HS `Show (SapicLVar)` and `Show LVar`
    /// (Theory/Sapic/Term.hs, Term/LTerm.hs#show, prefix table
    /// Term/LTerm.hs#sortPrefix).  The port splices the result without
    /// change into the body of the `Variable bound twice: …` report.
    #[test]
    fn sapic_lvar_display_matches_hs_show() {
        let show = |name: &str, sort, idx, ty: Option<&str>| {
            SapicLVar::new(LVar::new(name, sort, idx), ty.map(str::to_string)).to_string()
        };
        for (label, got, want) in [
            (
                "msg sort has no prefix",
                show("x", LSort::Msg, 0, None),
                "x",
            ),
            ("fresh prefix", show("k", LSort::Fresh, 0, None), "~k"),
            ("pub prefix", show("a", LSort::Pub, 0, None), "$a"),
            ("node prefix", show("i", LSort::Node, 0, None), "#i"),
            ("nat prefix", show("n", LSort::Nat, 0, None), "%n"),
            // `i /= 0` appends `.i`.  A name that is empty renders the index
            // alone.
            ("nonzero index", show("x", LSort::Msg, 2, None), "x.2"),
            ("indexed fresh", show("k", LSort::Fresh, 1, None), "~k.1"),
            (
                "empty name is the index",
                show("", LSort::Msg, 7, None),
                "7",
            ),
            (
                "type suffix",
                show("m", LSort::Msg, 0, Some("bitstring")),
                "m:bitstring",
            ),
            (
                "prefix, index and type together",
                show("m", LSort::Fresh, 3, Some("lol")),
                "~m.3:lol",
            ),
        ] {
            assert_eq!(got, want, "{label}");
        }
    }
}
