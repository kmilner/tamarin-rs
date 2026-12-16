// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Port of `Term.SubtermRule` from `lib/term/src/Term/SubtermRule.hs`.

use crate::lterm::{frees, LNTerm};
use crate::positions::{positions_non_var, Position};
use crate::rewriting::RRule;
use crate::term::Term;

/// Right-hand side of a context subterm rewrite rule.
///
/// HS `data StRhs = StRhs [Position] LNTerm` derives `Ord` over the positions
/// then the term (SubtermRule.hs).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct StRhs {
    pub positions: Vec<Position>,
    pub term: LNTerm,
}

/// HS `data CtxtStRule = CtxtStRule LNTerm StRhs` derives `Ord` over the
/// left-hand side then the right-hand side (SubtermRule.hs).  A
/// signature holds these in a `BTreeSet`, whose iteration order reaches the
/// printed `equations:` block and the wellformedness report.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CtxtStRule {
    pub lhs: LNTerm,
    pub rhs: StRhs,
}

impl CtxtStRule {
    pub fn new(lhs: LNTerm, rhs: StRhs) -> Self {
        CtxtStRule { lhs, rhs }
    }

    pub fn to_rrule(&self) -> RRule<LNTerm> {
        RRule::new(self.lhs.clone(), self.rhs.term.clone())
    }
}

/// Find every position in `haystack` where `needle` occurs.
pub fn find_subterm(haystack: &LNTerm, needle: &LNTerm) -> Vec<Position> {
    fn go(haystack: &LNTerm, needle: &LNTerm, prefix: &mut Vec<i64>, out: &mut Vec<Position>) {
        if haystack == needle {
            out.push(prefix.clone());
            return;
        }
        if let Term::App(_, args) = haystack {
            for (i, a) in args.iter().enumerate() {
                prefix.push(i as i64);
                go(a, needle, prefix, out);
                prefix.pop();
            }
        }
    }
    let mut out = Vec::new();
    let mut prefix = Vec::new();
    go(haystack, needle, &mut prefix, &mut out);
    out
}

/// `findAllSubterms l r`: positions of `r` in `l`, recursing into `r`'s
/// subterms if `r` doesn't occur. Returns `None` if no variable in `r`
/// appears in `l`.
pub fn find_all_subterms(l: &LNTerm, r: &LNTerm) -> Option<Vec<Position>> {
    use crate::vterm::Lit;
    let direct = find_subterm(l, r);
    match r {
        Term::App(_, args) => {
            if !direct.is_empty() {
                return Some(direct);
            }
            let mut out = Vec::new();
            for sub in args.iter() {
                let parts = find_all_subterms(l, sub)?;
                out.extend(parts);
            }
            Some(out)
        }
        Term::Lit(Lit::Var(_)) => {
            if direct.is_empty() {
                None
            } else {
                Some(direct)
            }
        }
        Term::Lit(Lit::Con(_)) => None,
    }
}

/// Convert a rewrite rule to a context subterm rule (`rRuleToCtxtStRule`).
pub fn rrule_to_ctxt_st_rule(rule: &RRule<LNTerm>) -> Option<CtxtStRule> {
    if matches!(rule.lhs, Term::Lit(_)) {
        return None;
    }
    if frees(&rule.rhs).is_empty() {
        return Some(CtxtStRule::new(
            rule.lhs.clone(),
            StRhs {
                positions: positions_non_var(&rule.lhs),
                term: rule.rhs.clone(),
            },
        ));
    }
    let positions = find_all_subterms(&rule.lhs, &rule.rhs)?;
    // Only the first position must be a proper subterm (SubtermRule.hs).
    if positions.is_empty() || positions[0].is_empty() {
        return None;
    }
    Some(CtxtStRule::new(
        rule.lhs.clone(),
        StRhs {
            positions,
            term: rule.rhs.clone(),
        },
    ))
}

/// `isSubtermConvergentCtxtRule`: RHS is constant or appears as a subterm
/// of LHS, and the LHS has no AC symbol. Modulo AC the subterm criterion
/// guarantees neither convergence nor the finite variant property, e.g. for
/// `f(x,x) = x`, `f(a,b) = c`, or `g(f(x,y)) = x` with an AC symbol `f`.
pub fn is_subterm_convergent(rule: &CtxtStRule) -> bool {
    if has_ac(&rule.lhs) {
        return false;
    }
    let rhs = &rule.rhs.term;
    if frees(rhs).is_empty() {
        return true;
    }
    !find_subterm(&rule.lhs, rhs).is_empty()
}

/// HS `hasAC` (SubtermRule.hs): an AC symbol occurs in the term.
fn has_ac(t: &LNTerm) -> bool {
    match t {
        Term::Lit(_) => false,
        Term::App(f, args) => f.is_ac() || args.iter().any(has_ac),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::builtin::{msg_var, pair};

    /// The two derived `Ord`s read the HS field order: a rule's LHS decides
    /// before its RHS, and inside the RHS the positions decide before the
    /// term.
    #[test]
    fn ctxt_st_rule_ord_follows_the_haskell_field_order() {
        let x = msg_var("x", 0);
        let y = msg_var("y", 0);
        let rhs = |positions: Vec<Position>, term: LNTerm| StRhs { positions, term };
        assert!(rhs(vec![vec![0]], y.clone()) < rhs(vec![vec![1]], x.clone()));
        assert!(rhs(vec![vec![0]], x.clone()) < rhs(vec![vec![0]], y.clone()));
        assert!(
            CtxtStRule::new(x.clone(), rhs(vec![vec![1]], y.clone()))
                < CtxtStRule::new(y.clone(), rhs(vec![vec![0]], x.clone()))
        );
    }

    #[test]
    fn find_subterm_finds_all_occurrences() {
        let needle = msg_var("x", 0);
        let inner = pair(needle.clone(), msg_var("y", 0));
        let outer = pair(needle.clone(), inner);
        // The order is left-to-right and outermost-first.  The direct child at
        // [0] comes before the nested occurrence at [1,0].  HS
        // `findSubtermPrime` builds each position with a cons of the indices.
        // It then applies `reverse` at the hit.  The recorded position
        // therefore reads root→leaf.
        assert_eq!(find_subterm(&outer, &needle), vec![vec![0i64], vec![1, 0]]);
    }

    #[test]
    fn ground_rhs_selects_only_nonvariable_positions() {
        let x = msg_var("x", 0);
        let y = msg_var("y", 0);
        let c = crate::lterm::pub_term("c");
        for (lhs, expected) in [
            (pair(x.clone(), y), vec![vec![]]),
            (
                pair(x.clone(), pair(x, c.clone())),
                vec![vec![], vec![1], vec![1, 1]],
            ),
        ] {
            let rule = RRule::new(lhs, c.clone());
            assert_eq!(
                rrule_to_ctxt_st_rule(&rule).unwrap().rhs.positions,
                expected
            );
        }
    }

    #[test]
    fn literal_lhs_is_rejected_for_ground_and_variable_rhs() {
        let x = msg_var("x", 0);
        let c = crate::lterm::pub_term("c");
        for rhs in [c.clone(), x.clone()] {
            for lhs in [c.clone(), x.clone()] {
                assert!(rrule_to_ctxt_st_rule(&RRule::new(lhs, rhs.clone())).is_none());
            }
        }
    }

    /// HS `rRuleToCtxtStRule` (SubtermRule.hs) rejects via the `[]:_`
    /// arm only when the empty position is at the HEAD of the position list.
    /// For `h(x) = f(x, h(x))`, `findAllSubterms` yields `[[0], []]`: the
    /// empty position is SECOND, so HS keeps the rule (`pos -> Just`).
    ///
    /// Verified against the real HS prover (v1.13.0): loading this equation
    /// with `--prove` accepts it (it appears in the loaded theory with a
    /// non-subterm-convergence wellformedness warning), it is NOT rejected
    /// with "Not a correct equation".
    #[test]
    fn empty_position_only_rejects_at_head() {
        use crate::function_symbols::{Constructability, NoEqSym, Privacy};
        use crate::term::f_app_no_eq;
        let h_sym = NoEqSym::new(
            b"h".to_vec(),
            1,
            Privacy::Public,
            Constructability::Constructor,
        );
        let f_sym = NoEqSym::new(
            b"f".to_vec(),
            2,
            Privacy::Public,
            Constructability::Constructor,
        );
        let x = msg_var("x", 0);
        let lhs: LNTerm = f_app_no_eq(h_sym, vec![x.clone()]); // h(x)
        let rhs: LNTerm = f_app_no_eq(f_sym, vec![x.clone(), lhs.clone()]); // f(x, h(x))
        let rule = RRule::new(lhs, rhs);
        let ctxt = rrule_to_ctxt_st_rule(&rule).expect("must not be rejected");
        // `x` at position [0] inside arg 0, then the whole `h(x)` from arg 1.
        assert_eq!(ctxt.rhs.positions, vec![vec![0i64], Vec::<i64>::new()]);
    }
}
