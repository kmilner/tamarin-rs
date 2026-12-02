// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! HS `checkEquationsSubtermConvergence` (Wellformedness.hs) — the
//! "Subterm Convergence Warning" over the elaborated signature's subterm-rule
//! Set — and HS `acCoherenceReport`, the "AC Coherence Warning".

use tamarin_term::algebra_session::AlgebraSession;
use tamarin_term::function_symbols::FunSym;
use tamarin_term::lterm::{bounds_var_idx, frees, sort_of_lnterm, LNTerm, LSort, LVar, Name};
use tamarin_term::maude_sig::MaudeSig;
use tamarin_term::norm::norm;
use tamarin_term::pretty::pretty_nterm;
use tamarin_term::rewriting::{Equal, RRule};
use tamarin_term::subst::{apply_vterm, Subst};
use tamarin_term::subterm_rule::{is_subterm_convergent, CtxtStRule};
use tamarin_term::term::{f_app_ac, Term};
use tamarin_term::vterm::{var_term, Lit};

use crate::pretty_hpj::{self as hpj, Doc};

use super::{underline_topic, WfError};

/// The topic of [`subterm_convergence_report`].
pub const SUBTERM_CONVERGENCE_TOPIC: &str = "Subterm Convergence Warning";
/// The topic of [`ac_coherence_report`].
pub const AC_COHERENCE_TOPIC: &str = "AC Coherence Warning";

/// Port of HS `checkEquationsSubtermConvergence` (Wellformedness.hs).
///
/// HS works on `thyEquations thy = S.toList (stRules sig S.\\
/// stRulesConvergent sig)` — the SIGNATURE's subterm-rule Set less the rules
/// of `equations [convergent]:` blocks, NOT the parser-AST `equations:`
/// blocks — and this
/// function reproduces it byte-for-byte from the elaborated `MaudeSig` and
/// the ported HughesPJ printer:
///
///   * order = `sig.st_rules` `BTreeSet` iteration = HS `S.toList` (derived
///     `Ord CtxtStRule`), so e.g. `f1, f2, f3, g` rather than source order
///     `f1, g, f2, f3`;
///   * each equation = `prettyCtxtStRule r = sep [nest 2 lhs, "=" <-> rhs]`
///     (SubtermRule.hs), each side rendered via
///     `pretty_nterm` so a wide RHS wraps (HS `prettyTerm`'s `fsep` ppFun,
///     Term/Term.hs);
///   * an equation with an AC symbol in its left-hand side is never subterm
///     convergent ([`is_subterm_convergent`]).
pub fn subterm_convergence_report(sig: &MaudeSig) -> Vec<WfError> {
    // HS: `nonSubtermEquations = filterNonSubtermCtxtRule (thyEquations thy)`.
    let non_conv: Vec<&CtxtStRule> = sig
        .st_rules
        .iter()
        .filter(|r| !sig.st_rules_convergent.contains(*r) && !is_subterm_convergent(r))
        .collect();
    if non_conv.is_empty() {
        return Vec::new();
    }

    // Equation list: `vcat (map prettyCtxtStRule nonSubtermEquations)`, each
    // `sep [nest 2 lhs, "=" <-> rhs]`, all rendered inside prettyWfErrorReport's
    // outer `nest 2`.  Build it as one HughesPJ Doc so the wrap decision +
    // indentation are HS-exact.
    //
    // WIDTH: [`hpj::DEFAULT_LINE_LENGTH`] / [`hpj::DEFAULT_RIBBON`] — NOT the theory body's
    // `renderDoc` width of 110/73 (Console.hs).  The
    // pre-rendered string is emitted verbatim inside the `/* ... */` comment,
    // so the equation list wraps at the 100/67 budget, e.g. `f3`/`f6` (inline
    // width 73 from column 4) wrap while `f2` (66) stays inline.  This is a
    // SEPARATE width from the `equations:` block, which is part of the theory
    // body and renders at 110/73.
    let eq_lines = {
        let docs: Vec<Doc> = non_conv
            .iter()
            .map(|r| {
                let lhs = pretty_nterm(&r.lhs).nest(2);
                let rhs = pretty_nterm(&r.rhs.term);
                let eq_doc = Doc::text("=").beside_sp(rhs);
                hpj::sep(vec![lhs, eq_doc])
            })
            .collect();
        // Outer `nest 2` from prettyWfErrorReport `(nest 2 . vcat ...)`.
        let mut s = hpj::vcat(docs)
            .nest(2)
            .render_with(hpj::DEFAULT_LINE_LENGTH, hpj::DEFAULT_RIBBON);
        s.push('\n');
        s
    };

    // Assemble the full message block: topic header, intro, equations,
    // footer.
    let mut msg = String::new();
    msg.push_str(&underline_topic(SUBTERM_CONVERGENCE_TOPIC));
    msg.push('\n'); // blank line before intro (HS `$-$`)
    msg.push_str("  User-defined equations must be convergent and have the finite variant property. The following equations are not subterm convergent. If you are sure that the set of equations is nevertheless convergent and has the finite variant property, you can ignore this warning and continue \n");
    msg.push('\n'); // blank line after intro (HS `$-$` before vcat)
    msg.push_str(&eq_lines);
    // HS: `$-$ text " \n For more information..."` — note the leading space.
    msg.push_str("   \n For more information, please refer to the manual : https://tamarin-prover.com/manual/master/book/010_modeling-issues.html ");

    vec![WfError::new(SUBTERM_CONVERGENCE_TOPIC, msg)]
}

/// Port of HS `acCoherenceReport` (Wellformedness.hs): the equations that
/// rewrite at an AC operator but not when that operator has further
/// arguments.
///
/// Maude computes complete variants only if every equation whose left-hand
/// side has an AC operator `f` at its root also applies when further factors
/// are present. Rewriting does this implicitly, variant narrowing does not.
/// For each such equation `lhs = rhs` and a fresh variable `r` of the sort of
/// `lhs`, the check asks whether `f(lhs, r)` is an instance modulo AC of the
/// left-hand side of some rule of the signature that rewrites it to a term
/// with the normal form of `f(rhs, r)`. Before matching, it tries each
/// message variable that is an argument of `lhs` and occurs nowhere else in
/// it: that variable can absorb `r`.
///
/// The questions go to the session's algebra backend: `match` and `reduce`,
/// as HS's `solveMatchLNTerm` and `norm'` send them to Maude. On the native
/// and proved-only backends the Lean matcher and normalizer answer them.
/// A backend error is latched on the handle ([`AlgebraSession::absorb`]), so a
/// placeholder answer never becomes a verdict.
pub fn ac_coherence_report(algebra: &AlgebraSession) -> Vec<WfError> {
    let sig = algebra.maude_sig();
    let rules: Vec<RRule<LNTerm>> = sig.rrules().into_iter().collect();
    let nf = |t: &LNTerm| algebra.absorb(norm(algebra, t), || t.clone());
    let mut missing = Vec::new();
    for rule in sig.st_rules.iter() {
        let (lhs, rhs) = (&rule.lhs, &rule.rhs.term);
        let Term::App(FunSym::Ac(op), args) = lhs else {
            continue;
        };
        // HS `freshLVar "r" (sortOfLNTerm lhs) `evalFreshAvoiding` (lhs, rhs)`.
        let idx = bounds_var_idx(&(lhs.clone(), rhs.clone())).map_or(0, |(_, max)| max + 1);
        let r: LNTerm = var_term(LVar {
            name: tamarin_term::intern::intern_str("r"),
            sort: sort_of_lnterm(lhs),
            idx,
        });
        let ext = |t: &LNTerm| f_app_ac(*op, vec![t.clone(), r.clone()]);
        let extended = ext(lhs);
        let target = nf(&ext(rhs));
        let reaches_target =
            |s: Subst<Name, LVar>, rhs: &LNTerm| nf(&apply_vterm(&s, rhs.clone())) == target;
        // A variable argument that occurs only once can absorb the remainder.
        // Trying this first avoids enumerating the many matchers of equations
        // with several such variables.
        let absorbed = args.iter().any(|arg| {
            let Term::Lit(Lit::Var(v)) = arg else {
                return false;
            };
            // HS `v `notElem` frees (delete (varTerm v) as)`: `delete` drops
            // the first occurrence only.
            let first = args.iter().position(|a| a == arg);
            let rest: Vec<LNTerm> = args
                .iter()
                .enumerate()
                .filter(|&(j, _)| Some(j) != first)
                .map(|(_, a)| a.clone())
                .collect();
            v.sort == LSort::Msg
                && !frees(&rest).contains(v)
                && reaches_target(Subst::from_list([(*v, ext(arg))]), rhs)
        });
        let covered = absorbed
            || rules.iter().any(|rule| {
                let problem = [Equal::new(extended.clone(), rule.lhs.clone())];
                algebra
                    .absorb(algebra.match_eqs(&problem), Vec::new)
                    .into_iter()
                    .any(|s| reaches_target(Subst::from_list(s), &rule.rhs))
            });
        if !covered {
            missing.push((rule, extended, target));
        }
    }
    if missing.is_empty() {
        return Vec::new();
    }
    // `prettyCtxtStRule rule $-$ nest 2 (text "extension:" <-> prettyLNTerm l
    // <-> operator_ "=" <-> prettyLNTerm rr)`, inside prettyWfErrorReport's
    // `nest 2`, at the width of [`subterm_convergence_report`]'s list.
    let docs: Vec<Doc> = missing
        .iter()
        .map(|(rule, l, rr)| {
            let equation = hpj::sep(vec![
                pretty_nterm(&rule.lhs).nest(2),
                Doc::text("=").beside_sp(pretty_nterm(&rule.rhs.term)),
            ]);
            let extension = Doc::text("extension:")
                .beside_sp(pretty_nterm(l))
                .beside_sp(Doc::text("="))
                .beside_sp(pretty_nterm(rr));
            equation.above_g(extension.nest(2))
        })
        .collect();
    let topic = AC_COHERENCE_TOPIC;
    let mut msg = underline_topic(topic);
    msg.push('\n');
    // HS `text "...'equations [convergent]:'.\n" $-$ vcat [...]`: the text's
    // own newline leaves an unindented blank line.
    msg.push_str("  The following equations rewrite at an AC operator, but do not apply when further arguments of that operator are present. Variant computation is then incomplete and Tamarin may miss traces. Add the given extension, or an equation with the same left-hand side and an equal right-hand side. This only restores coherence: the resulting equations must still be convergent and have the finite variant property, otherwise Tamarin may not terminate. Once you have checked this, mark them with 'equations [convergent]:'.\n\n");
    msg.push_str(
        &hpj::vcat(docs)
            .nest(2)
            .render_with(hpj::DEFAULT_LINE_LENGTH, hpj::DEFAULT_RIBBON),
    );
    msg.push('\n');
    vec![WfError::new(topic, msg)]
}
