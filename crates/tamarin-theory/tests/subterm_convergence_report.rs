// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Byte-pins HS `checkEquationsSubtermConvergence` (Wellformedness.hs).
//!
//! The check reads `thyEquations = S.toList (stRules sig S.\\ stRulesConvergent
//! sig)`, so it runs off the elaborated signature. The parser adds the rules of
//! every `equations [convergent]:` block to `stRulesConvergent`
//! (Theory/Text/Parser/Signature.hs), which exempts exactly those rules,
//! whatever the order of the blocks. An equation with an AC symbol anywhere
//! in its left-hand side is never subterm convergent (`isSubtermConvergentCtxtRule`,
//! SubtermRule.hs).
//!
//! Expected strings are the bytes of the oracle with upstream PR 992 applied.

use tamarin_parser::parse_theory;
use tamarin_theory::wellformedness::equations::subterm_convergence_report;

/// The report the load pipelines emit (`wellformedness::check_wellformedness`'s
/// subterm member), as its single entry's message, or `None` when the check
/// stays silent.
fn message(src: &str) -> Option<String> {
    let parsed = parse_theory(src, &[]).expect("parse");
    let elaborated = tamarin_theory::elaborate::elaborate(&parsed).expect("elaborate");
    let mut errs = subterm_convergence_report(&elaborated.signature);
    assert!(errs.len() <= 1, "expected at most one entry, got {errs:?}");
    let entry = errs.pop()?;
    assert_eq!(entry.topic, "Subterm Convergence Warning");
    Some(entry.message)
}

/// A non-subterm-convergent equation renders as `sep [nest 2 lhs, "=" <-> rhs]`
/// inside `prettyWfErrorReport`'s own `nest 2` (Wellformedness.hs), so four leading spaces, and the pair-headed rhs prints in angle
/// form.  Oracle: `    ff(x, y) = <x, y>`.
#[test]
fn pair_headed_terms_render_in_angle_form() {
    let msg = message(
        "theory T begin functions: ff/2 equations: ff(x,y) = pair(x,y) \
            rule Test: [ ] --[ ]-> [] end",
    )
    .expect("the equation is not subterm convergent");
    assert!(msg.contains("\n    ff(x, y) = <x, y>\n"), "report: {msg:?}");
}

/// `[convergent]` exempts only the equations of its own block: an unmarked
/// block is reported whether it comes before or after the marked one, and a
/// theory whose only block is marked gets no report.
#[test]
fn convergent_applies_to_its_own_block_only() {
    for src in [
        "theory T begin functions: f/1, g/1, a/0 \
            equations: f(x) = g(x) \
            equations [convergent]: g(y) = a end",
        "theory T begin functions: f/1, g/1, a/0 \
            equations [convergent]: g(y) = a \
            equations: f(x) = g(x) end",
    ] {
        let msg = message(src).expect("the unmarked block is checked");
        assert!(msg.contains("\n    f(x) = g(x)\n"), "report: {msg:?}");
        assert!(!msg.contains("g(y)"), "report: {msg:?}");
    }
    assert_eq!(
        message(
            "theory T begin functions: f/1, g/1 \
                equations [convergent]: f(x) = g(x) end",
        ),
        None,
    );
}

/// The subterm criterion does not hold modulo AC: an equation with an AC
/// symbol in its left-hand side is reported even when its right-hand side is
/// a subterm or a constant, unless it is marked `[convergent]`. Oracle:
/// `    (x merge x) = x`.
#[test]
fn equations_over_ac_symbols_are_not_subterm_convergent() {
    let msg = message(
        "theory T begin functions: merge/2 [AC], g/1, red/0 \
            equations: merge(x, x) = x, g(merge(x, red)) = red end",
    )
    .expect("both equations have an AC symbol in their left-hand side");
    assert!(msg.contains("\n    (x merge x) = x\n"), "report: {msg:?}");
    assert!(
        msg.contains("\n    g((x merge red)) = red\n"),
        "report: {msg:?}"
    );
    assert_eq!(
        message(
            "theory T begin functions: merge/2 [AC], red/0 \
                equations [convergent]: merge(x, x) = x end",
        ),
        None,
    );
}

/// The signature printer (HS `prettyMaudeSigExcept`, Term/Maude/Signature.hs)
/// gives the marked rules an `equations [convergent]:` block of their own
/// only while the unmarked rules would draw the subterm warning; otherwise
/// every rule prints under the convergent header. Oracle bytes.
#[test]
fn convergent_rules_print_in_their_own_block() {
    let signature = |src: &str| {
        let parsed = parse_theory(src, &[]).expect("parse");
        let elaborated = tamarin_theory::elaborate::elaborate(&parsed).expect("elaborate");
        tamarin_theory::pretty_theory::web_signature_block(&elaborated.signature)
    };
    assert_eq!(
        signature(
            "theory T begin functions: f/1, g/1, a/0 \
                equations: f(x) = g(x) \
                equations [convergent]: g(y) = a end",
        ),
        "functions: a/0, f/1, fst/1, g/1, pair/2, snd/1\n\
         equations: f(x) = g(x), fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2\n\
         equations [convergent]: g(y) = a",
    );
    assert_eq!(
        signature(
            "theory T begin functions: f/1, g/1, a/0, h/1 \
                equations [convergent]: g(y) = a \
                equations: h(f(x)) = x end",
        ),
        "functions: a/0, f/1, fst/1, g/1, h/1, pair/2, snd/1\n\
         equations [convergent]:\n    \
         fst(<x.1, x.2>) = x.1,\n    \
         g(y) = a,\n    \
         h(f(x)) = x,\n    \
         snd(<x.1, x.2>) = x.2",
    );
}
