// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Pins HS `acCoherenceReport` (Wellformedness.hs, upstream PR 992), the
//! "AC Coherence Warning" for equations that rewrite at an AC operator but
//! not when that operator has further arguments.
//!
//! The report asks the session's algebra backend to match and normalize. The
//! Maude backend asks Maude, as HS does; the native and proved-only backends
//! ask the Lean matcher and normalizer and must report the same equations.
//!
//! Expected strings are the bytes of the oracle with upstream PR 992 applied.

use tamarin_parser::parse_theory;
use tamarin_term::algebra_backend::AlgebraBackend;
use tamarin_term::algebra_session::AlgebraSession;
use tamarin_test_support::require_maude_path;
use tamarin_theory::wellformedness::equations::ac_coherence_report;

/// The fixture the native-backend tests prove: `merge(red, red) = red` alone
/// leaves `merge(red, merge(red, blue))` and `merge(red, blue)` apart in
/// Maude's variants.
const MARKER: &str =
    include_str!("../../tamarin-prover/tests/fixtures/native_ac_marker_trace.spthy");

/// The extension that the warning names, written out and marked convergent.
const EXTENDED: &str = "theory T begin functions: merge/2 [AC], red/0, blue/0\n\
     equations [convergent]: merge(red(),red()) = red(),\n\
     merge(red(),merge(red(),r)) = merge(red(),r)\nend\n";

/// An extension with the wrong right-hand side covers nothing.
const WRONG: &str = "theory T begin functions: merge/2 [AC], red/0, blue/0\n\
     equations [convergent]: merge(red(),red()) = red(),\n\
     merge(red(),merge(red(),r)) = merge(blue(),r)\nend\n";

/// A user-defined exclusive or: `x + x = 0` is covered by `x + x + y = y`,
/// and `x + 0 = x` by its own variable `x`.
const USER_XOR: &str = "theory T begin functions: xorr/2 [AC], zeroo/0\n\
     equations: xorr(x, x) = zeroo, xorr(xorr(x, x), y) = y, xorr(x, zeroo) = x\nend\n";

/// Idempotence: the fresh variable avoids the index of `x`.
const IDEMPOTENT: &str = "theory T begin functions: merge/2 [AC]\n\
     equations: merge(x, x) = x\nend\n";

const HEADER: &str = "AC Coherence Warning\n====================\n\n  \
     The following equations rewrite at an AC operator, but do not apply when further \
     arguments of that operator are present. Variant computation is then incomplete and \
     Tamarin may miss traces. Add the given extension, or an equation with the same \
     left-hand side and an equal right-hand side. This only restores coherence: the \
     resulting equations must still be convergent and have the finite variant property, \
     otherwise Tamarin may not terminate. Once you have checked this, mark them with \
     'equations [convergent]:'.\n\n";

/// The report on `src` from a session of `backend`, as its single entry's
/// message, or `None` when the check stays silent.
fn message(src: &str, maude: &str, backend: AlgebraBackend) -> Option<String> {
    let parsed = parse_theory(src, &[]).expect("parse");
    let elaborated = tamarin_theory::elaborate::elaborate(&parsed).expect("elaborate");
    // A theory's session, as the batch driver opens it: on native and
    // proved-only it normalizes over an uncertified table on the author's
    // word, as Maude does.
    let handle = AlgebraSession::start_for_tamarin_theory(
        maude,
        elaborated.signature.clone(),
        backend,
        Default::default(),
    )
    .expect("start the backend");
    let mut report = ac_coherence_report(&handle);
    handle.check_backend_status().expect("no backend failure");
    assert!(report.len() <= 1, "expected at most one entry: {report:?}");
    let entry = report.pop()?;
    assert_eq!(entry.topic, "AC Coherence Warning");
    Some(entry.message)
}

/// Each backend this build can run, Maude first.
fn backends() -> Vec<AlgebraBackend> {
    [
        AlgebraBackend::Maude,
        AlgebraBackend::Native,
        AlgebraBackend::ProvedOnly,
    ]
    .into_iter()
    .filter(|backend| backend.validate().is_ok())
    .collect()
}

/// Every backend gives the oracle's report for every theory above.
#[test]
fn every_backend_reports_the_oracle_equations() {
    let Some(maude) = require_maude_path() else {
        return;
    };
    let marker = format!(
        "{HEADER}    (red merge red) = red\n    \
         extension: (r merge red merge red) = (r merge red)\n"
    );
    let idempotent = format!(
        "{HEADER}    (x merge x) = x\n    extension: (x merge x merge r.1) = (x merge r.1)\n"
    );
    let cases: [(&str, &str, Option<&str>); 5] = [
        ("marker", MARKER, Some(&marker)),
        ("wrong extension", WRONG, Some(&marker)),
        ("idempotent", IDEMPOTENT, Some(&idempotent)),
        ("extended", EXTENDED, None),
        ("user xor", USER_XOR, None),
    ];
    for backend in backends() {
        for (name, src, expected) in cases {
            assert_eq!(
                message(src, &maude, backend).as_deref(),
                expected,
                "{name} on {}",
                backend.name()
            );
        }
    }
}

/// Without a handle, as on the web load path when Maude is unavailable, the
/// pass leaves the check out.
#[test]
fn no_handle_reports_nothing() {
    let parsed = parse_theory(MARKER, &[]).expect("parse");
    let elaborated = tamarin_theory::elaborate::elaborate(&parsed).expect("elaborate");
    let report =
        tamarin_theory::wellformedness::check_wellformedness(&elaborated, None).expect("report");
    assert!(
        report
            .iter()
            .all(|entry| entry.topic != "AC Coherence Warning"),
        "{report:?}"
    );
}
