// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

use super::*;
use tamarin_term::maude_sig::{bp_maude_sig, dh_maude_sig};

/// `parse_intruder_rules` is the public entry point with full HS
/// signature `MaudeSig → ctxtDesc → source → Result`.  Verify it
/// works directly on a tiny inline source.
#[test]
fn parse_intruder_rules_handles_tiny_inline() {
    let src = "
        rule (modulo AC) c_exp: [!KU(x), !KU(y)] --[!KU(x^y)]-> [!KU(x^y)]
        rule (modulo AC) d_0_exp 2: [!KD(x^y)] --> [!KD(x)]
    ";
    let rules = parse_intruder_rules(&dh_maude_sig(), "<inline>", src)
        .expect("parse_intruder_rules on inline src");
    assert_eq!(rules.len(), 2);
    assert!(matches!(
        &rules[1].info,
        IntrRuleACInfo::DestrRule {
            remaining_applications: 2,
            ..
        }
    ));
    match &rules[0].info {
        IntrRuleACInfo::ConstrRule { name, fun } => {
            assert_eq!(name.as_slice(), b"_exp");
            assert_eq!(
                *fun,
                tamarin_term::function_symbols::FunSym::NoEq(
                    tamarin_term::function_symbols::exp_sym()
                ),
                "c_exp must resolve `exp` against the signature"
            );
        }
        other => panic!("expected ConstrRule, got {:?}", other),
    }
}

/// Rule names that don't start with `c` or `d` must be rejected.
/// DELIBERATE DIVERGENCE: HS `intrInfo`'s `case name of` has only the
/// `'c':cname` and `'d':dname` arms (Theory/Text/Parser/Rule.hs), so a
/// third prefix is an incomplete-pattern crash there; we return a parse error
/// instead.
#[test]
fn parse_intruder_rules_rejects_non_c_d_prefix() {
    let src = "rule (modulo AC) xfoo:\n   [ ] --> [ ]\n";
    let err = parse_intruder_rules(&dh_maude_sig(), "<bad>", src)
        .expect_err("rule named `xfoo` should be rejected");
    assert!(
        err.message.contains("invalid intruder rule name"),
        "expected `invalid intruder rule name` in error; got {}",
        err.message
    );
}

/// Counterpart to `dh_one_and_dh_neutral_parse_as_constants`: with
/// NO DH builtin enabled, parsing a rule containing a bare `one`
/// must NOT magically convert it to a constant — the parser searches
/// the seeded signature.  HS behaviour: under `pairMaudeSig`, `funSyms`
/// excludes `oneSym`, so `nullaryApp` falls through to `plit` and `one`
/// parses as a variable.  Confirms our seeding mirrors HS.
#[test]
fn one_is_var_when_no_dh_builtin_in_maude_sig() {
    use tamarin_term::maude_sig::pair_maude_sig;
    use tamarin_term::term::Term;
    use tamarin_term::vterm::Lit;

    // The rule name must resolve against the signature (`lookupFun`),
    // so use the always-present `pair` symbol; the point of the test
    // is the bare `one` in the facts.
    let src = "rule (modulo AC) c_pair:\n   [ ] --[ !KU( one ) ]-> [ !KU( one ) ]\n";
    let rules = parse_intruder_rules(&pair_maude_sig(), "<no-dh>", src)
        .expect("parse_intruder_rules under pair_maude_sig");
    assert_eq!(rules.len(), 1);
    let action_term = &rules[0].actions[0].terms()[0];
    match action_term {
        Term::Lit(Lit::Var(v)) => {
            assert_eq!(
                v.name, "one",
                "under pair_maude_sig, `one` should remain a Var; HS-equivalent: \
                     `funSyms pairMaudeSig` does not include `oneSym`"
            );
        }
        other => panic!(
            "expected Var (no DH builtin → MaudeSig has no `one` constant), \
                 got {:?}",
            other,
        ),
    }
}

/// The digests the build's certificate is for are those of the embedded
/// texts (`sha256sum data/intruder_variants_{dh,bp}.spthy`), and the
/// compiler's digest of each embedded text is the digest computed here.
#[test]
fn the_embedded_files_are_the_ones_the_build_certifies() {
    for file in [IntruderVariantsFile::Dh, IntruderVariantsFile::Bp] {
        assert!(file.embedded_text_is_certified(), "{}", file.path());
        assert_eq!(file.embedded_digest(), file.certified_digest());
        assert_eq!(
            sha256_hex(file.text()),
            sha256::to_hex(&file.certified_digest())
        );
        assert_eq!(
            file.fixed_reading(),
            match file {
                IntruderVariantsFile::Dh => mk_dh_intruder_variants(&dh_maude_sig()),
                IntruderVariantsFile::Bp => mk_bp_intruder_variants(&bp_maude_sig()),
            }
        );
    }
    assert_eq!(
        sha256_hex(DH_INTRUDER_VARIANTS_SPTHY),
        "8537fb35eef8383f180deee373c7f33c9b872039ab3bdfeeffe3dd155bbfbec5"
    );
    assert_eq!(
        sha256_hex(BP_INTRUDER_VARIANTS_SPTHY),
        "e6dfe9641a29956e7309893181aa8bc2f64cb68b43133a73af98075e6b49ba97"
    );
}

/// A reading of the file is taken on the build's certificate only where it
/// is the reading with the file's own signature and the linked Lean library
/// is exactly the pinned revision: a theory with a symbol `mult` of its own
/// reads `c_mult` differently, an edited text has another digest, and a
/// dirty, rebuilt or other revision of the library is not the one the
/// certification test ran on.
#[test]
fn only_the_certified_reading_takes_the_build_certificate() {
    use tamarin_term::function_symbols::{Constructability, NoEqSym, Privacy};
    let pin = pinned_algebra_revision().expect("the manifest pins tamarin-algebra");
    let library = |source: String| {
        Some(AlgebraBuild {
            source: source.leak(),
            proofs_checked: true,
        })
    };
    let pinned = library(format!("git:{pin}"));
    let route = |file, rules: &[IntrRuleAC]| intruder_rules_route_with(file, rules, pinned);
    for file in [IntruderVariantsFile::Dh, IntruderVariantsFile::Bp] {
        assert_eq!(
            route(file, file.fixed_reading()),
            IntruderRulesRoute::BuildCertificate
        );
        // Any other identity of the library certifies at run time.
        for other in [
            format!("git:{pin}-dirty"),
            format!("git:{pin}+toolchain:leanprover--lean4---v4.37.0"),
            format!("git:{pin}+lake:/usr/local/bin/lake"),
            format!("git:{}", "0".repeat(40)),
            "sha256:00ff".to_owned(),
            "unknown".to_owned(),
        ] {
            assert_eq!(
                intruder_rules_route_with(file, file.fixed_reading(), library(other.clone())),
                IntruderRulesRoute::RunTime,
                "{other}"
            );
        }
        assert_eq!(
            intruder_rules_route_with(file, file.fixed_reading(), None),
            IntruderRulesRoute::RunTime
        );
        // This binary takes the certificate only if it links the pinned
        // revision: a build without the Lean library, or with a path patch
        // to a dirty tree, certifies at run time.
        let linked = tamarin_term::algebra_backend::algebra_build();
        assert_eq!(
            intruder_rules_route(file, file.fixed_reading()),
            if linked.is_some_and(|linked| linked.source == format!("git:{pin}")) {
                IntruderRulesRoute::BuildCertificate
            } else {
                IntruderRulesRoute::RunTime
            },
            "{linked:?}"
        );
    }
    // A theory's signature with DH and BP builtins reads both files as their
    // own signatures do.
    let joint = dh_maude_sig().merge(bp_maude_sig()).refresh();
    assert_eq!(
        route(IntruderVariantsFile::Dh, &mk_dh_intruder_variants(&joint)),
        IntruderRulesRoute::BuildCertificate
    );
    assert_eq!(
        route(IntruderVariantsFile::Bp, &mk_bp_intruder_variants(&joint)),
        IntruderRulesRoute::BuildCertificate
    );
    let mut own_mult = dh_maude_sig();
    own_mult.st_fun_syms.insert(NoEqSym::new(
        b"mult",
        2,
        Privacy::Public,
        Constructability::Constructor,
    ));
    let own_mult = own_mult.refresh();
    let read = mk_dh_intruder_variants(&own_mult);
    assert_ne!(read.as_slice(), IntruderVariantsFile::Dh.fixed_reading());
    assert_eq!(
        route(IntruderVariantsFile::Dh, &read),
        IntruderRulesRoute::RunTime
    );
    let edited = DH_INTRUDER_VARIANTS_SPTHY.replacen("x.1", "x.2", 1);
    assert_ne!(
        sha256_hex(&edited),
        sha256::to_hex(&IntruderVariantsFile::Dh.certified_digest())
    );
}
