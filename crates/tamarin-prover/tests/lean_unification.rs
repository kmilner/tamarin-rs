//! Exercise the native backend through actual protocol proof search.
#![cfg(feature = "lean-unification")]

mod common;

use std::process::Command;

fn run(backend: &str) -> (String, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"));
    command
        .arg(if backend == "proved-only" {
            "--with-maude=/nonexistent".to_owned()
        } else {
            common::maude_arg().expect("Maude oracle")
        })
        .arg(format!("--algebra-backend={backend}"))
        .arg("--prove")
        .arg(common::fixture("lean_unification.spthy"))
        .arg("--processors=2")
        .arg("--maude-processes=2")
        .env("TAM_ALGEBRA_STATS", "1")
        .env_remove("TAM_RS_NATIVE_REFERENCE")
        .env_remove("TAM_RS_VARIANT_CHECK_WORK");
    let output = command.output().expect("run prover");
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{stdout}\n{stderr}");
    (stdout, stderr)
}

fn lean_calls(stderr: &str) -> u64 {
    stderr
        .lines()
        .filter_map(|line| line.split_once("lean_unify="))
        .map(|(_, count)| count.trim().parse::<u64>().expect("Lean counter"))
        .sum()
}

/// The answers of `command` that `[ALGEBRA_PROVENANCE]` attributes to
/// `origin`, fresh and cached, over every session of the run.
fn provenance(stderr: &str, command: &str, origin: &str) -> u64 {
    let prefix = format!("[ALGEBRA_PROVENANCE] {command} fresh: ");
    let key = format!("{origin}=");
    stderr
        .lines()
        .filter_map(|line| line.strip_prefix(prefix.as_str()))
        .flat_map(|row| row.split_whitespace())
        .filter_map(|cell| cell.strip_prefix(key.as_str()))
        .map(|count| count.parse::<u64>().expect("provenance count"))
        .sum()
}

/// The algebra answers the solver settled in trusted Rust, or passed on to
/// the backend, as the `[ALGEBRA_PROVENANCE] solver` line counts them, over
/// every session of the run: `field` is e.g. `unify free_mgu`.
fn solver_answers(stderr: &str, field: &str) -> u64 {
    let (group, key) = field.split_once(' ').expect("group and key");
    stderr
        .lines()
        .filter_map(|line| line.strip_prefix("[ALGEBRA_PROVENANCE] solver "))
        .filter_map(|line| line.split_once("): ").map(|(_, counts)| counts))
        .flat_map(|counts| counts.split(" | "))
        .filter_map(|part| part.strip_prefix(group)?.strip_prefix(' '))
        .flat_map(|cells| cells.split_whitespace())
        .filter_map(|cell| cell.strip_prefix(key)?.strip_prefix('='))
        .map(|count| count.parse::<u64>().expect("solver count"))
        .sum()
}

#[test]
fn proved_only_proof_rests_on_the_proved_exports_and_matches_maude() {
    if !common::maude_available() {
        return;
    }
    let (native_stdout, native_stderr) = run("proved-only");
    let (maude_stdout, maude_stderr) = run("maude");
    assert!(
        native_stdout
            .lines()
            .any(|line| line.contains("conjunction_reachable") && line.contains("verified")),
        "{native_stdout}"
    );
    assert_eq!(
        comparable_proof(&native_stdout),
        comparable_proof(&maude_stdout)
    );
    assert!(lean_calls(&native_stderr) > 0, "{native_stderr}");
    assert_eq!(lean_calls(&maude_stderr), 0, "{maude_stderr}");
    // Every unification and every match of the native run that reached the
    // backend is the answer of one proved export, or of the tuple unpacker
    // composed with one. The solver line counts what did not reach it.
    assert!(
        provenance(&native_stderr, "unify", "proved") > 0,
        "{native_stderr}"
    );
    for command in ["unify", "match"] {
        for origin in ["assumed", "shared_rust", "maude"] {
            assert_eq!(
                provenance(&native_stderr, command, origin),
                0,
                "{command} {origin}: {native_stderr}"
            );
        }
    }
    // No reduction of the native run that reached the backend is a Rust
    // shortcut of the backend.
    assert_eq!(provenance(&native_stderr, "reduce", "shared_rust"), 0);
    for command in ["unify", "match", "reduce", "variants"] {
        assert_eq!(provenance(&native_stderr, command, "maude"), 0);
        assert_eq!(provenance(&maude_stderr, command, "proved"), 0);
    }
    assert!(provenance(&maude_stderr, "unify", "maude") > 0);
    // Beside them, the answers the solver settled in trusted Rust before
    // asking the backend. The equation store's free unifier settles none on
    // proved-only, where the handle answers every request the store makes,
    // and settles some on Maude.
    for field in ["unify free_mgu", "unify contradiction"] {
        assert_eq!(solver_answers(&native_stderr, field), 0, "{native_stderr}");
    }
    assert!(
        solver_answers(&native_stderr, "unify sent_on") > 0,
        "{native_stderr}"
    );
    let free = ["unify free_mgu", "unify contradiction"]
        .iter()
        .map(|field| solver_answers(&maude_stderr, field))
        .sum::<u64>();
    assert!(free > 0, "{maude_stderr}");
}

/// The solver's source matcher and guard matcher, and the head filter in
/// front of the sources, answer matches in Rust on native (`local`). On
/// proved-only they send every match to the proved matcher (`sent_on`), and
/// the proof is the same.
#[test]
fn proved_only_solver_asks_the_proved_matcher_for_every_match() {
    let example = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tamarin-prover/examples/Tutorial.spthy");
    let stats = [("TAM_ALGEBRA_STATS", "1")];
    let (proved_stdout, proved_stderr) =
        run_model_with(&example, "proved-only", &["--prove"], &stats);
    assert!(
        proved_stdout.contains("Client_auth (all-traces): verified"),
        "{proved_stdout}"
    );
    for site in ["source_match", "guard_match"] {
        let local = solver_answers(&proved_stderr, &format!("{site} local"));
        let sent_on = solver_answers(&proved_stderr, &format!("{site} sent_on"));
        assert_eq!(local, 0, "{site}: {proved_stderr}");
        assert!(sent_on > 0, "{site}: {proved_stderr}");
    }
    assert_eq!(provenance(&proved_stderr, "match", "shared_rust"), 0);
    if !common::maude_available() {
        return;
    }
    let (native_stdout, native_stderr) = run_model_with(&example, "native", &["--prove"], &stats);
    for site in ["source_match", "guard_match"] {
        let local = solver_answers(&native_stderr, &format!("{site} local"));
        assert!(local > 0, "{site}: {native_stderr}");
    }
    assert_parity(
        Parity::Output,
        &proved_stdout,
        &native_stdout,
        "Tutorial.spthy",
    );
}

fn comparable_proof(stdout: &str) -> String {
    common::normalize_stdout(stdout)
        .lines()
        .filter(|line| !line.starts_with("Maude version "))
        .map(|line| format!("{line}\n"))
        .collect()
}

/// How much of the proved-only output a test compares with Maude's. The
/// native backend spells the witnesses of a unifier and lists a family of
/// variants as the Maude backend does, and proved-only uses native's family
/// of unifiers wherever the unify check export accepts it, so the whole
/// output is the same wherever that family is accepted. Where it is not, the
/// proved unifier may list its complete family in another order than Maude
/// and number the engine's witnesses differently, which renames variables
/// and renumbers cases. The verdicts cannot differ.
#[derive(Clone, Copy)]
enum Parity {
    /// The whole output.
    Output,
    /// Each lemma's verdict and step count.
    Summary,
}

fn assert_parity(parity: Parity, actual: &str, reference: &str, context: &str) {
    let summary = |stdout: &str| {
        stdout
            .lines()
            .map(str::trim)
            .filter(|line| line.contains(" (all-traces): ") || line.contains(" (exists-trace): "))
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    match parity {
        Parity::Output => assert_eq!(
            comparable_proof(actual),
            comparable_proof(reference),
            "{context}"
        ),
        Parity::Summary => assert_eq!(summary(actual), summary(reference), "{context}"),
    }
}

fn assert_native_parity(fixture: &str, expected: &[&str]) {
    assert_fixture_parity(fixture, expected, Parity::Output);
}

fn assert_fixture_parity(fixture: &str, expected: &[&str], parity: Parity) {
    if !common::maude_available() {
        return;
    }
    let mut outputs = Vec::new();
    for backend in ["proved-only", "maude"] {
        let output = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
            .arg(format!("--algebra-backend={backend}"))
            .arg(if backend == "proved-only" {
                "--with-maude=/nonexistent".to_owned()
            } else {
                common::maude_arg().unwrap()
            })
            .arg("--prove")
            .arg("--processors=2")
            .arg("--maude-processes=2")
            .arg(common::fixture(fixture))
            .output()
            .unwrap();
        let stdout = String::from_utf8(output.stdout).unwrap();
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{backend}: {stdout}\n{stderr}");
        for verdict in expected {
            assert!(stdout.contains(verdict), "{stdout}");
        }
        outputs.push(stdout);
    }
    assert_parity(parity, &outputs[0], &outputs[1], fixture);
}

/// A unifier witness once reused the name of the lemma variable `x`, which is
/// in the constraint system but not in the XOR query, and proved-only then
/// reported the false lemma verified and the true one falsified.
#[test]
fn witnesses_stay_distinct_from_system_variables_outside_the_query() {
    // The XOR engine's witnesses are numbered differently in the trace.
    assert_fixture_parity(
        "native_witness_scope.spthy",
        &[
            "flip (all-traces): falsified - found trace (4 steps)",
            "sanity (exists-trace): verified (4 steps)",
        ],
        Parity::Summary,
    );
}

#[test]
fn native_pairing_proof_matches_maude() {
    assert_native_parity(
        "native_pairing.spthy",
        &["reachable (exists-trace): verified (2 steps)"],
    );
}

#[test]
fn joint_projection_variants_and_proof_match_maude() {
    assert_native_parity(
        "native_joint_projections.spthy",
        &["projected (exists-trace): verified (2 steps)"],
    );
}

#[test]
fn nested_user_rules_preserve_the_input_and_twice_rewritten_value() {
    assert_native_parity(
        "native_nested_rule_variants.spthy",
        &["nested_value (exists-trace): verified"],
    );
}

#[test]
fn cancellation_below_free_constructors_preserves_the_protocol_proof() {
    assert_native_parity(
        "native_free_variant_context.spthy",
        &["cancelled (exists-trace): verified (3 steps)"],
    );
}

#[test]
fn dh_exchange_commutes_the_two_secret_exponents_without_maude() {
    assert_native_parity(
        "native_dh_agreement.spthy",
        &[
            "completes (exists-trace): verified (2 steps)",
            "same_key (all-traces): verified (2 steps)",
        ],
    );
}

#[test]
fn bilinear_derivation_check_and_proof_match_maude() {
    assert_native_parity(
        "native_commutative.spthy",
        &["recorded (exists-trace): verified (2 steps)"],
    );
}

#[test]
fn native_multiset_proof_matches_maude() {
    assert_native_parity(
        "lean_unification.spthy",
        &[
            "reachable (exists-trace): verified (4 steps)",
            "conjunction_reachable (exists-trace): verified (4 steps)",
        ],
    );
}

#[test]
fn nested_ac_restriction_preserves_both_trace_verdicts() {
    assert_native_parity(
        "native_nested_ac_guard.spthy",
        &[
            "allowed (exists-trace): verified (2 steps)",
            "excluded (all-traces): verified (1 steps)",
        ],
    );
}

#[test]
fn native_declared_constructors_match_maude() {
    assert_native_parity(
        "native_constructors.spthy",
        &["reachable (exists-trace): verified"],
    );
}

#[test]
fn native_cancellation_proof_matches_maude() {
    assert_native_parity(
        "native_cancellation.spthy",
        &[
            "reachable (exists-trace): verified (3 steps)",
            "only_residual (all-traces): verified (3 steps)",
        ],
    );
}

#[test]
fn shared_offset_proof_matches_maude() {
    assert_native_parity(
        "native_shared_offset.spthy",
        &[
            "either_branch (exists-trace): verified (3 steps)",
            "reachable (exists-trace): verified (3 steps)",
            "shared_reachable (exists-trace): verified (3 steps)",
        ],
    );
}

fn assert_corpus_proof(example: &str, verdicts: &[&str]) {
    assert_corpus_parity(example, verdicts, Parity::Output);
}

fn run_corpus(example: &str, backend: &str, args: &[&str]) -> (String, String) {
    let example = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tamarin-prover/examples")
        .join(example);
    run_model(&example, backend, args)
}

fn run_model(example: &std::path::Path, backend: &str, args: &[&str]) -> (String, String) {
    run_model_with(example, backend, args, &[])
}

/// [`run_model`] with the variables `env` set.
fn run_model_with(
    example: &std::path::Path,
    backend: &str,
    args: &[&str],
    env: &[(&str, &str)],
) -> (String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
        .envs(env.iter().copied())
        .env_remove("TAM_RS_VARIANT_CHECK_WORK")
        .arg(format!("--algebra-backend={backend}"))
        .arg(if backend == "proved-only" {
            "--with-maude=/nonexistent".to_string()
        } else {
            common::maude_arg().unwrap()
        })
        .args(["--processors=1", "--maude-processes=1"])
        .args(args)
        .arg(example)
        .env("TAM_DBG_MAUDE_IO", "1")
        .env_remove("TAM_DBG_MAUDE_IO_FILTER")
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{stdout}\n{stderr}");
    (stdout, stderr)
}

/// On native, the unifications the Maude backend sends to Maude go to the
/// port of Maude's unification algorithm under Maude's ranks, and its reply
/// is decoded by that backend's code. On a theory whose only difference from
/// the Maude backend came from those unifications, native prints what the
/// Maude backend prints: one with exclusive or, one with bilinear pairing.
#[test]
fn native_prints_what_maude_prints_on_xor_and_bilinear_protocols() {
    if !common::maude_available() {
        return;
    }
    for (example, verdict) in [
        ("features/xor/CRxor.spthy", "alive (all-traces): verified"),
        (
            "ake/bilinear/Scott.spthy",
            "key_agreement_reachable (exists-trace): verified",
        ),
    ] {
        let (reference, _) = run_corpus(example, "maude", &["--prove"]);
        let (native, _) = run_corpus(example, "native", &["--prove"]);
        assert!(reference.contains(verdict), "{reference}");
        assert_parity(Parity::Output, &native, &reference, example);
    }
}

/// On proved-only, the family of unifiers native lists for a request (the
/// port of Maude's unification algorithm on the delayed equations, decoded
/// and composed by the Maude backend's code) is used where the contract
/// export `tamarin_theory_unify_check` accepts it as a complete set of
/// unifiers, and the proved unifier's family otherwise. On an xor protocol
/// whose proofs on proved-only differed from Maude's only by the order of
/// that unifier's family, proved-only prints what the Maude backend prints,
/// and the export accepts every family it is asked about. With
/// `TAM_RS_NATIVE_REFERENCE=unify` proved-only answers with the proved
/// unifier's family alone, as before, and its proof differs.
#[test]
fn proved_only_prints_what_maude_prints_on_xor_with_certified_unifiers() {
    if !common::maude_available() {
        return;
    }
    let example = "features/xor/CRxor.spthy";
    let (reference, _) = run_corpus(example, "maude", &["--prove"]);
    assert!(
        reference.contains("alive (all-traces): verified"),
        "{reference}"
    );
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tamarin-prover/examples")
        .join(example);
    let (stdout, stderr) = run_model_with(
        &path,
        "proved-only",
        &["--prove"],
        &[("TAM_ALGEBRA_STATS", "1"), ("TAM_RS_FACTORED_UNIFY", "0")],
    );
    assert_parity(Parity::Output, &stdout, &reference, example);
    // The default route lists these families from the proved generator and
    // asks the check about none; the check is exercised with it switched off.
    let (generated, _) = run_model_with(&path, "proved-only", &["--prove"], &[]);
    assert_parity(Parity::Output, &generated, &reference, example);
    let count = |key: &str| {
        stderr
            .lines()
            .filter_map(|line| line.strip_prefix("[UNIFY_CHECK] "))
            .flat_map(|line| line.split(' '))
            .filter_map(|cell| cell.split_once('='))
            .filter(|(name, _)| *name == key)
            .map(|(_, count)| count.parse::<u64>().unwrap())
            .sum::<u64>()
    };
    assert!(count("accepted") > 0, "{stderr}");
    assert_eq!(count("accepted"), count("checked"), "{stderr}");
    assert!(!stderr.contains("[UNIFY_CHECK] warning"), "{stderr}");
    let (alone, _) = run_model_with(
        &path,
        "proved-only",
        &["--prove"],
        &[("TAM_RS_NATIVE_REFERENCE", "unify")],
    );
    assert_ne!(comparable_proof(&alone), comparable_proof(&reference));
}

/// On native and proved-only, a `get variants` command the Maude backend
/// sends to Maude goes to the contract export of Maude's listings, whose
/// family is decoded by that backend's code and used without the certificate
/// checker. On a bilinear protocol whose rule variants both backends used to
/// list in another order and with other witnesses, each prints what the
/// Maude backend prints, every listing comes from the contract export, and
/// the checker sees none of them.
#[test]
fn native_and_proved_only_print_what_maude_prints_on_a_bilinear_protocol_with_many_variants() {
    if !common::maude_available() {
        return;
    }
    let example = "sp14/TAK1.spthy";
    let (reference, _) = run_corpus(example, "maude", &["--prove"]);
    assert!(
        reference.contains("Session_Key_Secrecy (all-traces): verified"),
        "{reference}"
    );
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tamarin-prover/examples")
        .join(example);
    for backend in ["native", "proved-only"] {
        let (stdout, stderr) = run_model_with(
            &path,
            backend,
            &["--prove"],
            &[("TAM_ALGEBRA_STATS", "1"), ("TAM_DBG_VARIANT_CHECK", "1")],
        );
        assert_parity(Parity::Output, &stdout, &reference, backend);
        let count = |key: &str| {
            stderr
                .lines()
                .filter_map(|line| line.strip_prefix("[ALGEBRA_STATS] "))
                .flat_map(|line| line.split(' '))
                .filter_map(|cell| cell.split_once('='))
                .filter(|(name, _)| *name == key)
                .map(|(_, count)| count.parse::<u64>().unwrap())
                .sum::<u64>()
        };
        assert!(count("maude_variants_proved") > 0, "{backend}: {stderr}");
        for key in [
            "maude_variants_proved_gave_up",
            "maude_variants_refused",
            "maude_variants_declined",
        ] {
            assert_eq!(count(key), 0, "{backend} {key}: {stderr}");
        }
        // The checker still sees the families of the free applications
        // (`fst(x)`, `snd(x)`) that each backend narrows itself, but no
        // rule's.
        assert!(
            !stderr
                .lines()
                .any(|line| line.starts_with("[variant check]") && line.contains("query LIST(")),
            "{backend}: {stderr}"
        );
    }
}

#[test]
fn dh_message_deduction_preserves_sources_and_the_full_proof_without_maude() {
    assert_corpus_proof(
        "thesis-benedikt/running-examples/DH_Message_Deduction.spthy",
        &["key_deducible (exists-trace): verified (5 steps)"],
    );
}

#[test]
fn received_dh_powers_preserve_sources_and_full_proofs_without_maude() {
    assert_corpus_proof(
        "cav13/DH_example.spthy",
        &[
            "Accept_Secret (all-traces): verified (9 steps)",
            "Accept_Secret_Counter (all-traces): falsified - found trace (7 steps)",
        ],
    );
    assert_corpus_parity(
        "csf12/SignedDH_PFS.spthy",
        &["Perfect_Forward_Secrecy (all-traces): verified (39 steps)"],
        Parity::Output,
    );
    assert_corpus_parity(
        "csf12/STS_MAC.spthy",
        &[
            "KI_Perfect_Forward_Secrecy_I (all-traces): falsified - found trace (12 steps)",
            "KI_Perfect_Forward_Secrecy_R (all-traces): falsified - found trace (13 steps)",
        ],
        Parity::Output,
    );
}

#[test]
fn naxos_joint_variants_preserve_sources_and_the_full_proof_without_maude() {
    for (example, verdict, parity) in [
        (
            "csf12/NAXOS_eCK.spthy",
            "eCK_key_secrecy (all-traces): verified (134 steps)",
            Parity::Output,
        ),
        (
            "ake/dh/NAXOS_eCK.spthy",
            "eCK_key_secrecy (all-traces): verified (136 steps)",
            Parity::Output,
        ),
        (
            "ake/dh/NAXOS_eCK_PFS.spthy",
            "eCK_PFS_key_secrecy (all-traces): falsified - found trace (15 steps)",
            Parity::Output,
        ),
    ] {
        assert_corpus_parity(example, &[verdict], parity);
    }
}

#[test]
fn received_base_towers_preserve_group_dh_rule_variants_without_maude() {
    if !common::maude_available() {
        return;
    }
    let example = "experiments/A-GDH2.spthy";
    let (reference, _) = run_corpus(example, "maude", &[]);
    let (actual, _) = run_corpus(example, "proved-only", &[]);
    assert!(reference.contains("variants (modulo AC)"));
    assert!(actual.contains("variants (modulo AC)"));
    assert_parity(Parity::Output, &actual, &reference, example);
}

/// `sp14/GDH.spthy` multiplies outside exponents in its rules, which the
/// port rejects before proof search, as upstream does since it rejects
/// products outside exponents in every rule fact. Both backends reject it
/// with the same output.
#[test]
fn group_dh_with_products_outside_exponents_is_rejected_alike() {
    if !common::maude_available() {
        return;
    }
    let example = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tamarin-prover/examples/sp14/GDH.spthy");
    let run = |backend: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
            .arg(format!("--algebra-backend={backend}"))
            .arg(if backend == "proved-only" {
                "--with-maude=/nonexistent".to_string()
            } else {
                common::maude_arg().unwrap()
            })
            .args(["--processors=1", "--maude-processes=1"])
            .arg(&example)
            .output()
            .unwrap();
        assert!(!output.status.success());
        let stdout = String::from_utf8(output.stdout).unwrap();
        assert!(
            stdout.contains("Unsupported multiplication outside exponents"),
            "{stdout}"
        );
        stdout
    };
    assert_eq!(run("proved-only"), run("maude"));
}

#[test]
fn shared_exponent_can_become_the_unit_before_or_after_multiplication() {
    assert_native_parity(
        "native_shared_exponent.spthy",
        &[
            "unit_before (exists-trace): verified (3 steps)",
            "cancels_after (exists-trace): verified (3 steps)",
        ],
    );
}

#[test]
fn flattening_a_received_tower_preserves_the_proof() {
    assert_fixture_parity(
        "native_positive_tower.spthy",
        &[
            "reachable (exists-trace): verified (3 steps)",
            "tower (all-traces): verified (2 steps)",
        ],
        Parity::Output,
    );
}

#[test]
fn uniform_power_towers_and_received_powers_preserve_um_three_pass_proofs() {
    assert_corpus_parity(
        "ake/dh/UM_three_pass_combined_fixed.spthy",
        &[
            "key_agreement_reachable (exists-trace): verified (14 steps)",
            "CK_secure_UM3 (all-traces): verified (482 steps)",
            "CK_secure (all-traces): verified (142 steps)",
        ],
        Parity::Output,
    );
}

#[test]
fn rigid_context_matches_preserve_um_one_pass_proofs() {
    assert_corpus_parity(
        "ake/dh/UM_one_pass_fix.spthy",
        &[
            "key_agreement_reachable (exists-trace): verified (10 steps)",
            "CK_secure (all-traces): verified (174 steps)",
        ],
        Parity::Output,
    );
}

#[test]
fn yubikey_multiset_preserves_sources_and_all_six_proofs_without_maude() {
    assert_corpus_parity(
        "csf26-ac/fast/Yubikey_multiset.spthy",
        &[
            "transitivity (all-traces): verified (2 steps)",
            "Login_reachable (exists-trace): verified (9 steps)",
            "slightly_weaker_invariant (all-traces): verified (146 steps)",
            "no_replay (all-traces): verified (8 steps)",
            "injective_correspondance (all-traces): verified (11 steps)",
            "Login_invalidates_smaller_counters (all-traces): verified (1 steps)",
        ],
        Parity::Output,
    );
}

/// Sources agree with Maude exactly and the proofs up to `parity`, and
/// proved-only sends no command to Maude.
fn assert_corpus_parity(example: &str, verdicts: &[&str], parity: Parity) {
    if !common::maude_available() {
        return;
    }
    let run = |backend: &str, action: &str| {
        let (stdout, stderr) = run_corpus(example, backend, &[action]);
        let commands = stderr
            .lines()
            .filter(|line| line.starts_with("[maude>]"))
            .count();
        (stdout, commands)
    };
    let (reference, baseline) = run("maude", "--precompute-only");
    assert!(reference.contains("Refined sources:"), "{reference}");
    assert!(baseline > 0);
    let (native, calls) = run("proved-only", "--precompute-only");
    assert_eq!(native, reference);
    assert_eq!(calls, 0);
    let (reference, _) = run("maude", "--prove");
    for &verdict in verdicts {
        assert!(reference.contains(verdict), "{reference}");
    }
    let (actual, calls) = run("proved-only", "--prove");
    assert_eq!(calls, 0, "proved-only proof sent a command to Maude");
    assert_parity(parity, &actual, &reference, example);
}

#[test]
fn fresh_xor_corpus_preserves_sources_and_complete_proof_trees() {
    for (example, verdict) in [
        (
            "features/xor/xor.spthy",
            "Secret (all-traces): falsified - found trace (4 steps)",
        ),
        (
            "features/xor/xorplusdh.spthy",
            "Secret (all-traces): falsified - found trace (4 steps)",
        ),
        (
            "features/xor/basicfunctionality/xor0.spthy",
            "crworks (exists-trace): verified (6 steps)",
        ),
        (
            "features/xor/basicfunctionality/xor1.spthy",
            "secrecybroken (all-traces): falsified - found trace (4 steps)",
        ),
        (
            "features/xor/basicfunctionality/xor2.spthy",
            "secrecybroken (all-traces): falsified - found trace (5 steps)",
        ),
        (
            "features/xor/basicfunctionality/xor3.spthy",
            "secrecybroken (all-traces): falsified - found trace (12 steps)",
        ),
        (
            "features/xor/basicfunctionality/xor-basic.spthy",
            "secrecybroken (all-traces): falsified - found trace (19 steps)",
        ),
        (
            "features/xor/basicfunctionality/xor4.spthy",
            "secrecybroken (all-traces): falsified - found trace (11 steps)",
        ),
        (
            "features/xor/basicfunctionality/xor5.spthy",
            "secrecybroken (all-traces): falsified - found trace (16 steps)",
        ),
    ] {
        assert_corpus_parity(example, &[verdict], Parity::Output);
    }
    assert_corpus_parity(
        "features/xor/basicfunctionality/testConstructor.spthy",
        &[
            "secret1 (all-traces): falsified - found trace (11 steps)",
            "secret2 (all-traces): falsified - found trace (10 steps)",
            "secret3 (all-traces): falsified - found trace (11 steps)",
        ],
        Parity::Output,
    );
}

#[test]
fn crxor_preserves_sources_and_all_three_proofs_without_maude() {
    assert_crxor_parity("features/xor/CRxor.spthy");
}

#[test]
fn declared_ac_crxor_preserves_sources_and_all_three_proofs_without_maude() {
    assert_crxor_parity("csf26-ac/fast/CRxor.spthy");
}

#[test]
fn ch07_preserves_sources_and_all_five_proof_trees_without_maude() {
    let example = "features/xor/CH07.spthy";
    let (sources, log) = run_corpus(example, "proved-only", &["--precompute-only"]);
    assert!(!log.contains("[maude>]"), "{log}");
    for kind in ["Raw", "Refined"] {
        assert!(
            sources.contains(&format!(
                "{kind} sources: 11 cases, deconstructions complete"
            )),
            "{sources}"
        );
    }
    if common::maude_available() {
        let (reference, _) = run_corpus(example, "maude", &["--precompute-only"]);
        assert_eq!(sources, reference);
    }
    let (proof, log) = run_corpus(example, "proved-only", &["--prove"]);
    assert!(!log.contains("[maude>]"), "{log}");
    if common::maude_available() {
        let (reference, _) = run_corpus(example, "maude", &["--prove"]);
        assert_parity(Parity::Output, &proof, &reference, example);
    }
    for verdict in [
        "recentalive_tag (all-traces): falsified - found trace (11 steps)",
        "recentalive_reader (all-traces): verified (23 steps)",
        "noninjectiveagreement_tag (all-traces): verified (19 steps)",
        "noninjectiveagreement_reader (all-traces): verified (15 steps)",
        "executable (exists-trace): verified (12 steps)",
    ] {
        assert!(proof.contains(verdict), "{proof}");
    }
}

fn assert_crxor_parity(example: &str) {
    let (sources, log) = run_corpus(example, "proved-only", &["--precompute-only"]);
    assert!(!log.contains("[maude>]"), "{log}");
    for expected in [
        "Raw sources: 7 cases, deconstructions complete",
        "Refined sources: 7 cases, deconstructions complete",
    ] {
        assert!(sources.contains(expected), "{sources}");
    }
    let (proof, log) = run_corpus(example, "proved-only", &["--prove"]);
    assert!(!log.contains("[maude>]"), "{log}");
    for verdict in [
        "alive (all-traces): verified (364 steps)",
        "recentalive_tag (all-traces): falsified - found trace (11 steps)",
        "executable (exists-trace): verified (10 steps)",
    ] {
        assert!(proof.contains(verdict), "{proof}");
    }
    if common::maude_available() {
        let (reference, _) = run_corpus(example, "maude", &["--precompute-only"]);
        assert_eq!(sources, reference);
        let (reference, _) = run_corpus(example, "maude", &["--prove"]);
        // The xor unifications of this theory are left to the AC engine.
        // The proved unifier lists their families in another order than
        // Maude and numbers their witnesses otherwise, but the check accepts
        // native's family, Maude's, wherever it differs, so the proofs are
        // Maude's.
        assert_parity(Parity::Output, &proof, &reference, example);
    }
}

#[test]
fn nslpk_xor_responder_preserves_sources_and_the_complete_reachability_proof() {
    if !common::maude_available() {
        return;
    }
    // Isolate the responder reachability lemma and its ten source cases.
    let corpus = include_str!("../../../tamarin-prover/examples/features/xor/NSLPK3xor.spthy");
    let (prefix, _) = corpus.split_once("\nrule I_2:").unwrap();
    let theory = format!(
        "{prefix}\nlemma responder_reachable:\n  exists-trace \"Ex ni m #i. IN_R_1_ni(ni,m) @ i\"\nend\n"
    );
    let path =
        std::env::temp_dir().join(format!("tamarin-nslpk-xor-r1-{}.spthy", std::process::id()));
    std::fs::write(&path, theory).unwrap();
    for (args, expected) in [
        (&[][..], "rule (modulo E) R_1:"),
        (&["--precompute-only"][..], "Refined sources: 10 cases"),
        (
            &["--prove"][..],
            "responder_reachable (exists-trace): verified (5 steps)",
        ),
    ] {
        let (reference, _) = run_model(&path, "maude", args);
        assert!(reference.contains(expected), "{reference}");
        let (actual, log) = run_model(&path, "proved-only", args);
        assert!(!log.contains("[maude>]"), "{log}");
        assert_eq!(comparable_proof(&actual), comparable_proof(&reference));
    }
    std::fs::remove_file(path).unwrap();
}

#[test]
fn nslpk_xor_preserves_sources_and_all_four_proofs_without_maude() {
    let example = "features/xor/NSLPK3xor.spthy";
    let (theory, log) = run_corpus(example, "proved-only", &[]);
    assert!(!log.contains("[maude>]"), "{log}");
    let (_, initiator) = theory.split_once("rule (modulo AC) I_2:").unwrap();
    let (initiator, rest) = initiator.split_once("*/").unwrap();
    assert!(rest.contains("rule (modulo E) R_2:"));
    let (_, variants) = initiator.split_once("variants (modulo AC)").unwrap();
    let numbers: Vec<usize> = variants
        .lines()
        .filter_map(|line| line.trim_start().split_once(". ")?.0.parse().ok())
        .collect();
    assert_eq!(numbers, (1..=7).collect::<Vec<_>>());
    let (sources, log) = run_corpus(example, "proved-only", &["--precompute-only"]);
    assert!(!log.contains("[maude>]"), "{log}");
    assert!(
        sources.contains("Refined sources: 11 cases, deconstructions complete"),
        "{sources}"
    );
    let (proof, log) = run_corpus(example, "proved-only", &["--prove"]);
    assert!(!log.contains("[maude>]"), "{log}");
    for verdict in [
        "types (all-traces): falsified - found trace (12 steps)",
        "nonce_secrecy (all-traces): falsified - found trace (11 steps)",
        "injective_agree (all-traces): falsified - found trace (13 steps)",
        "session_key_setup_possible (exists-trace): verified (6 steps)",
    ] {
        assert!(proof.contains(verdict), "{proof}");
    }
    if common::maude_available() {
        let (reference, _) = run_corpus(example, "maude", &["--precompute-only"]);
        assert_eq!(comparable_proof(&sources), comparable_proof(&reference));
        let (reference, _) = run_corpus(example, "maude", &["--prove"]);
        // The rule listing above the first lemma uses different variant witness names.
        let lemmas =
            |out: &str| comparable_proof(out.split_once("lemma types [sources]").unwrap().1);
        assert_eq!(lemmas(&proof), lemmas(&reference));
    }
}

#[test]
fn nslpk_preserves_sources_and_proof_without_maude_variant_calls() {
    assert_corpus_proof(
        "classic/NSLPK3.spthy",
        &["nonce_secrecy (all-traces): verified"],
    );
}

#[test]
fn tls_handshake_preserves_the_complete_sources_and_all_three_proofs() {
    assert_corpus_parity(
        "classic/TLS_Handshake.spthy",
        &["session_key_secrecy (all-traces): verified"],
        Parity::Output,
    );
}

#[test]
fn minimal_multiset_preserves_the_complete_proof_after_cancellation() {
    assert_corpus_proof(
        "features/multiset/minimal_multiset.spthy",
        &["Reachable (exists-trace): verified (4 steps)"],
    );
}

#[test]
fn number_subterms_preserves_the_probe_warning_and_all_eleven_proofs() {
    assert_corpus_proof(
        "features/multiset/NumberSubtermTests.spthy",
        &[
            "Reserved names",
            "Rule `InOut' contains facts with reserved names",
            "SnatChain (all-traces): verified (2 steps)",
            "SnegRecurse (all-traces): verified (2 steps)",
            "SnegACRecurse (all-traces): verified (2 steps)",
            "Sneg (all-traces): verified (2 steps)",
            "Sinvalid (all-traces): verified (2 steps)",
            "Schain (all-traces): verified (2 steps)",
            "SRecurse (all-traces): verified (2 steps)",
            "SACRecurse (all-traces): verified (2 steps)",
            "testEqual (all-traces): verified (2 steps)",
            "arityOneDeduction (all-traces): verified (2 steps)",
            "antiCharlie (all-traces): verified (2 steps)",
        ],
    );
}

#[test]
fn counter_preserves_all_four_proof_trees_without_maude() {
    assert_corpus_proof(
        "features/multiset/counter.spthy",
        &[
            "counters_linear_order (all-traces): verified (26 steps)",
            "counter_start (all-traces): verified (7 steps)",
            "counter_increases (all-traces): verified (5 steps)",
            "lesser_senc_secret (all-traces): verified (18 steps)",
        ],
    );
}

#[test]
fn user_rule_narrowing_requires_the_same_key_in_both_arguments() {
    assert_native_parity(
        "native_open_narrowing.spthy",
        &[
            "shared_key_branch (exists-trace): verified (3 steps)",
            "mismatched_keys (all-traces): verified (2 steps)",
        ],
    );
}

#[test]
fn bilinear_pairings_preserve_sources_and_all_four_protocol_verdicts() {
    for (model, first, second) in [
        (
            "ake/bilinear/Joux.spthy",
            "session_key_establish (exists-trace): verified (28 steps)",
            "Session_Key_Secrecy_PFS (all-traces): verified (22 steps)",
        ),
        (
            "ake/bilinear/Scott.spthy",
            "key_agreement_reachable (exists-trace): verified (10 steps)",
            "key_secrecy (all-traces): verified (452 steps)",
        ),
    ] {
        let (sources, log) = run_corpus(model, "proved-only", &["--precompute-only"]);
        assert!(!log.contains("[maude>]"), "{log}");
        for kind in ["Raw", "Refined"] {
            assert!(
                sources.contains(&format!(
                    "{kind} sources: 12 cases, deconstructions complete"
                )),
                "{sources}"
            );
        }
        let (proof, log) = run_corpus(model, "proved-only", &["--prove"]);
        assert!(!log.contains("[maude>]"), "{log}");
        assert!(proof.contains(first) && proof.contains(second), "{proof}");
        if common::maude_available() {
            let (oracle_sources, _) = run_corpus(model, "maude", &["--precompute-only"]);
            assert_eq!(sources, oracle_sources);
            let (oracle_proof, _) = run_corpus(model, "maude", &["--prove"]);
            assert!(
                oracle_proof.contains(first) && oracle_proof.contains(second),
                "{oracle_proof}"
            );
            // The same cases, numbered in the order of the proved unifier's arms.
            assert_parity(Parity::Summary, &proof, &oracle_proof, model);
        }
    }
}

/// Prove `fixture` on `backend` with one worker and return stdout and stderr.
fn prove_fixture(backend: &str, fixture: &str, extra: &[&str]) -> (String, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"));
    command
        .arg(if backend == "proved-only" {
            "--with-maude=/nonexistent".to_owned()
        } else {
            common::maude_arg().expect("Maude oracle")
        })
        .arg(format!("--algebra-backend={backend}"))
        .args(extra)
        .arg("--processors=1")
        .arg("--prove")
        .arg(common::fixture(fixture))
        .env_remove("TAM_ALGEBRA_STATS")
        .env_remove("TAM_MAUDE_CACHE_STATS")
        .env_remove("TAM_RS_NATIVE_REFERENCE")
        .env_remove("TAM_RS_VARIANT_CHECK_WORK");
    let output = command.output().expect("run prover");
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{stdout}\n{stderr}");
    (stdout, stderr)
}

/// The line a proved-only run prints when the Lean certifier did not accept
/// the theory's rewrite table. The wording is stable; scripts match on it.
const ASSUMED_CONVERGENT: &str = "note: the equational theory's convergence was not certified \
     by the proved checker; results assume the user-specified equations are convergent, \
     as Maude-based Tamarin also assumes";

fn assumed_convergent_lines(stderr: &str) -> Vec<&str> {
    stderr
        .lines()
        .filter(|line| line.contains("convergence was not certified"))
        .collect()
}

/// A proved-only run whose rewrite table the certifier did not accept says
/// so once per theory, on stderr, before the first lemma is attempted, and
/// leaves stdout alone. `--quiet` drops the line like every Rust-side
/// diagnostic.
#[test]
fn uncertified_user_equations_are_reported_as_assumed_convergent_once() {
    let fixture = "native_user_equations_pairing.spthy";
    let (stdout, stderr) = prove_fixture("proved-only", fixture, &[]);
    assert_eq!(
        assumed_convergent_lines(&stderr),
        [format!(
            "[Theory UserEquationsAndPairing] {ASSUMED_CONVERGENT}"
        )],
        "{stderr}"
    );
    let noted = stderr.find(ASSUMED_CONVERGENT).unwrap();
    let closed = stderr.find("Theory closed").expect("closed marker");
    assert!(noted < closed, "{stderr}");
    assert!(!stdout.contains("not certified"), "{stdout}");

    let (quiet_stdout, quiet_stderr) = prove_fixture("proved-only", fixture, &["--quiet"]);
    assert!(assumed_convergent_lines(&quiet_stderr).is_empty());
    assert_eq!(
        common::normalize_stdout(&stdout),
        common::normalize_stdout(&quiet_stdout)
    );
}

/// The built-in tables are certified outright, so a theory without user
/// equations never prints the line.
#[test]
fn certified_builtin_table_prints_no_assumed_convergent_line() {
    for fixture in ["native_dh_agreement.spthy", "lean_unification.spthy"] {
        let (_, stderr) = prove_fixture("proved-only", fixture, &[]);
        assert!(assumed_convergent_lines(&stderr).is_empty(), "{stderr}");
    }
}

/// Maude has no certifier and assumes convergence for every theory; it never
/// prints the line, and its stdout verdicts are those of the native run.
#[test]
fn maude_backend_never_prints_the_assumed_convergent_line() {
    if !common::maude_available() {
        return;
    }
    let fixture = "native_user_equations_pairing.spthy";
    let (maude_stdout, stderr) = prove_fixture("maude", fixture, &[]);
    assert!(assumed_convergent_lines(&stderr).is_empty(), "{stderr}");
    let (native_stdout, _) = prove_fixture("proved-only", fixture, &[]);
    let verdicts = |stdout: &str| -> Vec<String> {
        stdout
            .lines()
            .filter(|line| line.contains("(exists-trace):") || line.contains("(all-traces):"))
            .map(str::to_owned)
            .collect()
    };
    assert!(!verdicts(&maude_stdout).is_empty(), "{maude_stdout}");
    assert_eq!(verdicts(&maude_stdout), verdicts(&native_stdout));
}

/// The line native and proved-only print when the Lean refuter proved the
/// theory's rewrite table not convergent. The wording is stable; scripts
/// match on it.
const REFUTED_CONVERGENCE: &str = "warning: the user-specified equations are proved not \
     convergent modulo AC: some term rewrites to two irreducible terms that differ modulo AC, \
     so results rest on which rewrites the backend applies, not on the equations alone";

fn refuted_convergence_lines(stderr: &str) -> Vec<&str> {
    stderr
        .lines()
        .filter(|line| line.contains("proved not convergent"))
        .collect()
}

/// `[ALGEBRA_PROVENANCE] rewrite table: …` of a `TAM_ALGEBRA_STATS` run,
/// one per session, without the refuter's time.
fn rewrite_table_lines(backend: &str, fixture: &str) -> Vec<String> {
    let mut command = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"));
    command
        .arg(if backend == "proved-only" {
            "--with-maude=/nonexistent".to_owned()
        } else {
            common::maude_arg().expect("Maude oracle")
        })
        .arg(format!("--algebra-backend={backend}"))
        .arg("--processors=1")
        .arg("--prove")
        .arg(common::fixture(fixture))
        .env("TAM_ALGEBRA_STATS", "1")
        .env_remove("TAM_RS_NATIVE_REFERENCE")
        .env_remove("TAM_RS_VARIANT_CHECK_WORK");
    let output = command.output().expect("run prover");
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{stderr}");
    stderr
        .lines()
        .filter_map(|line| line.strip_prefix("[ALGEBRA_PROVENANCE] rewrite table: "))
        .map(|rest| rest.split(" ms_refute=").next().unwrap().to_owned())
        .collect()
}

/// The lines of [`rewrite_table_lines`] that are not `certified`: the
/// theory's own table, and none of a session on the builtin rules alone.
fn uncertified(lines: Vec<String>) -> Vec<String> {
    lines
        .into_iter()
        .filter(|line| line != "certified")
        .collect()
}

/// The backends that run in process, each with Maude present for native.
fn in_process_backends() -> Vec<&'static str> {
    if common::maude_available() {
        vec!["native", "proved-only"]
    } else {
        vec!["proved-only"]
    }
}

/// `unionUD(add(x, y)) = x` with `add` AC is not convergent: its left side
/// matches `unionUD(add(a, b))` in two ways. Native and proved-only, which
/// ask the refuter once the certifier refused the table at every depth,
/// print one warning line on stderr after the note, and leave stdout alone:
/// it is the stdout of the `--quiet` run, which prints neither line, and its
/// verdicts are Maude's. The stats line records the verdict.
#[test]
fn refuted_user_equations_are_reported_on_both_in_process_backends() {
    let fixture = "native_refuted_union.spthy";
    let mut verdicts = Vec::new();
    for backend in in_process_backends() {
        let (stdout, stderr) = prove_fixture(backend, fixture, &[]);
        assert_eq!(
            refuted_convergence_lines(&stderr),
            [format!("[Theory RefutedUnion] {REFUTED_CONVERGENCE}")],
            "{backend}: {stderr}"
        );
        let noted = stderr.find(ASSUMED_CONVERGENT).expect("note");
        let warned = stderr.find(REFUTED_CONVERGENCE).unwrap();
        let closed = stderr.find("Theory closed").expect("closed marker");
        assert!(noted < warned && warned < closed, "{backend}: {stderr}");
        assert!(
            !stdout.contains("proved not convergent") && !stdout.contains("not certified"),
            "{backend}: {stdout}"
        );

        let (quiet_stdout, quiet_stderr) = prove_fixture(backend, fixture, &["--quiet"]);
        assert!(
            refuted_convergence_lines(&quiet_stderr).is_empty(),
            "{quiet_stderr}"
        );
        assert_eq!(
            common::normalize_stdout(&stdout),
            common::normalize_stdout(&quiet_stdout),
            "{backend}"
        );
        assert_eq!(
            uncertified(rewrite_table_lines(backend, fixture)),
            ["uncertified refuted=true"],
            "{backend}"
        );
        verdicts.push(
            stdout
                .lines()
                .filter(|line| line.contains("(exists-trace):") || line.contains("(all-traces):"))
                .map(str::to_owned)
                .collect::<Vec<_>>(),
        );
    }
    assert!(!verdicts[0].is_empty());
    if common::maude_available() {
        let (maude_stdout, maude_stderr) = prove_fixture("maude", fixture, &[]);
        assert!(
            refuted_convergence_lines(&maude_stderr).is_empty(),
            "{maude_stderr}"
        );
        let maude: Vec<String> = maude_stdout
            .lines()
            .filter(|line| line.contains("(exists-trace):") || line.contains("(all-traces):"))
            .map(str::to_owned)
            .collect();
        for verdict in &verdicts {
            assert_eq!(verdict, &maude);
        }
    }
}

/// The refuter finds nothing on a convergent table, so a theory whose
/// equations the certifier refused but which are convergent prints the note
/// alone, and a certified table, on which the refuter is not asked, prints
/// neither line.
#[test]
fn convergent_and_certified_tables_print_no_refutation_warning() {
    for backend in in_process_backends() {
        let (_, stderr) = prove_fixture(backend, "native_user_equations_pairing.spthy", &[]);
        assert!(
            refuted_convergence_lines(&stderr).is_empty(),
            "{backend}: {stderr}"
        );
        assert_eq!(
            assumed_convergent_lines(&stderr).len(),
            1,
            "{backend}: {stderr}"
        );
        assert_eq!(
            uncertified(rewrite_table_lines(
                backend,
                "native_user_equations_pairing.spthy"
            )),
            ["uncertified refuted=false"],
            "{backend}"
        );
        for fixture in ["native_dh_agreement.spthy", "lean_unification.spthy"] {
            let (_, stderr) = prove_fixture(backend, fixture, &[]);
            assert!(
                refuted_convergence_lines(&stderr).is_empty(),
                "{backend}: {stderr}"
            );
            assert!(
                assumed_convergent_lines(&stderr).is_empty(),
                "{backend}: {stderr}"
            );
        }
        // One line per session of the run: every table is certified.
        let tables = rewrite_table_lines(backend, "native_dh_agreement.spthy");
        assert!(!tables.is_empty(), "{backend}");
        assert!(
            tables.iter().all(|t| t == "certified"),
            "{backend}: {tables:?}"
        );
    }
}

/// The wellformedness block of a load-only run on `backend`.
fn wellformedness_block(fixture: &str, backend: &str) -> String {
    let (stdout, _) = run_model(&common::fixture(fixture), backend, &[]);
    let start = stdout
        .find("/*\nWARNING: the following wellformedness checks failed!")
        .or_else(|| stdout.find("/* All wellformedness checks were successful. */"))
        .unwrap_or_else(|| panic!("no wellformedness block: {stdout}"));
    let end = start + stdout[start..].find("*/").unwrap() + 2;
    stdout[start..end].to_owned()
}

/// The AC coherence check asks the algebra backend to match and normalize.
/// Native and proved-only ask the Lean exports instead of Maude and print
/// the warning that the Maude backend prints: on the marker theory, whose
/// bare `merge(red, red) = red` does not apply inside a larger product, the
/// oracle's warning naming the extension; with that extension written out,
/// none. On the marker theory the contract export of Maude's listings gives
/// up (not AC-coherent), so native and proved-only stop before the report
/// reaches stdout, and print the same warning on stderr before the error.
#[test]
fn every_backend_prints_the_same_ac_coherence_warning() {
    if !common::maude_available() {
        return;
    }
    let extension = "\n    (red merge red) = red\n    \
                     extension: (r merge red merge red) = (r merge red)\n*/";
    for (fixture, warns) in [
        ("native_ac_marker_trace.spthy", true),
        ("native_ac_coherent_extension.spthy", false),
    ] {
        let reference = wellformedness_block(fixture, "maude");
        assert_eq!(
            reference.contains("AC Coherence Warning"),
            warns,
            "{reference}"
        );
        if warns {
            assert!(reference.ends_with(extension), "{reference}");
        }
        for backend in ["native", "proved-only"] {
            if !warns {
                assert_eq!(
                    wellformedness_block(fixture, backend),
                    reference,
                    "{fixture} on {backend}"
                );
                continue;
            }
            let output = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
                .env_remove("TAM_RS_VARIANT_CHECK_WORK")
                .arg(format!("--algebra-backend={backend}"))
                .arg("--with-maude=/nonexistent")
                .arg("--processors=1")
                .arg(common::fixture(fixture))
                .output()
                .unwrap();
            let stderr = String::from_utf8(output.stderr).unwrap();
            assert!(!output.status.success(), "{fixture} on {backend}: {stderr}");
            let warning = reference
                .find("AC Coherence Warning")
                .map(|at| reference[at..].trim_end_matches("*/").trim_end())
                .unwrap();
            let printed = stderr
                .find(warning)
                .unwrap_or_else(|| panic!("{fixture} on {backend}: {warning}\n{stderr}"));
            let error = stderr.find("error:").unwrap();
            assert!(printed < error, "{fixture} on {backend}: {stderr}");
            assert!(
                stderr[error..].contains("the equations are not AC-coherent"),
                "{fixture} on {backend}: {stderr}"
            );
        }
    }
}

/// Idempotence over AC with its coherence extension: the certifier does not
/// accept the table, so the contract export of Maude's listings lists its
/// variants under the theory author's premise (Maude's five variants of
/// `merge(x, y)`), and proved-only takes that listing once the checker
/// accepted it. The
/// No Deconstruction Chain check does not end on this theory on any backend
/// (nor in Haskell Tamarin), hence `--no-ndc`.
#[test]
fn ac_idempotence_variants_prove_what_maude_proves() {
    if !common::maude_available() {
        return;
    }
    let prove = |backend: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
            .arg(format!("--algebra-backend={backend}"))
            .arg(if backend == "proved-only" {
                "--with-maude=/nonexistent".to_owned()
            } else {
                common::maude_arg().unwrap()
            })
            .args([
                "--no-ndc",
                "--prove",
                "--processors=2",
                "--maude-processes=2",
            ])
            .arg(common::fixture("native_ac_idempotence.spthy"))
            .output()
            .unwrap();
        let stdout = String::from_utf8(output.stdout).unwrap();
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{backend}: {stdout}\n{stderr}");
        assert!(
            stdout.contains("joined (exists-trace): verified (3 steps)"),
            "{backend}: {stdout}"
        );
        stdout
    };
    let reference = prove("maude");
    assert_parity(Parity::Output, &prove("native"), &reference, "native");
    // The proof's AC unification renames one witness.
    assert_parity(
        Parity::Summary,
        &prove("proved-only"),
        &reference,
        "proved-only",
    );
}
