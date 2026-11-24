// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! End-to-end tests for the `tamarin-prover` CLI library.
//!
//! These tests stand up the whole pipeline — parser → elaborator → solver —
//! IN-PROCESS through the `parse_args` / `run` entry points the binary uses,
//! except where only a spawned process can show the stream split or the exit
//! code.  The maude-backed ones skip only when `TAM_ALLOW_NO_MAUDE=1` says a
//! machine deliberately has no Maude; anywhere else an unresolvable maude
//! fails the run (see `common`'s resolution ladder), because a suite that
//! greens identically with and without Maude proves nothing.

mod common;

use common::{fixture, maude_arg, maude_available, normalize_stdout, run_binary};
use std::path::{Path, PathBuf};
use tamarin_prover::run::RunError;
use tamarin_prover::{parse_args, run};

fn args_from(args: &[&str]) -> tamarin_prover::Args {
    parse_args(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>()).expect("parse")
}

#[test]
fn saved_unfinishable_requires_exhausted_proof_methods() {
    if !maude_available() {
        return;
    }
    let source = r#"theory ExhaustedReplay begin
        rule A: [] --[A()]-> []
        lemma exhausted: "Ex x. x='a' & x='b'"
        by UNFINISHABLE
        lemma simplifiable: "All x. x='a' ==> x='a'"
        by UNFINISHABLE
        lemma inductive: exists-trace "All #i. A()@i ==> F"
        by UNFINISHABLE
        end"#;
    let (code, output, error) = common::run_raw(
        "tamarin_exhausted_replay",
        "saved",
        source,
        &["--quit-on-warning"],
    );
    assert_eq!(code, 0, "{error}");
    assert!(
        output.contains("exhausted (all-traces): analysis cannot be finished"),
        "{output}"
    );
    assert!(
        output.contains("simplifiable (all-traces): analysis incomplete"),
        "{output}"
    );
    assert!(
        output.contains("inductive (exists-trace): analysis incomplete"),
        "{output}"
    );
    assert_eq!(
        output.matches("invalid proof step encountered").count(),
        2,
        "{output}"
    );
}

/// Run the CLI in-process on `extra`, with `--with-maude` for the maude the
/// harness resolved threaded ahead of it, and return the exit code.
fn run_cli(extra: &[&str]) -> i32 {
    let maude = maude_arg();
    let mut argv: Vec<&str> = maude.as_deref().into_iter().collect();
    argv.extend_from_slice(extra);
    run(&args_from(&argv)).expect("run")
}

fn run_error(extra: &[&str]) -> RunError {
    let maude = maude_arg();
    let mut argv: Vec<&str> = maude.as_deref().into_iter().collect();
    argv.extend_from_slice(extra);
    run(&args_from(&argv)).expect_err("run should fail")
}

#[test]
fn unsupported_products_report_on_stdout_and_abort_on_stderr() {
    if !maude_available() {
        return;
    }
    let theory = fixture("unsupported_products.spthy");
    let topic = "Unsupported multiplication outside exponents";
    let expected = format!(
        "\nERROR: unsupported rule semantics in {}:\n\n{topic}\n{}\n\n  \
         Rule ActionProduct has products outside exponents: (x*y)\n  \n  \
         Rule ConclusionProduct has products outside exponents: (x*y)\n\n",
        theory.display(),
        "=".repeat(topic.len())
    );
    for flags in [
        vec!["--prove"],
        vec!["--prove", "--quit-on-warning"],
        vec!["--precompute-only"],
    ] {
        let (code, stdout, stderr) = run_binary(&flags, &[&theory]);
        assert_eq!(code, 1, "{flags:?}: {stderr}");
        assert_eq!(stdout, expected, "{flags:?}");
        assert!(stderr.ends_with("Unsupported rule semantics - aborting before proof search.\n"));
        assert!(!stderr.contains("error:"), "{stderr}");
        assert!(!stderr.contains("Theory closed"), "{stderr}");
        assert!(!stderr.contains("Derivation checks started"), "{stderr}");
    }

    // Translate-only mode deliberately warns rather than rejecting the input.
    let (code, stdout, stderr) = run_binary(&["--output-module=msr"], &[&theory]);
    assert_eq!(code, 0, "{stderr}");
    assert!(stdout.contains("theory UnsupportedProducts"), "{stdout}");
    assert!(stdout.contains(topic), "{stdout}");
    assert!(!stdout.contains("ERROR:"), "{stdout}");
}

#[test]
fn upstream_gdh_rejects_unsupported_products_before_proving() {
    if !maude_available() {
        return;
    }
    // Rejected inputs have focused CLI coverage and full-gate coverage;
    // the fast reference contains only successful prover invocations.
    let theory =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tamarin-prover/examples/sp14/GDH.spthy");
    let (code, stdout, stderr) = run_binary(&["--prove"], &[&theory]);
    let topic = "Unsupported multiplication outside exponents";
    assert_eq!(code, 1, "{stderr}");
    assert_eq!(
        stdout,
        format!(
            "\nERROR: unsupported rule semantics in {}:\n\n{topic}\n{}\n\n  \
             Rule RecvOthers has products outside exponents: (~esk*y)\n  \n  \
             Rule RecvRoundkey has products outside exponents: (~esk*y)\n\n",
            theory.display(),
            "=".repeat(topic.len()),
        ),
    );
    assert!(stderr.ends_with("Unsupported rule semantics - aborting before proof search.\n"));
    assert!(!stderr.contains("Theory closed"), "{stderr}");
    assert!(!stdout.contains("summary of summaries:"), "{stdout}");
}

#[test]
fn prove_chain_writes_output_with_verified_summary() {
    if !maude_available() {
        eprintln!("skipping: maude not on path");
        return;
    }

    let in_path = fixture("single_recv.spthy");
    let out_dir = std::env::temp_dir().join("tamarin_prover_e2e");
    std::fs::create_dir_all(&out_dir).expect("mkdir out_dir");
    let out_path = out_dir.join("single_recv_out.spthy");

    // `-o`/`--output` is a cmdargs `flagOpt` (Batch.hs): its value is
    // OPTIONAL and must be ATTACHED — `-o FILE` (space-separated) leaves the
    // flag empty and treats FILE as a positional input (verified vs the HS
    // binary). So pass it inline via `--output=FILE`.
    let output_arg = format!("--output={}", out_path.to_str().unwrap());
    let code = run_cli(&[
        "--prove=chain",
        &output_arg,
        "--quiet",
        in_path.to_str().unwrap(),
    ]);
    assert_eq!(code, 0, "expected exit code 0, got {code}");

    // The proven theory is written to the output file with the chain
    // lemma's proof inline.  HS-faithful: the `summary of summaries`
    // verdict block (verified/analyzed/...) goes to STDOUT, not the `-o`
    // file.  `chain` is an exists-trace lemma satisfied by the example, so
    // its proof ends in `SOLVED // trace found` + `qed` (verified
    // byte-identical to the Haskell binary's output file for this fixture).
    let body = std::fs::read_to_string(&out_path).expect("output written");
    assert!(
        body.contains("theory SingleRecv"),
        "output should contain original theory; got:\n{}",
        body
    );
    assert!(
        body.contains("lemma chain")
            && body.contains("SOLVED // trace found")
            && body.contains("qed"),
        "output file should contain the completed chain proof; got:\n{}",
        body
    );
    // HS writes `renderDoc d` VERBATIM to the `-o` file (`writeFileWithDirs`,
    // Batch.hs); only the stdout arm goes through `putStrLn` (Batch.hs).
    // The file therefore ends with the bytes `end` — no trailing newline
    // (oracle-verified on this fixture and on the `-m` translate captures).
    assert!(
        body.ends_with("end"),
        "-o file must end with `end`, no trailing newline; got tail: {:?}",
        &body[body.len().saturating_sub(8)..]
    );
}

/// A stored proof whose chain steps name node variables with the same root
/// names (`(#vr.6, 0) ~~> (#vk.1, 0)` while another `#vr…`/`#vk…` chain goal is
/// open) replays in full: the checker binds a stored goal by structural
/// equality with an open one, full node variables included, as HS's
/// `M.member` does.  A checker that matched chain goals on the root names
/// bound the wrong goal, and this proof checked as `analysis incomplete`
/// with 64 steps `/* unannotated */`.
#[test]
fn stored_chain_steps_replay_by_full_node_variables() {
    if !maude_available() {
        eprintln!("skipping: maude not on path");
        return;
    }

    let in_path = fixture("replay_chain_goal_identity.spthy");
    let out_dir = std::env::temp_dir().join("tamarin_prover_e2e_replay_chain");
    std::fs::create_dir_all(&out_dir).expect("mkdir out_dir");
    let out_path = out_dir.join("replay_chain_goal_identity_out.spthy");
    let output_arg = format!("--output={}", out_path.to_str().unwrap());

    let (code, stdout, stderr) = run_binary(&[&output_arg], &[&in_path]);
    assert_eq!(
        code, 0,
        "expected exit code 0, got {code}; stderr:\n{stderr}"
    );
    assert!(
        stdout.contains("recentalive_tag (all-traces): verified"),
        "the stored proof must check as verified; got:\n{stdout}"
    );
    let body = std::fs::read_to_string(&out_path).expect("output written");
    assert!(
        !body.contains("unannotated") && !body.contains("sorry"),
        "every stored step must replay; got:\n{body}"
    );
}

#[test]
fn prove_lemma_filter_excludes_other_lemmas() {
    if !maude_available() {
        eprintln!("skipping: maude not on path");
        return;
    }

    let in_path = fixture("single_recv.spthy");
    let out_dir = std::env::temp_dir().join("tamarin_prover_e2e_filter");
    std::fs::create_dir_all(&out_dir).expect("mkdir out_dir");
    let out_path = out_dir.join("single_recv_filter.spthy");

    // Filter to a lemma that doesn't exist — every lemma is filtered
    // out and we still write an output.
    // flagOpt: attach the output value (`--output=FILE`); a space-separated
    // `-o FILE` would treat FILE as a positional input (HS Batch.hs).
    let output_arg = format!("--output={}", out_path.to_str().unwrap());
    let code = run_cli(&[
        "--prove=nonexistent",
        &output_arg,
        "--quiet",
        in_path.to_str().unwrap(),
    ]);
    assert_eq!(code, 0);
    let body = std::fs::read_to_string(&out_path).expect("output written");
    // The filter excludes every lemma, so `chain` is left unproven in the
    // output file — HS writes it back as `by sorry` (the filtered / `not
    // analyzed` status appears in the stdout summary, not the `-o` file;
    // verified against the Haskell binary for this fixture).
    assert!(
        body.contains("lemma chain") && body.contains("by sorry"),
        "filtered-out lemma should remain `by sorry` in the output; got:\n{}",
        body
    );
}

#[test]
fn missing_oracle_fails_without_emitting_the_failed_theory() {
    if !maude_available() {
        eprintln!("skipping: maude not on path");
        return;
    }

    let theory = fixture("oracle_missing.spthy");
    let (code, stdout, stderr) = run_binary(&["--prove=test"], &[&theory]);
    assert_eq!(code, 1, "missing oracle must be a handled batch failure");
    assert!(stdout.is_empty(), "failed proof leaked stdout:\n{stdout}");
    assert!(
        stderr.contains("oracle exec error:"),
        "failure should identify the oracle:\n{stderr}"
    );
}

#[test]
fn precompute_guarded_failures_use_the_ghc_exception_boundary() {
    if !maude_available() {
        eprintln!("skipping: maude not on path");
        return;
    }

    for fixture_name in ["guarded_restriction.spthy", "guarded_source.spthy"] {
        let theory = fixture(fixture_name);
        let (code, stdout, stderr) = run_binary(&["--precompute-only"], &[&theory]);
        assert_eq!(code, 1, "{fixture_name} must be a handled batch failure");
        assert!(stdout.is_empty(), "{fixture_name} leaked stdout:\n{stdout}");
        assert!(
            stderr.contains("tamarin-prover: unguarded variable")
                && !stderr.contains("error: guarded conversion:"),
            "wrong error boundary for {fixture_name}:\n{stderr}"
        );
    }
}

/// HS loads every file before it renders any `--precompute-only` doc, and
/// renders them in order, so a file that fails to close stops the output
/// after the earlier files' docs, and after every file's load markers.
#[test]
fn precompute_renders_each_file_before_a_later_file_fails() {
    if !maude_available() {
        eprintln!("skipping: maude not on path");
        return;
    }

    let valid = fixture("single_recv.spthy");
    let failing = fixture("guarded_restriction.spthy");
    for (inputs, docs) in [
        ([valid.as_path(), failing.as_path()], 1),
        ([failing.as_path(), valid.as_path()], 0),
    ] {
        let (code, stdout, stderr) = run_binary(&["--precompute-only"], &inputs);
        assert_eq!(code, 1, "{inputs:?}");
        assert_eq!(
            stdout.matches("Multiset rewriting rules:").count(),
            docs,
            "{inputs:?}:\n{stdout}"
        );
        let failure = stderr
            .find("unguarded variable")
            .expect("the guard failure");
        for theory in ["SingleRecv", "GuardedRestriction"] {
            let closed = stderr
                .find(&format!("[Theory {theory}] Theory closed"))
                .unwrap_or_else(|| panic!("{theory} was not loaded:\n{stderr}"));
            assert!(closed < failure, "{inputs:?}:\n{stderr}");
        }
    }
}

#[test]
fn auto_sources_does_not_use_existential_source_lemmas_as_assumptions() {
    if !maude_available() {
        return;
    }
    let theory = fixture("guarded_existential_source.spthy");
    let (code, stdout, stderr) = run_binary(&["--auto-sources"], &[&theory]);
    assert_eq!(
        code, 0,
        "existential source annotation must not abort loading: {stderr}"
    );
    assert!(
        stdout.contains("typing"),
        "loaded theory was not rendered: {stdout}"
    );
}

#[test]
fn stored_terminal_replay_emits_a_state_for_each_node() {
    if !maude_available() {
        eprintln!("skipping: maude not on path");
        return;
    }

    let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_tamarin-rs"));
    if let Some(maude) = maude_arg() {
        cmd.arg(maude);
    }
    let output = cmd
        .env("TAM_RS_TRACE_STATE", "1")
        .arg(fixture("terminal_replay.spthy"))
        .output()
        .expect("spawn tamarin-rs");
    assert!(output.status.success());
    let stderr = String::from_utf8(output.stderr).expect("utf-8 stderr");
    let (_, replay_trace) = stderr
        .split_once("[Theory TerminalReplay] Theory closed\n")
        .expect("closed marker before replay trace");
    let states: Vec<_> = replay_trace
        .lines()
        .filter(|line| line.starts_with("[STATE]"))
        .collect();
    assert_eq!(states.len(), 2, "{stderr}");
    assert_ne!(states[0], states[1], "replay emitted the same state twice");
    assert!(
        states[0].contains("nodes=[]"),
        "unexpected root state: {stderr}"
    );
    assert!(
        states[1].contains("nodes=[A,Fresh]"),
        "unexpected child state: {stderr}"
    );
}

#[test]
fn library_returns_batch_failures_instead_of_exiting() {
    if !maude_available() {
        eprintln!("skipping: maude not on path");
        return;
    }

    for (fixture_name, lemma, expected) in [
        ("oracle_missing.spthy", "test", "oracle exec error:"),
        ("guarded_lemma.spthy", "bad", "unguarded variable"),
        ("guarded_restriction.spthy", "ok", "unguarded variable"),
    ] {
        let theory = fixture(fixture_name);
        let error = run_error(&[
            &format!("--prove={lemma}"),
            theory.to_str().expect("fixture path"),
        ]);
        assert!(
            matches!(error, RunError::GhcException(ref message) if message.contains(expected)),
            "unexpected error for {fixture_name}: {error:?}"
        );
    }

    for fixture_name in ["guarded_restriction.spthy", "guarded_source.spthy"] {
        let theory = fixture(fixture_name);
        let error = run_error(&["--precompute-only", theory.to_str().expect("fixture path")]);
        assert!(
            matches!(error, RunError::GhcException(ref message) if message.starts_with("unguarded variable")),
            "unexpected precompute error for {fixture_name}: {error:?}"
        );
    }

    let theory = fixture("single_recv.spthy");
    let error = run_error(&[
        "--prove=chain",
        "--heuristic=z",
        theory.to_str().expect("fixture path"),
    ]);
    assert!(
        matches!(error, RunError::Regular(ref message) if message.contains("unknown goal ranking")),
        "unexpected heuristic error: {error:?}"
    );
}

#[test]
fn parse_only_pretty_prints_open_theory_to_stdout() {
    // Oracle-pinned `--parse-only` behavior (HS Batch.hs): the parsed
    // OPEN theory is pretty-printed (`prettyOpenTheory`) to STDOUT — always,
    // even with `--output=FILE`, which the parseOnly branch never consults
    // (verified: the HS binary writes no file and prints the doc) — and
    // `loadTheory`'s `[Theory X] Theory loaded` traceM (TheoryLoader.hs)
    // lands on stderr.  Needs no Maude.  Bytes captured from the pinned
    // v1.13.0 oracle on tests/fixtures/single_recv.spthy.
    let in_path = fixture("single_recv.spthy");
    let out_dir = std::env::temp_dir().join("tamarin_prover_parseonly");
    std::fs::create_dir_all(&out_dir).expect("mkdir out_dir");
    let out_path = out_dir.join("parse_only.spthy");
    let _ = std::fs::remove_file(&out_path);
    let output_arg = format!("--output={}", out_path.to_str().unwrap());
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
        .args(["--parse-only", &output_arg, in_path.to_str().unwrap()])
        .output()
        .expect("spawn tamarin-rs");
    assert_eq!(out.status.code(), Some(0));
    // `-o` is ignored under `--parse-only` (oracle-verified).
    assert!(
        !out_path.exists(),
        "--parse-only must not write the --output file"
    );
    let expected_stdout = "\
theory SingleRecv

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

rule (modulo E) Send:
   [ Fr( ~k ) ] --[ S( ~k ) ]-> [ Out( ~k ) ]

rule (modulo E) Recv:
   [ In( x ) ] --[ R( x ) ]-> [ ]

lemma chain:
  exists-trace \"\u{2203} k #i #j. (S( k ) @ #i) \u{2227} (R( k ) @ #j)\"
/*
guarded formula characterizing all satisfying traces:
\"\u{2203} k #i #j. (S( k ) @ #i) \u{2227} (R( k ) @ #j)\"
*/
by sorry

end
";
    assert_eq!(String::from_utf8_lossy(&out.stdout), expected_stdout);
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        "[Theory SingleRecv] Theory loaded\n"
    );
}

#[test]
fn output_dir_writes_basename_underscore_analyzed() {
    if !maude_available() {
        eprintln!("skipping: maude not on path");
        return;
    }
    let in_path = fixture("single_recv.spthy");
    let out_dir = std::env::temp_dir().join("tamarin_prover_outdir");
    let _ = std::fs::remove_dir_all(&out_dir); // clean prior runs
    std::fs::create_dir_all(&out_dir).expect("mkdir out_dir");
    // `-O`/`--Output` is a cmdargs `flagOpt` (Batch.hs): its value is
    // OPTIONAL and must be ATTACHED — `-O DIR` (space-separated) leaves the
    // flag at its default and treats DIR as a positional input file (verified
    // against the HS binary). So the value must be inline via `--Output=DIR`.
    //
    // No `--parse-only` here: the HS parseOnly branch (Batch.hs) never
    // consults `writeOutput`, so it writes NO files (oracle-verified) — the
    // `-O` naming can only be exercised on the (maude-needing) close path.
    // No `--prove` either, so no lemma is actually proven — this stays fast.
    let output_arg = format!("--Output={}", out_dir.to_str().unwrap());
    let code = run_cli(&[&output_arg, in_path.to_str().unwrap()]);
    assert_eq!(code, 0);
    // The expected output is <out_dir>/single_recv_analyzed.spthy, and it
    // holds the theory itself.  An empty `create()` also satisfies
    // `exists()`, so this test reads the content.  `-O` shares the
    // `writeFileWithDirs` writer of `-o` (Batch.hs).  The document is
    // therefore written without any change.  It opens on `theory SingleRecv`
    // and ends on the bytes `end`, with no trailing newline.
    let expected = out_dir.join("single_recv_analyzed.spthy");
    let body = std::fs::read_to_string(&expected)
        .unwrap_or_else(|e| panic!("expected output file at {expected:?}: {e}"));
    assert!(body.starts_with("theory SingleRecv\n"), "{body}");
    assert!(
        body.ends_with("\nend"),
        "-O file must end with `end`, no trailing newline; got tail: {:?}",
        &body[body.len().saturating_sub(8)..]
    );
}

#[test]
fn unreadable_input_file_prints_ghc_iox_shape() {
    // HS never guards the theory read: `openFile` throws an IOException that
    // escapes to GHC's runtime, which prints `tamarin-prover: <path>:
    // openFile: <reason>` on stderr and exits 1.  Oracle-pinned for a missing
    // path and a directory path; `--parse-only` keeps Maude out of the run
    // (the oracle emits the same error there, minus the banner).
    for (path, reason) in [
        (
            "/nonexistent/no_such_file.spthy".to_string(),
            "does not exist (No such file or directory)",
        ),
        (
            std::env::temp_dir()
                .to_str()
                .expect("utf-8 tmpdir")
                .to_string(),
            "inappropriate type (is a directory)",
        ),
    ] {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
            .args(["--parse-only", &path])
            .output()
            .expect("run tamarin-rs");
        assert_eq!(out.status.code(), Some(1), "{path}");
        assert!(out.stdout.is_empty(), "{path}");
        assert_eq!(
            String::from_utf8_lossy(&out.stderr),
            format!("tamarin-prover: {path}: openFile: {reason}\n"),
            "{path}"
        );
    }
}

#[test]
fn non_utf8_input_prints_the_hgetcontents_iox_shape() {
    // A file that OPENS but is not UTF-8 fails one layer later, in the
    // `hGetContents` decoder, which names the first byte it rejected in
    // decimal.  Oracle-pinned byte-for-byte on all three shapes: a lone
    // continuation byte, a truncated two-byte sequence (which reports its LEAD
    // byte, 195), and an invalid byte at EOF.
    let dir = std::env::temp_dir().join("tamarin_rs_non_utf8_input");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    for (name, body, want_byte) in [
        (
            "lone_continuation.spthy",
            b"theory A\nbegin\n\x80\n".to_vec(),
            128,
        ),
        (
            "truncated_pair.spthy",
            b"theory A\nbegin\n\xc3\x28\n".to_vec(),
            195,
        ),
        (
            "bad_at_eof.spthy",
            b"theory A\nbegin\nend\n\xfe".to_vec(),
            254,
        ),
    ] {
        let path = dir.join(name);
        std::fs::write(&path, &body).expect("write fixture");
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
            .args(["--parse-only", path.to_str().expect("utf-8 path")])
            .output()
            .expect("run tamarin-rs");
        assert_eq!(out.status.code(), Some(1), "{name}");
        assert!(out.stdout.is_empty(), "{name}");
        assert_eq!(
            String::from_utf8_lossy(&out.stderr),
            format!(
                "tamarin-prover: {}: hGetContents: invalid argument \
                 (cannot decode byte sequence starting from {want_byte})\n",
                path.display()
            ),
            "{name}"
        );
    }
}

#[test]
fn an_unknown_output_module_is_a_parse_error_before_any_file_io() {
    // Canonical clap validates `-m`'s value up front (HS deferred the
    // rejection into the file loop): rc 2 on stderr, and the input file —
    // even a missing one — is never touched.
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
        .args([
            "--parse-only",
            "--output-module=bogus",
            "/nonexistent/no_such_file.spthy",
        ])
        .output()
        .expect("run tamarin-rs");
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty());
    let text = String::from_utf8_lossy(&out.stderr);
    assert!(text.contains("bogus"), "{text}");
    assert!(!text.contains("openFile"), "{text}");
}

#[test]
fn closed_stdout_pipe_exits_quietly() {
    // A reader that leaves early (`tamarin-prover --parse-only x.spthy |
    // head -0`) makes Rust's `println!` PANIC — rc 101 plus a backtrace note
    // on stderr.  GHC treats the same EPIPE as a non-event: `flushStdHandles`
    // swallows it and `runMainIO` still exits 0 with an empty stderr.  The
    // argv must route stdout through the port's own `println!` —
    // `--help`/`--version` are printed by clap, which swallows the write
    // error itself, so they cannot exercise `is_stdout_broken_pipe`.
    //
    // Deterministic EPIPE: stdout is the write half of a socketpair whose
    // peer is closed BEFORE the spawn, so the child's very first stdout
    // write fails — no race against a pipe buffer.  Deleting the panic-hook
    // guard in main.rs makes this rc 101 with a panic report.
    let (theirs, ours) = std::os::unix::net::UnixStream::pair().expect("socketpair");
    drop(ours); // no reader: every child write to stdout now EPIPEs
    let in_path = fixture("single_recv.spthy");
    let child = std::process::Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
        .args(["--parse-only", in_path.to_str().unwrap()])
        .stdout(std::process::Stdio::from(std::os::fd::OwnedFd::from(
            theirs,
        )))
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn tamarin-rs");
    let out = child.wait_with_output().expect("wait");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        !err.contains("panicked"),
        "a closed stdout must not surface as a Rust panic; got:\n{err}"
    );
    assert_eq!(out.status.code(), Some(0), "stderr was:\n{err}");
    // `--parse-only` still emits its `[Theory X] Theory loaded` marker on
    // stderr before stdout is first touched; only panic noise is forbidden.
    assert!(
        err.contains("Theory loaded"),
        "expected the pre-write stderr marker, got:\n{err}"
    );
}

/// The documented loud delta for glued short values: `-b10` (HS: bound 10)
/// is rejected at rc 2 — never silently parsed as a bound and never eaten
/// as anything else.  Pinned end-to-end because a clap misconfiguration
/// could flip this to a silent divergence.
#[test]
fn glued_short_value_is_rejected_not_reinterpreted() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
        .args(["-b10", "x.spthy"])
        .output()
        .expect("run tamarin-rs");
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty());
}

/// The documented eager `configuration:`-block error: a malformed block is
/// a plain rc-1 run error in the close pipeline (`error: configuration
/// block: …`), and translate mode (`-m`) ignores the block entirely — HS's
/// `translateAndCheckTheory` never processes it, so a `-m` run on the same
/// theory exits 0 with the full translated output (oracle-verified).
#[test]
fn malformed_configuration_block_errors_only_in_close_modes() {
    if !maude_available() {
        eprintln!("skipping: maude not on path");
        return;
    }
    let dir = std::env::temp_dir().join("tamarin_rs_config_block_e2e");
    std::fs::create_dir_all(&dir).expect("mkdir");
    let thy = dir.join("cfg.spthy");
    std::fs::write(
        &thy,
        "theory Cfg\nconfiguration: \"--bogus\"\nbegin\n\nrule Init:\n  [ Fr(~x) ] --> [ Out(~x) ]\n\nend\n",
    )
    .expect("write theory");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
        .args(maude_arg())
        .arg(&thy)
        .output()
        .expect("run tamarin-rs");
    assert_eq!(out.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("configuration block:"),
        "expected the eager block error, got:\n{stderr}"
    );
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
        .args(maude_arg())
        .args(["-m=spthy"])
        .arg(&thy)
        .output()
        .expect("run tamarin-rs");
    assert_eq!(
        out.status.code(),
        Some(0),
        "translate mode must ignore the block; stderr:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        !out.stdout.is_empty(),
        "translate mode must emit the theory"
    );
}

/// A user `functions: em/2` WITHOUT the bilinear-pairing builtin is an
/// ordinary NoEq symbol: the intruder's `c_em` construction rule applies and
/// the trivial exists-trace lemma is `verified`, identically to the same
/// theory with the function renamed.  DELIBERATE DIVERGENCE from HS, whose
/// `naryOpApp` (Theory/Text/Parser/Term.hs) captures the NAME `em` as the
/// C-symbol unconditionally and then crashes on the first Maude query over
/// such a term (`tamem` is only declared under `enableBP`) — a documented
/// upstream bug.  Classifying `em` as C while still emitting the NoEq intruder
/// rule would silently FALSIFY this lemma (the two `em` symbols never unify),
/// which is what this test pins against.  With bilinear-pairing enabled, `em`
/// stays the C symbol (`term_to_vterm`'s gate; the bilinear corpus files cover
/// that side).
#[test]
fn user_em_without_bp_builtin_is_a_plain_function() {
    if !maude_available() {
        eprintln!("skipping: maude not on path");
        return;
    }

    let in_path = fixture("em_no_bp.spthy");
    let out_dir = std::env::temp_dir().join("tamarin_prover_e2e_em_no_bp");
    std::fs::create_dir_all(&out_dir).expect("mkdir out_dir");
    let out_path = out_dir.join("em_no_bp_out.spthy");

    let output_arg = format!("--output={}", out_path.to_str().unwrap());
    let code = run_cli(&[
        "--prove",
        "--derivcheck-timeout=0",
        &output_arg,
        "--quiet",
        in_path.to_str().unwrap(),
    ]);
    assert_eq!(code, 0, "expected exit code 0, got {code}");

    let body = std::fs::read_to_string(&out_path).expect("output written");
    assert!(
        body.contains("lemma l") && body.contains("SOLVED // trace found"),
        "em/2 without bilinear-pairing must behave as a plain function \
         (exists-trace provable via c_em); got:\n{}",
        body
    );
    assert!(
        !body.contains("has no variants"),
        "no bogus empty-variant warning may appear; got:\n{}",
        body
    );
}

// ===========================================================================
// Oracle-pinned coverage for the flags nothing else exercised
// ===========================================================================
//
// `--heuristic`, `--saturation`, `--open-chains`, `--oraclename`,
// `--oracle-only`, `--bound` and `--lemma` have no end-to-end coverage
// beyond `Args` parsing: without this block, nothing would check that any
// of them ever arrived at the run.  Each test drives the built binary with one row of
// `tests/fixtures/cli_refs/cases.tsv` and byte-compares its stdout against the
// HASKELL oracle's, captured into `tests/fixtures/cli_refs/<row>.stdout` by
// `scripts/capture_cli_refs.sh`.  That file is the ONLY place the argv lives,
// so a reference can never have been captured with flags the test does not
// pass.
//
// A MISSING reference is a HARD FAILURE naming the capture script, never a
// skip: skip-if-missing would turn this whole block green on a checkout that
// captured nothing, which is exactly the vacuity it exists to prevent.
//
// STDOUT ONLY.  Two stderr streams are known to diverge for reasons unrelated
// to the flag under test, and pinning them would make these tests red on
// arrival: the `[Saturating Sources]` traces (both sides trace, with different
// sequence counts — see the class note in `scripts/sweep_expected.tsv`), and
// HS's `>>>>>>>>>>>>>>>>>>>>>>>> START INPUT … END Oracle call` block
// (`oracleRanking`, ProofMethod.hs), which the port's `oracle_ranking`
// (tamarin-theory `constraint/solver/goals.rs`) does not emit at all.  Where a
// flag's only observable IS on stderr, the test asserts the PORT's own marker
// line and says so in place.

/// What every hard failure in this block tells the reader to do.  Never
/// "skip": a skipped pin certifies nothing.
const RECAPTURE_HINT: &str = "regenerate the oracle references with \
     `scripts/capture_cli_refs.sh` (it runs the Haskell binary serially under \
     the OOM guard); do NOT disable this test — a skipped pin certifies \
     nothing";

fn fixtures_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
}

/// `tests/fixtures/cli_refs/`: `cases.tsv`, the captured `<name>.stdout`
/// streams, and the `CAPTURED.tsv` provenance the capture script writes.
fn cli_refs_dir() -> PathBuf {
    fixtures_dir().join("cli_refs")
}

/// One row of `cases.tsv`.
struct FlagCase {
    name: String,
    /// Fixture theory under `tests/fixtures/`.
    theory: String,
    /// `-`, `!=<other>` or `=<other>` — how this row's captured bytes must
    /// relate to another row's.  See [`assert_ref_relation`].
    relation: String,
    /// Flags preceding the theory path, `{FIXTURES}` already expanded.
    args: Vec<String>,
}

fn flag_cases() -> Vec<FlagCase> {
    let path = cli_refs_dir().join("cases.tsv");
    let body = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()));
    let fixtures = fixtures_dir();
    let fixtures = fixtures.to_str().expect("utf-8 fixtures dir");
    let cases: Vec<FlagCase> = body
        .lines()
        .filter(|l| !l.trim_start().starts_with('#') && !l.trim().is_empty())
        .map(|l| {
            let f: Vec<&str> = l.split('\t').collect();
            assert_eq!(
                f.len(),
                4,
                "{}: every row needs 4 tab-separated fields \
                 (name/theory/relation/args); got {l:?}",
                path.display()
            );
            FlagCase {
                name: f[0].to_string(),
                theory: f[1].to_string(),
                relation: f[2].to_string(),
                args: f[3]
                    .split_whitespace()
                    .map(|a| a.replace("{FIXTURES}", fixtures))
                    .collect(),
            }
        })
        .collect();
    assert!(
        !cases.is_empty(),
        "{} lists no cases — this block would then assert nothing",
        path.display()
    );
    cases
}

fn flag_case(name: &str) -> FlagCase {
    flag_cases()
        .into_iter()
        .find(|c| c.name == name)
        .unwrap_or_else(|| panic!("no `{name}` row in cli_refs/cases.tsv"))
}

/// The `#`-prefixed header of `CAPTURED.tsv`: which oracle binary, which
/// fingerprint, which submodule revision, which maude produced the refs.
/// Quoted into every mismatch message, so a diff caused by a re-built oracle
/// is diagnosable without re-running anything.
fn capture_provenance() -> String {
    let path = cli_refs_dir().join("CAPTURED.tsv");
    let body = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}\n{RECAPTURE_HINT}", path.display()));
    body.lines()
        .filter(|l| l.starts_with('#'))
        .collect::<Vec<_>>()
        .join("\n")
}

/// The oracle's captured stdout for `name`, normalized the same way the port's
/// is.  Hard-fails — never skips — when the file is missing or empty.
fn pinned_stdout(name: &str) -> String {
    let path = cli_refs_dir().join(format!("{name}.stdout"));
    let raw = std::fs::read_to_string(&path).unwrap_or_else(|e| {
        panic!(
            "missing oracle reference {}: {e}\n{RECAPTURE_HINT}",
            path.display()
        )
    });
    assert!(
        !raw.is_empty(),
        "oracle reference {} is EMPTY — a zero-byte capture would make the \
         comparison vacuous.\n{RECAPTURE_HINT}",
        path.display()
    );
    normalize_stdout(&raw)
}

/// Enforce the row's `relation` column on the CAPTURED bytes, i.e. on what the
/// ORACLE did.  This is the anti-vacuity half: `!=` proves the flag changed
/// the oracle's own run (so a port that ignored it cannot match both refs),
/// and `=` records on purpose that it did not, so nobody later reads the
/// equality as coverage it is not.
fn assert_ref_relation(name: &str) {
    let case = flag_case(name);
    let (op, other) = match case.relation.as_str() {
        "-" => return,
        r if r.starts_with("!=") => ("!=", &r[2..]),
        r if r.starts_with('=') => ("=", &r[1..]),
        r => panic!("unknown relation {r:?} on cli_refs/cases.tsv row {name}"),
    };
    let this = pinned_stdout(name);
    let that = pinned_stdout(other);
    let provenance = capture_provenance();
    if op == "!=" {
        assert_ne!(
            this, that,
            "cases.tsv says `{name}` must differ from `{other}`, but the \
             oracle produced identical bytes for both — the flag under test \
             changed nothing, so the pin proves nothing.\n{provenance}"
        );
    } else {
        assert_eq!(
            this, that,
            "cases.tsv says `{name}` must equal `{other}`, but the oracle's \
             bytes differ — the flag DOES change the run, so the row's \
             comment and its `=` relation are stale.\n{provenance}"
        );
    }
}

/// Run the row through the built binary and byte-compare stdout with the
/// oracle capture.  Returns `(normalized stdout, raw stderr)`, or `None` when
/// the run was skipped for want of maude (only reachable under
/// `TAM_ALLOW_NO_MAUDE=1`).  The reference is read FIRST, so a missing capture
/// fails even on a machine that would have skipped.
fn run_pinned_case(name: &str) -> Option<(String, String)> {
    let case = flag_case(name);
    let want = pinned_stdout(name);
    if !maude_available() {
        eprintln!("skipping {name}: maude not on path");
        return None;
    }
    let theory = fixtures_dir().join(&case.theory);
    let args: Vec<&str> = case.args.iter().map(String::as_str).collect();
    let inputs: [&Path; 1] = [theory.as_path()];
    let (code, stdout, stderr) = run_binary(&args, &inputs);
    assert_eq!(
        code,
        0,
        "`{name}` ({:?} {}) exited {code}; stderr:\n{stderr}",
        case.args,
        theory.display()
    );
    let got = normalize_stdout(&stdout);
    assert_eq!(
        got,
        want,
        "`{name}` stdout differs from the oracle capture \
         (cli_refs/{name}.stdout); argv was {:?} {}\n{}",
        case.args,
        theory.display(),
        capture_provenance()
    );
    Some((got, stderr))
}

/// `--lemma=NAME` narrows what gets proven.  HS appends `--lemma` values to
/// the SAME `lemmaNames` list `--prove` fills (`TheoryLoader.hs`), and
/// `lemmaSelector` (TheoryLoader.hs#lemmaSelector) matches a name exactly unless it
/// ends in `*` — so the bare `--prove`'s recorded `""` matches nothing and
/// `reach` alone is proven, leaving `leaks` at `by sorry` / `analysis
/// incomplete`.  The `''` that no lemma matches is also what makes
/// `checkIfLemmasInTheory` (Wellformedness.hs) fire: its
/// `lemmaArgsNames == [[]]` guard only excuses a bare `--prove` on its own, so
/// the pinned bytes carry that wellformedness warning too.
#[test]
fn lemma_flag_selects_which_lemmas_are_proven() {
    assert_ref_relation("basic_lemma_reach");
    // Both halves, so the pin is self-contained: the port has to match the
    // oracle on the unfiltered run AND on the filtered one, and the two
    // references have to differ.
    run_pinned_case("basic_plain");
    run_pinned_case("basic_lemma_reach");
}

/// `-b/--bound=N` above the proof depth is inert: the `=basic_plain` relation
/// records that the oracle treated `-b=10` as a no-op on this fixture (its
/// proofs are 3 steps deep), and the port has to match that non-effect too.
/// The BINDING half — the bound actually truncating a proof — is pinned
/// separately in `bound_flag_at_a_binding_depth_truncates_the_proof`.
///
/// HAPPY PATH ONLY, on purpose.  The `-b`/`-s`/`-c`/`-d` family's ERROR
/// path is a known deliberate divergence — the port (clap) rejects an
/// empty or malformed value at parse time where the oracle defers to its
/// own `invalid bound given`.  An oracle pin over that argv could not be
/// satisfied, so it is deliberately absent here rather than captured and
/// worked around.
#[test]
fn bound_flag_above_the_proof_depth_is_inert() {
    assert_ref_relation("basic_bound_10");
    run_pinned_case("basic_bound_10");
}

/// `-b/--bound=N` at a BINDING depth.  HS wraps the auto-prover in
/// `boundProver` (`runAutoProver`, Theory/Proof.hs#runAutoProver), whose
/// `boundProofDepth` (Theory/Proof.hs) replaces every proof node at
/// depth N with `sorry /* bound N hit */` — even a node that would have been
/// Solved, since the `0 < n` guard fires before the node is inspected.  On
/// this fixture `-b=1` cuts both lemmas to `simplify` + bound-sorries and the
/// summary flips to `analysis incomplete`, which is what the `!=basic_plain`
/// relation proves the flag did to the oracle's own run.  The port's cut
/// lives in `expand_inner` (tamarin-theory `constraint/solver/search.rs`),
/// before the ID-DFS depth limit and the `is_finished` check.
#[test]
fn bound_flag_at_a_binding_depth_truncates_the_proof() {
    assert_ref_relation("basic_bound_1");
    run_pinned_case("basic_bound_1");
}

/// `--heuristic=i` (`InjRanking False`, `goalRankingIdentifiers`,
/// Constraint/System.hs) reaches a different proof than the default
/// `s`: on this fixture it closes `secrecy` one step sooner, which is what the
/// `!=chan_plain` relation pins.  The bare-flag and empty-value spellings are
/// covered by the `Args` tests; this covers the value arriving at the solver.
#[test]
fn heuristic_flag_switches_the_goal_ranking() {
    assert_ref_relation("chan_heuristic_i");
    run_pinned_case("chan_heuristic_i");
}

/// `--stop-on-trace=none` (HS `SolutionExtractor` `CutNothing`) keeps the
/// exists-trace search exploring past the first found trace, so the printed
/// proof differs from the default dfs cut — the `!=chan_plain` relation is
/// what proves the value arrived at the solver rather than being dropped
/// between `Args` and the search.
#[test]
fn stop_on_trace_none_reaches_the_solver() {
    assert_ref_relation("chan_stop_none");
    run_pinned_case("chan_stop_none");
}

/// `--stop-on-trace=bfs` and `=sorry` — the remaining two non-default
/// strategies.  Each produces a proof distinct from both the dfs default
/// and `none` on this fixture, so their `!=chan_plain` relations prove
/// `stop_on_trace_cut`'s per-arm routing (run.rs) end-to-end; the `Args`
/// enum pin alone cannot catch an arm remapped to `CutStrategy::Nothing`.
#[test]
fn stop_on_trace_bfs_and_sorry_reach_the_solver() {
    assert_ref_relation("chan_stop_bfs");
    run_pinned_case("chan_stop_bfs");
    assert_ref_relation("chan_stop_sorry");
    run_pinned_case("chan_stop_sorry");
}

/// `--precompute-only --prove` — the `prettyPrecomputation` stats document
/// plus `ppWf`'s second warning line (`         The analysis results might
/// be wrong!`, the 9-space proveMode variant in run.rs, distinct from the
/// 11-space summary-block one that basic_lemma_reach pins).  This is the
/// only byte pin over the precompute document.
#[test]
fn precompute_only_with_prove_pins_the_stats_document() {
    assert_ref_relation("basic_precompute");
    run_pinned_case("basic_precompute");
}

/// `-b/--bound=N` cutting inside PARALLEL sibling expansion.  Tutorial's
/// proofs fan out (`n_cases >= 2` under Dfs), so with default
/// `--processors` the `-b=6` cut fires inside rayon workers — the pin that
/// fails if a worker's `Search` copy loses the parent's `proof_bound`
/// (search.rs; basic_bound_1 cannot reach that branch: its cut fires at
/// depth 1, before any case list exists).
#[test]
fn bound_flag_cuts_parallel_sibling_expansion() {
    assert_ref_relation("tutorial_bound_6");
    run_pinned_case("tutorial_plain");
    run_pinned_case("tutorial_bound_6");
}

/// CLI `--heuristic` OVERRIDING a theory's own `heuristic:` header (HS
/// `apDefaultHeuristic prover <|> L.get pcHeuristic ctx`,
/// Theory/Proof.hs) — the load-bearing semantic cli.rs's module doc
/// calls out for the bare flag.  The fixture's header says `i`; the
/// `!=chan_heur_plain` relation proves `--heuristic=s` displaced it in the
/// oracle's own run, and the port has to match both sides.
#[test]
fn cli_heuristic_overrides_the_theory_header() {
    assert_ref_relation("chan_heur_override");
    run_pinned_case("chan_heur_plain");
    run_pinned_case("chan_heur_override");
}

/// A `--heuristic` value HS would refuse (unknown ranking char, undeclared
/// tactic, unterminated `{`) is a loud rc-1 rejection with nothing on
/// stdout — never a silent prove under the smart fallback with a verdict HS
/// would not produce (`prove::validate_cli_heuristic`).  The WORDING is the
/// port's own (canonical-clap policy: invalid usage needs an error, not the
/// oracle's bytes); what is oracle-matched is the acceptance set, and that
/// a valid value with no matching `--prove` target still exits 0.
#[test]
fn malformed_heuristic_is_rejected_not_silently_defaulted() {
    if !maude_available() {
        eprintln!("skipping: maude not on path");
        return;
    }
    let theory = fixture("cli_flags_basic.spthy");
    for (flag, needle) in [
        ("--heuristic=x", "unknown goal ranking"),
        ("--heuristic={nosuch}", "not declared in the theory"),
        ("--heuristic={unterminated", "unterminated '{'"),
    ] {
        let (code, stdout, stderr) =
            run_binary(&["--derivcheck-timeout=300", "--prove", flag], &[&theory]);
        assert_eq!(code, 1, "{flag}: stderr was\n{stderr}");
        assert!(stdout.is_empty(), "{flag}: stdout must be empty:\n{stdout}");
        assert!(stderr.contains(needle), "{flag}: stderr:\n{stderr}");
    }
    // A bogus value no target lemma ever consumes stays inert (HS exits 0
    // here too — its heuristic is only forced by a `--prove` target).
    let (code, stdout, _stderr) = run_binary(
        &["--derivcheck-timeout=300", "--prove=zzz", "--heuristic=x"],
        &[&theory],
    );
    assert_eq!(code, 0, "--prove=zzz --heuristic=x must not die");
    assert!(
        stdout.contains("theory CliFlagsBasic"),
        "the unconsumed run still prints the theory"
    );
}

/// `-D=FOO` reaches the pseudo-preprocessor: the `#ifdef FOO` region's rule
/// and lemma appear in the echoed theory iff the define arrived
/// (`Theory.Text.Parser` `#ifdef` handling; flags from `toParserFlags`).
/// The `!=ifdef_plain` relation proves the flag changed the oracle's own
/// run, and both refs pin the port to each branch.
#[test]
fn defines_flag_reaches_the_preprocessor() {
    assert_ref_relation("ifdef_defined");
    run_pinned_case("ifdef_plain");
    run_pinned_case("ifdef_defined");
}

/// `-s/--saturation=N` caps the source-saturation loop
/// (`paramSaturationLimit`, Sources.hs).
///
/// On a fixture this small the cap changes no PROOF — the `=chan_plain`
/// relation records that — so the stdout pin alone could not tell the flag
/// from a no-op.  The observable is the port's own progress line, asserted
/// directly here rather than pinned against the oracle, because the
/// `[Saturating Sources]` stream is a documented divergence class (see the
/// note in `scripts/sweep_expected.tsv`).
#[test]
fn saturation_flag_caps_the_source_saturation_loop() {
    assert_ref_relation("chan_saturation_1");
    let Some((_, stderr)) = run_pinned_case("chan_saturation_1") else {
        return;
    };
    assert!(
        stderr.contains(
            "[Saturating Sources] Saturation aborted, more than 1 iterations. \
             (Limit can be changed with -s=)"
        ),
        "`--saturation=1` must cut the saturation loop short; the port's \
         stderr never said so:\n{stderr}"
    );
    let Some((_, plain_stderr)) = run_pinned_case("chan_plain") else {
        return;
    };
    assert!(
        !plain_stderr.contains("Saturation aborted"),
        "the unflagged run must NOT abort saturation, else the assertion \
         above proves nothing:\n{plain_stderr}"
    );
}

/// `-c/--open-chains=N` caps how many chain constraints the source
/// precomputation will resolve (`openChainsLimit`, Sources.hs).  At 0 the
/// chains survive into the proof, which changes the PROOF ITSELF — the
/// `!=chan_plain` relation — so unlike `--saturation` this one is pinned
/// end-to-end on stdout.  The port's own cap message is asserted as well, to
/// name the cause if the proof ever changes for another reason.
#[test]
fn open_chains_flag_caps_the_precomputed_chain_resolution() {
    assert_ref_relation("chan_open_chains_0");
    let Some((_, stderr)) = run_pinned_case("chan_open_chains_0") else {
        return;
    };
    assert!(
        stderr.contains(
            "[Open Chains] Too many chain constraints, stopping precomputation. \
             Open Chains limits (can be changed with -c=): 0"
        ),
        "`--open-chains=0` must report the cap it hit:\n{stderr}"
    );

    // The same cap is exercised while checking variable derivability, but
    // auxiliary closes suppress saturation diagnostics (Sources.hs).
    let theory = fixture("cli_flags_chan.spthy");
    let (code, _, stderr) = run_binary(
        &[
            "--output-module=msr",
            "--open-chains=0",
            "--derivcheck-timeout=300",
        ],
        &[&theory],
    );
    assert_eq!(code, 0, "{stderr}");
    assert!(stderr.contains("Derivation checks started"), "{stderr}");
    assert!(stderr.contains("Derivation checks ended"), "{stderr}");
    assert!(
        !stderr.contains("[Open Chains]"),
        "translate-only derivation checks must not emit chain-limit diagnostics:\n{stderr}"
    );
}

/// `--heuristic=o --oraclename=FILE` routes goal ranking through the named
/// script (`maybeSetOracleRelPath`, TheoryLoader.hs; `oraclePath`
/// resolves an ABSOLUTE name as given, Constraint/System.hs).  The
/// fixture oracle ranks the LAST goal first, an order no built-in ranking
/// produces, so `!=chan_plain` cannot hold unless the script really ran.
#[test]
fn oraclename_flag_routes_ranking_through_the_named_script() {
    assert_ref_relation("chan_oracle_pick_last");
    run_pinned_case("chan_oracle_pick_last");
}

/// `--oracle-only` is `quitOnEmpty`: when the oracle names none of a non-empty
/// goal list, `oracleRanking` returns `Just ApplySorry` and the search stops
/// (ProofMethod.hs) instead of falling through to the unranked goals.
/// The `!=chan_oracle_rank_none` relation is what proves the flag, not the
/// oracle, made the difference.  The control row itself is `=chan_plain`: a
/// rank-nothing oracle degenerates to goal-number order, which on this
/// fixture happens to coincide with the default smart ranking, so the
/// control run is indistinguishable from an oracle-free one — the proof
/// that the script is spawned at all is `chan_oracle_pick_last`.
#[test]
fn oracle_only_flag_stops_the_search_when_the_oracle_ranks_nothing() {
    assert_ref_relation("chan_oracle_only");
    run_pinned_case("chan_oracle_rank_none");
    run_pinned_case("chan_oracle_only");
}

/// The case table, the captured streams, the capture manifest and the tests in
/// this file must describe the same set of runs.  Three faults follow if they
/// do not.  A renamed row leaves its old reference behind, and that reference
/// still passes while it pins nothing.  A half-finished capture leaves rows
/// that nobody notices.  A row that no test runs keeps passing forever.
#[test]
fn cli_ref_cases_files_and_manifest_are_in_sync() {
    let cases = flag_cases();
    let dir = cli_refs_dir();

    let mut names: Vec<&str> = cases.iter().map(|c| c.name.as_str()).collect();
    names.sort_unstable();
    let before = names.len();
    names.dedup();
    assert_eq!(before, names.len(), "duplicate row names in cases.tsv");

    // Every row has a non-empty capture (hard-fails naming the script).
    for c in &cases {
        let _ = pinned_stdout(&c.name);
        assert!(
            fixtures_dir().join(&c.theory).is_file(),
            "row `{}` names a theory that does not exist: {}",
            c.name,
            c.theory
        );
    }

    // No stray captures: a `.stdout` with no row pins nothing and hides the
    // rename that orphaned it.
    let mut orphans: Vec<String> = Vec::new();
    for entry in std::fs::read_dir(&dir).expect("read cli_refs dir") {
        let p = entry.expect("dir entry").path();
        if p.extension().and_then(|e| e.to_str()) != Some("stdout") {
            continue;
        }
        let stem = p
            .file_stem()
            .and_then(|s| s.to_str())
            .expect("utf-8 ref name")
            .to_string();
        if !names.contains(&stem.as_str()) {
            orphans.push(stem);
        }
    }
    orphans.sort();
    assert!(
        orphans.is_empty(),
        "cli_refs holds captures with no cases.tsv row: {orphans:?} — delete \
         them or restore their rows"
    );

    // The manifest lists exactly the rows, with the byte counts it wrote.
    let manifest = dir.join("CAPTURED.tsv");
    let body = std::fs::read_to_string(&manifest)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}\n{RECAPTURE_HINT}", manifest.display()));
    let mut listed: Vec<&str> = Vec::new();
    for line in body
        .lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
    {
        let mut f = line.split('\t');
        let name = f.next().expect("manifest name");
        let bytes: u64 = f
            .next()
            .unwrap_or_else(|| panic!("manifest row {name} has no byte count"))
            .parse()
            .unwrap_or_else(|e| panic!("manifest row {name}: bad byte count: {e}"));
        let actual = std::fs::metadata(dir.join(format!("{name}.stdout")))
            .unwrap_or_else(|e| panic!("manifest names {name}, but: {e}\n{RECAPTURE_HINT}"))
            .len();
        assert_eq!(
            bytes, actual,
            "{name}.stdout is {actual} bytes, the capture recorded {bytes} — \
             the file was edited by hand or the capture was interrupted.\n\
             {RECAPTURE_HINT}"
        );
        listed.push(name);
    }
    listed.sort_unstable();
    assert_eq!(
        listed, names,
        "CAPTURED.tsv does not list the same rows as cases.tsv.\n{RECAPTURE_HINT}"
    );

    // The refs must come from THIS tree's pinned oracle: compare the
    // manifest's `# hs_rev` against the submodule gitlink, the same
    // stamp-vs-pin contract scripts/divergence_fixtures/check.sh enforces
    // in CI.  Without this, a submodule bump leaves every row green while
    // certifying the port against the previous upstream
    // (capture_cli_refs.sh guards only the CAPTURE side).
    let captured_rev = body
        .lines()
        .find_map(|l| l.strip_prefix("# hs_rev\t"))
        .expect("CAPTURED.tsv has no `# hs_rev` header line")
        .split_whitespace()
        .next()
        .expect("empty `# hs_rev` value")
        .to_string();
    let gitlink = std::process::Command::new("git")
        .args(["rev-parse", ":tamarin-prover"])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .expect("git rev-parse :tamarin-prover");
    assert!(
        gitlink.status.success(),
        "git rev-parse :tamarin-prover failed"
    );
    let gitlink = String::from_utf8_lossy(&gitlink.stdout).trim().to_string();
    assert_eq!(
        captured_rev, gitlink,
        "cli_refs were captured from oracle rev {captured_rev}, but the \
         submodule pin is {gitlink} — stale references certify nothing.\n\
         {RECAPTURE_HINT}"
    );

    // A test here runs every row.  The tests run rows as
    // `run_pinned_case("<name>")`.  A scan of this file's own source for the
    // quoted row name therefore catches an unused row.  Such a row sits in
    // the table, capture and all, and nothing calls it.  The scan needs its
    // own positive control.  A rename of the helper would otherwise leave the
    // scan comparing nothing.
    let src_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/cli_e2e.rs");
    let src = std::fs::read_to_string(&src_path)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", src_path.display()));
    assert!(
        src.contains("run_pinned_case(\""),
        "no `run_pinned_case(` call with a literal row name left in {} — the \
         row scan can no longer see how rows are run",
        src_path.display()
    );
    for name in &names {
        assert!(
            src.contains(&format!("\"{name}\"")),
            "cases.tsv row `{name}` is never named in {} — it has a capture \
             but no test runs it, so it pins nothing",
            src_path.display()
        );
    }
}

#[test]
fn input_manifest_lemma_metadata_uses_preprocessed_theory() {
    let dir = std::env::temp_dir().join(format!("tamarin_lemma_metadata_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let theory = dir.join("root.spthy");
    std::fs::write(dir.join("fragment.inc"), "lemma included: \"T\" by sorry\n").unwrap();
    for (source, flags, expected) in [
        (
            "theory T begin\n#include \"fragment.inc\"\nend",
            vec![],
            "1",
        ),
        (
            "theory T begin lemma inline: \"T\" by sorry end",
            vec![],
            "1",
        ),
        (
            "theory T begin\n/*\nlemma commented: \"T\"\n*/\nend",
            vec![],
            "0",
        ),
        (
            "theory T begin\n#ifdef ACTIVE\nlemma active: \"T\"\n#endif\nend",
            vec![],
            "0",
        ),
        (
            "theory T begin\n#ifdef ACTIVE\nlemma active: \"T\"\n#endif\nend",
            vec!["-D=ACTIVE"],
            "1",
        ),
    ] {
        std::fs::write(&theory, source).unwrap();
        let mut args = flags;
        args.push("input-manifest");
        let (code, stdout, stderr) = run_binary(&args, &[&theory]);
        assert_eq!(code, 0, "{stderr}");
        assert!(
            stdout
                .lines()
                .any(|line| line == format!("M\thas_lemmas\t{expected}")),
            "{stdout}"
        );
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn input_manifest_distinguishes_syntax_rejection_from_missing_inputs() {
    let dir = std::env::temp_dir().join(format!("tamarin_manifest_status_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let root = dir.join("root.spthy");
    std::fs::write(dir.join("fragment.inc"), "#include \"missing.spthy\"").unwrap();
    for (source, expected) in [
        ("theory T begin end", 0),
        ("theory T begin ? end", 3),
        // The load's parse-time duplicate-rule check: a conflicting rule is a
        // syntax rejection, while a `let`-written rule equal to its expansion
        // is not.
        (
            "theory T begin rule A: [ ] --> [ Out('a') ] rule A: [ ] --> [ Out('b') ] end",
            3,
        ),
        (
            "theory T begin rule A: [ Fr(~k) ] --> [ Out(<~k, ~k>) ] \
             rule A: let x = ~k in [ Fr(~k) ] --> [ Out(pair(x, ~k)) ] end",
            0,
        ),
        // A unique rule needs no comparison. A repeat needs a usable signature,
        // even when the two bodies are identical.
        (
            "theory T begin functions: h/1 equations: h(x) = y \
             rule A: [ ] --> [ Out('a') ] end",
            0,
        ),
        (
            "theory T begin functions: h/1 equations: h(x) = y \
             rule A: [ ] --> [ Out('a') ] rule A: [ ] --> [ Out('a') ] end",
            3,
        ),
        // The check builds an [AC] symbol applied to nothing as a constant:
        // the fAppAC error belongs to the load, not to the manifest, and a
        // later syntax error is still the one reported.
        (
            "theory T begin functions: f/2 [AC] \
             rule A: [ ] --> [ Out(f()) ] rule A: [ ] --> [ Out(f()) ] end",
            0,
        ),
        (
            "theory T begin functions: f/2 [AC] \
             rule A: [ ] --> [ Out(f()) ] rule A: [ ] --> [ Out(f()) ] ? end",
            3,
        ),
        ("theory T begin #include \"missing.spthy\" end", 1),
        ("theory T begin #include \"fragment.inc\" end", 1),
    ] {
        std::fs::write(&root, source).unwrap();
        let (code, stdout, stderr) = run_binary(&["input-manifest"], &[&root]);
        assert_eq!(code, expected, "{source}: {stderr}");
        if code != 0 {
            assert!(
                stdout.is_empty(),
                "failed manifests must not publish rows: {stdout}"
            );
            assert!(!stderr.is_empty());
        }
        if code == 1 {
            assert!(stderr.contains("missing.spthy"), "{stderr}");
        }
        if code == 3 {
            assert!(
                stderr.contains(&root.to_string_lossy().to_string()),
                "{stderr}"
            );
        }
    }
    let (code, stdout, stderr) = run_binary(&["input-manifest"], &[&dir.join("absent.spthy")]);
    assert_eq!(code, 1, "{stderr}");
    assert!(stdout.is_empty());
    std::fs::remove_dir_all(dir).unwrap();
}
