//! Smoke tests for the clap-rendered help/version/usage-error surface.
//!
//! The CLI front end is canonical clap, deliberately NOT byte-matched to the
//! Haskell binary's `cmdargs` output (see the module doc in `src/cli.rs`).
//! These tests pin only the contract the port promises: help and version go
//! to stdout with rc 0, usage errors go to stderr with rc 2, and each mode
//! renders its own document.

use std::process::Command;

fn run(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
        .args(args)
        .output()
        .unwrap_or_else(|e| panic!("run tamarin-rs {args:?}: {e}"))
}

#[test]
fn help_is_stdout_rc_zero() {
    for argv in [&["--help"][..], &["-h"][..]] {
        let out = run(argv);
        assert_eq!(out.status.code(), Some(0), "{argv:?}");
        assert!(out.stderr.is_empty(), "{argv:?}");
        let text = String::from_utf8_lossy(&out.stdout);
        // One representative per flag family plus the subcommands, so an
        // accidental `hide = true` on a family is caught: optional-value
        // (--prove, --heuristic, --bound), repeatable (--lemma, --defines),
        // required-value (--output-json), bool (--auto-sources), batch
        // output (--output-module), tool path (--with-maude).
        for needle in [
            "--prove",
            "--heuristic",
            "--bound",
            "--lemma",
            "--defines",
            "--output-json",
            "--auto-sources",
            "--output-module",
            "--with-maude",
            "interactive",
            "variants",
            "test",
        ] {
            assert!(text.contains(needle), "{argv:?} help lacks {needle}");
        }
    }
}

#[test]
fn each_mode_renders_its_own_help() {
    let helps: Vec<String> = [
        &["--help"][..],
        &["interactive", "--help"][..],
        &["variants", "--help"][..],
        &["test", "--help"][..],
    ]
    .iter()
    .map(|argv| {
        let out = run(argv);
        assert_eq!(out.status.code(), Some(0), "{argv:?}");
        String::from_utf8_lossy(&out.stdout).into_owned()
    })
    .collect();
    for (i, a) in helps.iter().enumerate() {
        for b in &helps[i + 1..] {
            assert_ne!(a, b, "modes must render different help documents");
        }
    }
    // The interactive help carries the web flags the top level doesn't.
    assert!(helps[1].contains("--port"));
    assert!(!helps[0].contains("--port"));
}

#[test]
fn version_is_stdout_rc_zero() {
    // -V identifies the Rust build; --version adds upstream compatibility
    // and build provenance for batch-tamarin and bug reports.
    let out = run(&["-V"]);
    assert_eq!(out.status.code(), Some(0));
    let text = String::from_utf8_lossy(&out.stdout);
    let revision = env!("TAMARIN_GIT_REV");
    let hash = revision.split_whitespace().next().unwrap();
    let short_hash: String = hash.chars().take(7).collect();
    let dirty = if revision.contains("(with uncommited changes)") {
        "-dirty"
    } else {
        ""
    };
    let rust_identity = format!("tamarin-rs {short_hash}{dirty}");
    assert_eq!(text, format!("{rust_identity}\n"));
    assert!(!text.contains("git revision"), "{text}");
    assert!(!text.contains("compiled at"), "{text}");

    let out = run(&["--version"]);
    assert_eq!(out.status.code(), Some(0));
    assert!(out.stderr.is_empty());
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains(env!("CARGO_PKG_VERSION")), "{text}");
    assert!(text.contains("git revision"), "{text}");
    assert!(text.contains("compiled at"), "{text}");
    // batch-tamarin searches the first line for `tamarin-prover X.Y.Z`.
    let first_line = text.lines().next().unwrap();
    assert!(
        first_line.starts_with(&format!("{rust_identity} (")),
        "{text}"
    );
    assert!(
        first_line.contains(&format!(
            "Rust port of tamarin-prover {}",
            env!("CARGO_PKG_VERSION")
        )),
        "{text}"
    );
}

/// A build with the Lean backends names, after the build provenance, the
/// build of tamarin-algebra it links and whether that build checked the
/// proofs; a build without them names none.
#[test]
fn version_names_the_algebra_build() {
    let out = run(&["--version"]);
    assert_eq!(out.status.code(), Some(0));
    let text = String::from_utf8_lossy(&out.stdout);
    let line = text.lines().find(|l| l.starts_with("tamarin-algebra "));
    if !cfg!(feature = "lean-unification") {
        assert_eq!(line, None, "{text}");
        return;
    }
    let line = line.unwrap_or_else(|| panic!("{text}"));
    assert_eq!(text.lines().last(), Some(line), "{text}");
    let source = line.split_whitespace().nth(1).unwrap();
    assert!(
        source.starts_with("git:") || source.starts_with("sha256:"),
        "{line}"
    );
    // A normal build checks the proofs.
    if std::env::var_os("TAMARIN_ALGEBRA_SKIP_PROOFS").is_none() {
        assert!(line.ends_with(", proofs checked"), "{line}");
    }
}

#[test]
fn unknown_flag_is_stderr_rc_two() {
    let out = run(&["--frobnicate", "x.spthy"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty());
    let text = String::from_utf8_lossy(&out.stderr);
    assert!(text.contains("--frobnicate"), "{text}");
    assert!(text.contains("Usage"), "{text}");
}

#[test]
fn bare_invocation_shows_help_rc_two() {
    // `arg_required_else_help`: no files, no flags, no subcommand → the help
    // document as a usage error.
    let out = run(&[]);
    assert_eq!(out.status.code(), Some(2));
    let text = String::from_utf8_lossy(&out.stderr);
    assert!(text.contains("--prove"), "{text}");
}
