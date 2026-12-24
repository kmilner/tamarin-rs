//! End-to-end checks of the standalone exporter. Lean verification is a
//! separate operation in the Lean checker project.
mod common;

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

fn export(dir: &Path, dest: &str, flags: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
        .current_dir(dir)
        .args(common::maude_arg())
        .args(["--cert", dest, "T.spthy"])
        .args(flags)
        .env_remove("TAMARIN_DYLEAN")
        .env_remove("LEAN_PATH")
        .output()
        .expect("spawn tamarin-rs")
}

const THEORY: &str = r#"theory T begin
#include "rules.splib"
lemma unique [reuse]: "All x #i #j. Go(x) @ i & Go(x) @ j ==> #i = #j"
lemma some_go: exists-trace "Ex x #i. Go(x) @ i"
lemma never_go: "All x #i. Go(x) @ i ==> F"
lemma twice: exists-trace "Ex x #i #j. Go(x) @ i & Go(x) @ j & not (#i = #j)"
end
#eval "ignored by tamarin"
theory Other begin end
"#;
const RULE: &str = "rule Go: [ Fr(~x) ] --[ Go(~x) ]-> [ ]";

fn input() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("T.spthy"), THEORY).unwrap();
    fs::write(dir.path().join("rules.splib"), RULE).unwrap();
    dir
}

/// Small theories under `tests/fixtures/certify/`, each with the flags of its
/// export, covering the kinds of evidence a module can contain.
const GOLDEN: &[(&str, &[&str])] = &[
    // graph proof, attack trace, exists-trace witness and no-trace refutation
    ("Never", &[]),
    ("DHExp", &[]),
    ("Bilinear", &[]),
    ("Independent", &[]),
    ("AutoSources", &["--auto-sources"]),
    ("KUWitness", &[]),
    ("Construction", &[]),
    ("Annotated", &[]),
    ("RedundantKU", &[]),
    ("Conditional", &[]),
    ("NatOrder", &[]),
    ("ActionOrigin", &[]),
    // an attack whose send is deduced by decryption and projection
    ("Decrypt", &[]),
];

/// The public declarations that the stderr summary lists and the module
/// prints the axioms of, and text of the evidence the module uses, by
/// fixture of [`GOLDEN`]. Lean, not this test, decides whether they check.
type Evidence = (
    &'static str,
    &'static [&'static str],
    &'static [&'static str],
);
const EVIDENCE: &[Evidence] = &[
    (
        "Construction",
        &[
            "repeated_absence: «Construction».Certified.«repeated_absence».annotated",
            "earlier: «Construction».Certified.«earlier».annotated",
            "visible: «Construction».Certified.«visible».annotated",
            "tied: «Construction».Certified.«tied».annotated",
        ],
        &[
            "theorem annotated : ¬ HoldsOnRestrictedAnnotations",
            "theorem annotated : HoldsOnRestrictedAnnotations",
            "Replay.sound",
            "theorem V_some : (computeVariants T 100 500).isSome = true := by native_decide",
        ],
    ),
    (
        "NatOrder",
        &[
            "ordered: «Counters».«ordered».certified",
            "non_numeric: «Counters».«non_numeric».certified",
            "hash: «Counters».«hash».certified",
        ],
        &[
            "«Counters».Certified.«ordered».built",
            "«Counters».Certified.«hash».built",
        ],
    ),
    (
        "ActionOrigin",
        &["other_seen: «ActionOrigin».«other_seen».noTrace"],
        &["«ActionOrigin».Certified.«other_seen».built"],
    ),
    (
        "AutoSources",
        &[
            "AUTO_typing: «runningAlgo2».Certified.«AUTO_typing».annotated",
            "password_secrecy: «runningAlgo2».«password_secrecy».certified",
        ],
        &[
            "theory GeneratedSources",
            "noCounterexample_of_autoSources",
            "HoldsOnLabelledAnnotations FN PN T V W NDSpec.std L",
        ],
    ),
    (
        "Bilinear",
        &[
            "bilateral: «Bilinear».«bilateral».certified",
            "noninvertible: «Bilinear».«noninvertible».certified",
        ],
        &[
            "theorem dhOk",
            "DH.factorRestricted V T.sig.bp = true) ∧ _root_.CertReport.checkBatch batch0 = true := by native_decide",
            "theorem checks0 : _root_.CertReport.checkBatch batch0 = true := allChecks.2",
        ],
    ),
    (
        "RedundantKU",
        &[
            "ordinary: «RedundantKU».«ordinary».certified",
            "internal: «RedundantKU».Certified.«internal».annotated",
        ],
        &[
            "theorem redundant : T.redundantKU = true",
            "theorem allChecks : ((computeVariants T 100 500).isSome = true) ∧ _root_.CertReport.checkBatch batch0 = true",
            "Evidence.of_redundant redundant",
        ],
    ),
    (
        "Independent",
        &[
            "unique: «Independent».«unique».certified",
            "at_most_one: «Independent».«at_most_one».certified",
        ],
        &["Built.induction", "_root_.Tamarin.Cert.checkSI"],
    ),
];

/// Replace the body of each raw string literal (`r#"…"#`, the embedded
/// JSON records) by its length and SHA-256, keeping the scaffold around it.
fn scaffold(module: &str) -> String {
    use sha2::{Digest, Sha256};
    let mut out = String::new();
    let mut rest = module;
    while let Some(start) = rest.find(":= r#") {
        let open = start + ":= r".len();
        let hashes = rest[open..].bytes().take_while(|&b| b == b'#').count();
        assert_eq!(rest.as_bytes()[open + hashes], b'"', "raw string opening");
        let body = open + hashes + 1;
        let close = format!("\"{}", "#".repeat(hashes));
        let len = rest[body..].find(&close).expect("unterminated raw string");
        let text = &rest[body..body + len];
        out.push_str(&rest[..body]);
        out.push_str(&format!("<{len} bytes, sha256 {:x}>", Sha256::digest(text)));
        rest = &rest[body + len..];
    }
    out.push_str(rest);
    out
}

/// The version lines of the header, which change with every revision.
fn provenance() -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
        .arg("--version")
        .output()
        .expect("spawn tamarin-rs");
    let version = String::from_utf8(out.stdout).unwrap();
    let lines = version.lines().filter(|l| !l.starts_with("compiled at"));
    lines.collect::<Vec<_>>().join("\n   ")
}

/// Golden snapshots of the generated Lean scaffold. The header's version
/// lines are replaced by `<version>`, and each embedded raw string is
/// reduced to its length and digest; everything else must match
/// `tests/fixtures/certify/<Name>.lean.golden` byte for byte. Rust tests
/// never run Lean: these pin the text only, and the Lean checker's own test
/// decides whether a module is accepted. Run with `UPDATE_GOLDEN=1` to
/// rewrite the expected files after an intended change. The same exports
/// check [`EVIDENCE`]: each kind of evidence names its declarations.
#[test]
fn lean_scaffold_matches_the_golden_files() {
    if !common::maude_available() {
        return;
    }
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/certify");
    let update = std::env::var_os("UPDATE_GOLDEN").is_some();
    let version = provenance();
    for (name, ..) in EVIDENCE {
        assert!(
            GOLDEN.iter().any(|(g, _)| g == name),
            "{name}: evidence of a fixture that is not exported"
        );
    }
    let mut stale = Vec::new();
    for (name, flags) in GOLDEN {
        let dir = tempfile::tempdir().unwrap();
        let dest = dir.path().join("out.lean");
        let out = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
            .current_dir(&fixtures)
            .args(common::maude_arg())
            .arg("--cert")
            .arg(&dest)
            .arg(format!("{name}.spthy"))
            .args(*flags)
            .output()
            .expect("spawn tamarin-rs");
        assert!(
            out.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let module = fs::read_to_string(&dest).unwrap();
        assert!(
            module.contains(&version),
            "{name}: no version in the header"
        );
        if let Some((_, declarations, evidence)) = EVIDENCE.iter().find(|e| e.0 == *name) {
            let err = String::from_utf8_lossy(&out.stderr);
            let (_, summary) = err.split_once("Lean declarations:\n").expect("summary");
            for declaration in *declarations {
                assert!(
                    summary.contains(&format!("  {declaration}\n")),
                    "{name}: {summary}"
                );
                let decl = declaration.split_once(": ").unwrap().1;
                assert!(
                    module.contains(&format!("#print axioms {decl}\n")),
                    "{name}: {decl}"
                );
            }
            for needle in *evidence {
                assert!(module.contains(needle), "{name}: missing {needle}");
            }
        }
        let actual = scaffold(&module.replacen(&version, "<version>", 1));
        let golden = fixtures.join(format!("{name}.lean.golden"));
        if update {
            fs::write(&golden, &actual).unwrap();
        } else if fs::read_to_string(&golden).ok().as_deref() != Some(actual.as_str()) {
            let mismatch = dir.keep().join("out.scaffold");
            fs::write(&mismatch, &actual).unwrap();
            stale.push(format!("{name}: compare {}", mismatch.display()));
        }
    }
    assert!(
        stale.is_empty(),
        "the Lean scaffold differs from the golden files (UPDATE_GOLDEN=1 rewrites them):\n{}",
        stale.join("\n")
    );
}

#[test]
fn standalone_uses_the_parsed_input_and_all_four_verdicts() {
    if !common::maude_available() {
        return;
    }
    let dir = input();
    let out = export(dir.path(), "out.lean", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    for needle in [
        "import Tamarin.DSL",
        "#tamarin_sources",
        RULE,
        "Tamarin.Cert.TraceResult",
        "«unique».certified.result.proof",
        "«some_go».certified.result.proof",
        "«never_go».attack.result.proof",
        "«twice».noTrace.result.proof",
        "«unique».certified",
        "«some_go».certified",
        "«never_go».attack",
        "«twice».noTrace",
    ] {
        assert!(text.contains(needle), "missing {needle}");
    }
    for needle in ["#eval", "theory Other", "sorry", "axiom "] {
        assert!(!text.contains(needle), "unexpected {needle}");
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 3);

    let selected = export(dir.path(), "selected.lean", &["--prove=twice"]);
    assert!(
        selected.status.success(),
        "{}",
        String::from_utf8_lossy(&selected.stderr)
    );
    let proof = fs::read_to_string(dir.path().join("selected.lean")).unwrap();
    assert!(proof.contains("«unique».certified"));
    assert!(proof.contains("«twice».noTrace"));
    assert!(!proof.contains("«some_go».certified"));
}

#[test]
fn identical_executions_share_reachability_but_keep_each_conclusion() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory T begin
rule Emit: [] --[ Ping('ok') ]-> []
rule Other: [] --[ Ping('other') ]-> []
lemma first: exists-trace "Ex #i. Ping('ok') @ #i"
lemma second: "All #i. Ping('ok') @ #i ==> F"
lemma third: exists-trace "Ex #i. Ping('other') @ #i"
end"#,
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert_eq!(text.matches("theorem reachable :").count(), 2);
    assert!(text.contains("open _root_.TamarinReplay.«T».«first»"));
    assert!(text.contains("«first».certified"));
    assert!(text.contains("«second».attack"));
    assert!(text.contains("«third».certified"));
}

#[test]
fn selection_respects_hidden_and_later_reuse_lemmas() {
    if !common::maude_available() {
        return;
    }
    let dir = input();
    let theory = THEORY
        .replace("lemma twice:", "lemma twice [hide_lemma=unique]:")
        .replace(
            "\nend",
            "\nlemma later [reuse]: \"All #i. Go('x') @ i ==> F\"\nend",
        );
    fs::write(dir.path().join("T.spthy"), theory).unwrap();
    let out = export(dir.path(), "out.lean", &["--prove=twice"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(text.contains("«twice».noTrace"));
    assert_eq!(text.matches("#print axioms").count(), 1);
}

#[test]
fn symbol_renames_use_the_root_theory_and_full_active_includes() {
    if !common::maude_available() {
        return;
    }
    let dir = input();
    fs::write(dir.path().join("T.spthy"), format!("// senc_u_u\n{THEORY}")).unwrap();
    fs::write(
        dir.path().join("rules.splib"),
        "// senc_u\nfunctions: senc/1, unwrap/1\nequations: unwrap(senc(x)) = x\n\
         rule Go: [ Fr(~x) ] --[ Go(senc(~x)) ]-> [ ]",
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &["--prove=unique"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{err}");
    let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(module.contains(r#"CertReport.renamer [("senc", "senc_u_u")]"#));
}

#[test]
fn errors_preserve_the_source_includes_and_previous_output() {
    if !common::maude_available() {
        return;
    }
    let dir = input();
    fs::write(dir.path().join("out.lean"), "old output").unwrap();
    for (dest, flags) in [
        ("T.spthy", &[][..]),
        ("rules.splib", &[][..]),
        ("out.lean", &["--prove=unknown"][..]),
        ("out.lean", &["--bound=0"][..]),
    ] {
        let out = export(dir.path(), dest, flags);
        assert!(
            !out.status.success(),
            "unexpected success for {dest} {flags:?}"
        );
    }
    for (file, text) in [
        ("T.spthy", THEORY),
        ("rules.splib", RULE),
        ("out.lean", "old output"),
    ] {
        assert_eq!(fs::read_to_string(dir.path().join(file)).unwrap(), text);
    }
}

#[cfg(unix)]
#[test]
fn closed_stdout_cannot_mask_a_failed_export() {
    if !common::maude_available() {
        return;
    }
    let dir = input();
    let dest = dir.path().join("out.lean");
    fs::write(&dest, "old output").unwrap();
    for (flag, diagnostic) in [
        ("--bound=0", "analysis incomplete"),
        ("--quit-on-warning", "quit-on-warning"),
    ] {
        if flag == "--quit-on-warning" {
            fs::write(
                dir.path().join("rules.splib"),
                format!("{RULE}\nrule Other: [] --> [ Out(z) ]\n"),
            )
            .unwrap();
        }
        let (writer, reader) = std::os::unix::net::UnixStream::pair().unwrap();
        drop(reader);
        let out = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"))
            .current_dir(dir.path())
            .args(common::maude_arg())
            .args(["--cert", "out.lean", flag, "T.spthy"])
            .stdout(std::process::Stdio::from(std::os::fd::OwnedFd::from(
                writer,
            )))
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{flag}: {err}");
        assert!(err.contains(diagnostic), "{flag}: {err}");
        assert_eq!(fs::read_to_string(&dest).unwrap(), "old output");
    }
}

#[test]
fn rejects_unrepresentable_models_before_publication() {
    if !common::maude_available() {
        return;
    }
    let dir = input();
    for (declaration, reason) in [
        (
            r#"lemma deep: exists-trace "Ex x #i. Go(x) @ i""#,
            "Lean theory declaration T.deep",
        ),
        (
            r#"lemma sig: exists-trace "Ex x #i. Go(x) @ i""#,
            "Lean theory declaration T.sig",
        ),
        (
            r#"restriction never_go: "All x #i. Go(x) @ i ==> F""#,
            "both declare T.never_go.deep",
        ),
        (
            "restriction R: \"All x #i. Go(x)@i ==> last(#i)\"",
            "last in restriction R",
        ),
        (
            "rule Internal: [ K(x) ] --[ KU(x) ]-> [ KD(x) ]",
            "internal KU or KD",
        ),
    ] {
        fs::write(
            dir.path().join("rules.splib"),
            format!("{RULE}\n{declaration}\n"),
        )
        .unwrap();
        let out = export(dir.path(), "out.lean", &["--prove=some_go", "-d=0"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains(reason), "{err}");
        assert!(!dir.path().join("out.lean").exists());
    }
}

#[test]
fn data_only_lemmas_do_not_declare_a_trace_statement() {
    if !common::maude_available() {
        return;
    }
    let dir = input();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory T begin
lemma deep: exists-trace "Ex #i. KU('x') @ i"
lemma sig: exists-trace "Ex #i. KU('y') @ i"
end"#,
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn subterm_witness_includes_every_lower_bound() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory Containers begin
rule R: [In(x)] --[Seen(x)]-> []
lemma container: exists-trace "Ex x #i. Seen(x)@i & 'c' << x & 'd' << x"
end"#,
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    let deduction = module
        .lines()
        .find(|line| line.trim_start().starts_with(".send "))
        .unwrap();
    assert!(
        deduction.contains(".pub \"c\"") && deduction.contains(".pub \"d\""),
        "{deduction}"
    );
}

#[test]
fn internal_knowledge_witness_is_an_annotated_statement_only() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory T begin
rule Issue: [Fr(~x)] --[Seen(~x)]-> [Out(~x)]
lemma known: exists-trace "Ex x #i #j. KU(x)@i & Seen(x)@j"
end"#,
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(module.contains("WitnessOnAnnotations"));
    assert!(module.contains("#print axioms «T».Certified.«known».annotated"));
    assert!(!module.contains("«known».certified"));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains(
            "  known: «T».Certified.«known».annotated\n    note: states WitnessOnAnnotations"
        ) && err.contains("it does not state Holds on the trace semantics"),
        "{err}"
    );
    assert!(!String::from_utf8_lossy(&out.stdout).contains("Lean declarations"));
}

#[test]
fn warnings_precede_certificate_errors_and_are_reported_once() {
    if !common::maude_available() {
        return;
    }
    let dir = input();
    fs::write(
        dir.path().join("rules.splib"),
        format!("{RULE}\nrule Other: [] --> [ Out(z) ]\n"),
    )
    .unwrap();
    let topic = "Unbound variables";
    for (dest, flags, success, message) in [
        (
            "out.lean",
            &["--prove=missing"][..],
            false,
            "unknown lemma missing",
        ),
        ("missing/out.lean", &[][..], false, "cannot write"),
        ("out.lean", &[][..], true, "Wrote out.lean"),
    ] {
        let out = export(dir.path(), dest, flags);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), success, "{err}");
        let (_, after) = err
            .split_once(topic)
            .expect("missing wellformedness report");
        assert!(after.contains(message), "{err}");
        assert!(!after.contains(topic));
        assert!(!String::from_utf8_lossy(&out.stdout).contains(topic));
    }

    let out = export(dir.path(), "strict.lean", &["--quit-on-warning"]);
    assert!(!out.status.success());
    assert!(!dir.path().join("strict.lean").exists());
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).matches(topic).count(),
        1
    );
    assert!(!String::from_utf8_lossy(&out.stderr).contains(topic));
}

#[test]
fn dh_convergence_is_required_only_for_graph_evidence() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory CheckDH begin
builtins: diffie-hellman
functions: f/1, g/1
equations: f(x) = g(x)
rule Step: [Fr(~k)] --[Seen(~k)]-> []
lemma once: "All k #i #j. Seen(k) @i & Seen(k) @j ==> #i = #j"
lemma active: exists-trace "Ex k #i. Seen(k) @i"
end"#,
    )
    .unwrap();

    let trace = export(dir.path(), "out.lean", &["--prove=active"]);
    assert!(
        trace.status.success(),
        "{}",
        String::from_utf8_lossy(&trace.stderr)
    );
    let path = dir.path().join("out.lean");
    let module = fs::read_to_string(&path).unwrap();
    assert!(module.contains("«active».certified"));
    assert!(!module.contains("DH.sigDHB"));

    let all = export(dir.path(), "out.lean", &[]);
    assert!(!all.status.success());
    assert!(String::from_utf8_lossy(&all.stderr).contains("subterm-convergent equations"));
    assert_eq!(fs::read_to_string(path).unwrap(), module);
}

#[test]
fn action_guards_use_the_active_configuration() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let theory = r#"theory Conditional begin
functions: f/1, g/1
equations: f(x) = g(x)
rule Other: [] --[Other()]-> []
#ifdef ENABLE
rule Fire: [] --[Fire()]-> []
#endif
lemma impossible: exists-trace "Ex #i. Fire() @i"
lemma safety: "All #i. Fire() @i ==> F"
end"#;
    fs::write(dir.path().join("T.spthy"), theory).unwrap();
    // The checker takes the lemma's membership in the theory before the
    // quantifier and the decided absence check.
    let member = "«Conditional».«{}».deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) rfl (by decide +kernel)";
    for (flags, vacuous) in [(&[][..], true), (&["-D=ENABLE"][..], false)] {
        let out = export(dir.path(), "out.lean", flags);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
        assert_eq!(module.contains("import TamarinCertCore.Vacuity"), vacuous);
        assert!(!module.contains("namespace Tamarin.Cert.Vacuity"));
        for (theorem, lemma) in [("noTrace", "impossible"), ("holds", "safety")] {
            let call = format!(
                "Tamarin.Cert.Vacuity.{theorem} _root_.«Conditional».deep _root_.{}",
                member.replace("{}", lemma)
            );
            assert_eq!(module.contains(&call), vacuous, "{call}");
        }
        assert_eq!(module.contains("«safety».attack"), !vacuous);
    }

    // The Lean check refuses formulas naming KU or KD, and such lemmas are
    // not members of the theory: a guard on them never proposes vacuity.
    fs::write(
        dir.path().join("T.spthy"),
        theory.replace(
            "\nend",
            "\nlemma known: \"All x #i. Fire() @i & KU(x) @i ==> F\"\nend",
        ),
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(!module.contains("Tamarin.Cert.Vacuity"));
    assert!(module.contains("«Conditional».Certified.«known».annotated"));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("  safety: «Conditional».«safety».certified\n  known: «Conditional».Certified.«known».annotated\n    note: states HoldsOnAnnotations"),
        "{err}"
    );
}

#[test]
fn closed_knowledge_searches_preserve_polarity_and_scope() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory Dual begin
lemma prior:
  "All x y #i. KU(<x,y>) @ i ==> Ex #j. KU(x) @ j & j < i"
lemma missing: exists-trace
  "Ex x y #i. KU(<x,y>) @ i & not (Ex #j. KU(x) @ j & j < i)"
end
"#,
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{err}");
    assert!(
        err.contains("HoldsOnAnnotations for the universal negation"),
        "{err}"
    );
    let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(module.contains("Lemma := _root_.«Dual».«prior».deep"));
    assert!(module
        .contains("Lemma := _root_.Tamarin.Cert.universalNegation _root_.«Dual».«missing».deep"));
    assert!(module.contains("«Dual».Certified.«missing».annotated"));
    assert!(!module.contains(".noTrace"));
}

#[test]
fn knowledge_restrictions_limit_the_scope_of_every_claim() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory Restricted begin
restriction hidden: "All #i. KU('a') @ i ==> F"
lemma reveal: exists-trace "Ex #i. K('a') @ i"
end
"#,
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{err}");
    assert!(
        err.contains("HoldsOnRestrictedAnnotations for the universal negation"),
        "{err}"
    );
    let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(module.contains("set_option tamarin.graphData true"));
    assert!(module.contains("«Restricted».Certified.«reveal».annotated"));
    assert!(!module.contains("TraceResult"));
    assert!(!module.contains(".noTrace"));
}

#[test]
fn accountability_obligations_are_named_with_their_scope() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory Acc begin
rule R: [] --[ Flag($p), Corrupted($p) ]-> []
test blame: "Ex #i. Flag(p) @ i"
lemma audit: blame accounts for "not Ex p #i. Flag(p) @ i"
lemma audit_extra: blame accounts for "not Ex p #i. Flag(p) @ i"
rule Accept: [ In(x) ] --[ Accepted(x) ]-> []
lemma annotated [sources]: "All x #i. Accepted(x) @ i ==> (Ex #j. KU(x) @ j & j < i)"
lemma plain: exists-trace "Ex p #i. Flag(p) @ i"
end"#,
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{err}");
    // The console verdicts keep their form; stderr says what Lean states.
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("  audit_blame_suff (exists-trace): verified"));
    assert!(!stdout.contains("Lean declarations"));
    let (_, summary) = err.split_once("Lean declarations:\n").expect("summary");
    assert!(summary.contains("Accountability and the RP condition remain unproved."));
    assert!(summary.contains("«Acc».Certified.«annotated».annotated"));
    assert!(summary.contains("HoldsOnAnnotations"));
    for name in [
        "audit_blame_suff",
        "audit_verif_empty",
        "audit_extra_verif_empty",
        "audit_blame_single",
    ] {
        assert!(
            summary.contains(&format!("  {name}: «Acc».«{name}».certified\n")),
            "{summary}"
        );
    }
    assert!(summary.contains("  plain: «Acc».«plain».certified\n"));
    assert!(!summary.contains("plain: «Acc».«plain».certified\n    note"));
}

#[test]
fn union_of_inputs_cannot_reveal_a_hidden_name() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    // The symbolic earlier KU(x), KU(y) at Union do not give an origin
    // for the hidden name. Release provides a genuine projection as a control.
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory T begin
builtins: multiset
rule Keep: [ Fr(~s) ] --[ Sec(~s) ]-> [ ]
rule Release: [ Fr(~a), Fr(~b) ] --[ Sent(~a) ]-> [ Out(~a + ~b) ]
rule Union: [ In(x), In(y) ] --> [ Out(x + y) ]
lemma leaks: exists-trace "Ex s #i #j. Sec(s)@i & K(s)@j"
lemma secret: "All s #i #j. Sec(s)@i & K(s)@j ==> F"
lemma gets: exists-trace "Ex a #i #j. Sent(a)@i & K(a)@j"
end
"#,
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let verdicts = String::from_utf8_lossy(&out.stdout);
    assert!(verdicts.contains("leaks (exists-trace): falsified - no trace found"));
    assert!(verdicts.contains("secret (all-traces): verified"));
    assert!(verdicts.contains("gets (exists-trace): verified"));
    let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(module.contains("«leaks».noTrace"));
    assert!(module.contains("«secret».certified"));
    assert!(module.contains("«gets».certified"));
}

#[test]
fn flags_must_round_trip_as_individual_definitions() {
    let dir = input();
    for flag in ["-D=A B", "-D=A,B", "-D=A\tB"] {
        let out = export(dir.path(), "out.lean", &[flag]);
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("separate -D=NAME"));
        assert!(!dir.path().join("out.lean").exists());
    }
}

#[test]
fn numeric_graphs_include_their_dependencies_and_keep_direct_claims_small() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory T begin
builtins: natural-numbers
rule Issue: [ Fr(~x), In(%n) ] --[ Issue(~x, %n %+ %1) ]-> []
lemma unique [reuse]:
  "All x %n %m #i #j. Issue(x, %n) @i & Issue(x, %m) @j ==> #i = #j"
lemma hidden:
  "All x %n #i. Issue(x, %n) @i ==> not (Ex #j. KU(x) @j)"
end"#,
    )
    .unwrap();
    for (lemma, graph) in [("unique", false), ("hidden", true)] {
        let out = export(dir.path(), "out.lean", &[&format!("--prove={lemma}")]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let text = fs::read_to_string(dir.path().join("out.lean")).unwrap();
        assert!(text.contains("«unique».certified"));
        assert_eq!(text.contains("Proof records in certificate format"), graph);
        assert_eq!(text.contains("Evidence.of_numeric"), graph);
        assert_eq!(text.contains("«hidden».annotated"), graph);
    }
}

#[test]
fn numeric_proof_goals_can_require_deduction_even_for_ordinary_claims() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        include_str!("fixtures/certify/TraceChain.spthy"),
    )
    .unwrap();
    for (lemma, origin, reuse) in [
        ("unique", false, false),
        ("direct", false, true),
        ("origin", true, false),
        ("corollary", true, true),
    ] {
        let out = export(
            dir.path(),
            "out.lean",
            &[&format!("--prove={lemma}"), "--quit-on-warning"],
        );
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let text = fs::read_to_string(dir.path().join("out.lean")).unwrap();
        assert!(text.contains("«unique».certified"));
        assert_eq!(text.contains("Evidence.of_numeric"), origin || reuse);
        assert_eq!(text.contains("«origin».certified"), origin);
        assert!(!text.contains("«origin».annotated"));
        assert_eq!(text.contains("holds_of_trace_reuse"), reuse);
        if lemma == "direct" {
            assert!(text.contains("«unique».certified.result).onRepresentations"));
        }
        if lemma == "corollary" {
            assert!(text.contains("«origin».certified.result).onRepresentations"));
            assert!(!text.contains("«corollary».no hci"));
            // Selecting hidden also makes origin a mandatory graph.
            // The same source-free corollary must retain its evidence.
            let all = export(dir.path(), "all.lean", &["--prove", "--quit-on-warning"]);
            assert!(
                all.status.success(),
                "{}",
                String::from_utf8_lossy(&all.stderr)
            );
            let text = fs::read_to_string(dir.path().join("all.lean")).unwrap();
            assert!(text.contains("«hidden».annotated"));
            assert!(text.contains("«origin».certified.result).onRepresentations"));
            assert!(text.contains("«corollary».certified.result).onRepresentations"));
        }
    }
}

#[test]
fn numeric_knowledge_restrictions_use_graph_evidence() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory T begin
builtins: natural-numbers
rule R: [Fr(~x)] --[Seen(~x)]-> [Out(~x)]
restriction internal: "All x #i. KU(x)@i ==> KU(x)@i"
lemma unique: "All x #i #j. Seen(x)@i & Seen(x)@j ==> #i = #j"
end"#,
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(text.contains("«unique».annotated"));
    assert!(!text.contains("«unique».certified"));
}

#[test]
fn checks_requested_lemma_shapes_and_preserves_previous_output() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("out.lean");
    fs::write(&path, "old output").unwrap();
    for (sig, item, reason) in [
        (
            "",
            r#"lemma bad: "All x #i. KD(x)@i ==> F""#,
            "KD in lemma bad",
        ),
        (
            "",
            r#"lemma bad: exists-trace "Ex x #i. Seen(x)@i & last(i)""#,
            "last in lemma bad",
        ),
        (
            "",
            r#"lemma bad: exists-trace "Ex x #i #j. KU(x)@i & Seen(x)@j & #j < #i""#,
            "explicit KU graph replay requires ground messages, time quantifiers and standard deduction rules",
        ),
        (
            "",
            "lemma bogus [reuse]: \"All x #i. Seen(x)@i ==> F\"\nlemma uses: \"All x #i #j. Seen(x)@i & Seen(x)@j ==> #i = #j\"",
            "cannot certify uses: its proof may assume lemma bogus ([reuse] or [sources]), which is not certified by a proof log in this module: it is falsified",
        ),
    ] {
        fs::write(
            dir.path().join("T.spthy"),
            format!(
                "theory T begin\n{sig}\nrule R: [Fr(~x)] --[Seen(~x)]-> [Out(~x)]\n{item}\nend"
            ),
        )
        .unwrap();
        let out = export(dir.path(), "out.lean", &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && err.contains(reason),
            "{item}: {err}"
        );
        assert_eq!(fs::read_to_string(&path).unwrap(), "old output");
    }
}

#[test]
fn standalone_marks_shape_clashes_for_lean() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory T begin
builtins: multiset
functions: f/1
rule Gen: [ Fr(~s) ] --[ Secret(~s) ]-> [ Out(fst(<f(~s), 'c'>) ++ 'c') ]
lemma secret: "All s #i. Secret(s) @ i ==> not (Ex #j. K(s) @ j)"
end"#,
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(module.contains(r#""clash":true"#));
    assert!(!module.contains(r#""clash":{"#));
}

#[test]
fn prepared_tables_follow_the_ordered_reuse_dependencies() {
    if !common::maude_available() {
        return;
    }
    let dir = input();
    let formula = r#""All x #i #j. Go(x) @ i & Go(x) @ j ==> #i = #j""#;
    let theory = format!(
        r#"theory T begin
{RULE}
lemma one: {formula}
lemma two [reuse]: {formula}
lemma three: {formula}
lemma four: {formula}
end
"#
    );
    fs::write(dir.path().join("T.spthy"), theory).unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert_eq!(text.matches("def prepared").count(), 2);
    for (name, last) in [("one", 1), ("two", 1), ("three", 3), ("four", 3)] {
        assert!(text.contains(&format!(
            "prepared{last}.run «T».Certified.«{name}».built.2.2"
        )));
    }
}

#[cfg(unix)]
#[test]
fn outputs_follow_the_umask_and_keep_an_existing_mode() {
    use std::os::unix::fs::PermissionsExt;
    if !common::maude_available() {
        return;
    }
    let dir = input();
    let mode = |file: &Path| fs::metadata(file).unwrap().permissions().mode() & 0o7777;
    let run = |args: &[&str]| {
        let out = Command::new("sh")
            .current_dir(dir.path())
            .args(["-c", "umask 027 && exec \"$@\"", "sh"])
            .arg(env!("CARGO_BIN_EXE_tamarin-rs"))
            .args(common::maude_arg())
            .args(args)
            .output()
            .expect("spawn tamarin-rs");
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    };
    run(&["--cert", "new.lean", "T.spthy", "--prove=some_go"]);
    assert_eq!(mode(&dir.path().join("new.lean")), 0o640);

    let old = dir.path().join("old.lean");
    fs::write(&old, "old output").unwrap();
    fs::set_permissions(&old, fs::Permissions::from_mode(0o604)).unwrap();
    run(&["--cert", "old.lean", "T.spthy", "--prove=some_go"]);
    assert_ne!(fs::read_to_string(&old).unwrap(), "old output");
    assert_eq!(mode(&old), 0o604);
}

#[test]
fn public_constants_use_lean_string_escapes() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    // A combining mark, two control characters and a backslash. Rust's
    // `{:?}` spells them `\u{301}`, `\u{1b}`, `\u{7f}`, which Lean rejects.
    fs::write(
        dir.path().join("T.spthy"),
        "theory Ctl begin\nrule R1: [] --[]-> [ St('e\u{301}\u{1b}\u{7f}\\x') ]\nrule R2: [ St(x) ] --[ A(x) ]-> [ ]\nlemma ex_a: exists-trace \"Ex x #i. A(x) @ i\"\nend\n",
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(
        module.contains(".pub \"e\u{301}\\x1b\\x7f\\\\x\""),
        "{module}"
    );
    assert!(!module.contains("\\u{"));
}

#[test]
fn input_only_checks_precede_the_proof_search() {
    if !common::maude_available() {
        return;
    }
    let dir = input();
    let xor = "theory T begin\nbuiltins: xor\nrule R: [Fr(~x)] --[Go(~x)]-> [Out(~x)]\nlemma a: \"All x #i. Go(x)@i ==> not (Ex #j. K(x)@j)\"\nend\n";
    let natural_xor = xor.replace("builtins: xor", "builtins: natural-numbers, xor");
    let internal = format!("{RULE}\nrule Internal: [ K(x) ] --[ KU(x) ]-> [ KD(x) ]\n");
    for (dest, theory, rules, reason) in [
        ("out.lean", xor, RULE, "XOR"),
        ("out.lean", natural_xor.as_str(), RULE, "XOR"),
        ("out.lean", THEORY, internal.as_str(), "internal KU or KD"),
        (
            "rules.splib",
            THEORY,
            RULE,
            "cannot overwrite an input file",
        ),
    ] {
        fs::write(dir.path().join("T.spthy"), theory).unwrap();
        fs::write(dir.path().join("rules.splib"), rules).unwrap();
        let out = export(dir.path(), dest, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains(reason), "{err}");
        // No verdicts and no source saturation: the search never started.
        assert!(out.stdout.is_empty(), "{reason}");
        assert!(!err.contains("Saturating Sources"), "{err}");
        assert!(!dir.path().join("out.lean").exists());
        assert_eq!(
            fs::read_to_string(dir.path().join("rules.splib")).unwrap(),
            rules
        );
    }
}

#[test]
fn unfinishable_lemmas_have_no_certificate() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        include_str!("fixtures/certify/Unfinishable.spthy"),
    )
    .unwrap();
    let path = dir.path().join("out.lean");
    fs::write(&path, "old output").unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "{err}");
    for (name, quantifier) in [
        ("hidden_subterm", "all-traces"),
        ("hidden_subterm_exists", "exists-trace"),
        ("exhausted", "all-traces"),
    ] {
        assert!(
            stdout.contains(&format!(
                "{name} ({quantifier}): analysis cannot be finished"
            )),
            "{stdout}"
        );
        assert!(
            err.contains(&format!("{name}: analysis cannot be finished")),
            "{err}"
        );
    }
    assert!(!err.contains("Lean declarations"));
    assert_eq!(fs::read_to_string(path).unwrap(), "old output");
}

#[test]
fn natural_replay_uses_the_signature_even_without_natural_variables() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory T begin
builtins: natural-numbers
rule R: [Fr(~x)] --[Seen(~x)]-> [Out(~x)]
lemma unique: "All x #i #j. Seen(x)@i & Seen(x)@j ==> #i = #j"
end"#,
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(module.contains("Tamarin.Cert.NatReplay.sound"));
    assert!(module.contains("Tamarin.Cert.RuleInvariant.sound"));
}

#[test]
fn failed_exports_still_report_every_verdict() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        r#"theory T begin
builtins: hashing
rule R: [Fr(~x)] --[Seen(~x)]-> []
rule Recv: [ In(x) ] --[ Recv(x) ]-> []
lemma first: exists-trace "Ex x #i. Seen(x)@i"
lemma bad: exists-trace "Ex n x #i #j. Seen(n)@i & Recv(x)@j & n << x"
lemma last: "All x #i. Seen(x)@i ==> Ex #j. Seen(x)@j"
lemma worse: "All n x #i #j. Seen(n)@i & Recv(x)@j ==> not (n << x)"
end"#,
    )
    .unwrap();
    let path = dir.path().join("out.lean");
    fs::write(&path, "old output").unwrap();
    let out = export(dir.path(), "out.lean", &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    // Every lemma that cannot be exported is named, not only the first.
    assert!(
        !out.status.success()
            && err.contains(
                "cannot certify 2 lemmas:\n  bad: analysis cannot be finished\n  worse: analysis cannot be finished"
            ),
        "{err}"
    );
    assert!(!err.contains("Lean declarations"));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let (theory, summary) = stdout.split_once("summary of summaries:").expect("summary");
    assert!(!theory.contains("theory T"), "{stdout}");
    for verdict in [
        "first (exists-trace): verified",
        "bad (exists-trace): analysis cannot be finished",
        "last (all-traces): verified",
        "worse (all-traces): analysis cannot be finished",
    ] {
        assert!(summary.contains(verdict), "{stdout}");
    }
    assert_eq!(fs::read_to_string(&path).unwrap(), "old output");
}

#[test]
fn graph_subterms_export_numeric_store_inferences() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    for guard in ["(%1 << %n)", "not (%n << %1)", "not (%1 << %n)"] {
        let input = format!(
            r#"theory T begin
builtins: natural-numbers
rule Issue: [ Fr(~x), In(%n) ] --[ Issue(~x, %n %+ %1) ]-> []
lemma hidden:
  "All x %n #i. Issue(x, %n) @i & {guard} ==> not (Ex #j. KU(x) @j)"
end"#
        );
        fs::write(dir.path().join("T.spthy"), input).unwrap();
        let out = export(dir.path(), "out.lean", &["--prove"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{guard}: {err}");
        let path = dir.path().join("out.lean");
        let module = fs::read_to_string(&path).unwrap();
        assert!(module.contains("HoldsOnAnnotations"));
        if guard == "not (%1 << %n)" {
            assert!(module.contains(r#""equal":[["#));
        }
        fs::remove_file(path).unwrap();
    }
}

#[test]
fn graph_subterms_export_negative_constraints_as_disequalities() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        include_str!("fixtures/certify/SubtermExclusion.spthy"),
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &["--prove", "--quit-on-warning"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(module.contains(r#""distinct":[["#));
}

#[test]
fn graph_subterms_export_forced_equalities() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        include_str!("fixtures/certify/SubtermEquality.spthy"),
    )
    .unwrap();
    let out = export(dir.path(), "out.lean", &["--prove", "--quit-on-warning"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let module = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(module.contains(r#""equal":[["#));
}

#[test]
fn ordinary_proof_can_reuse_an_annotated_universal_premise() {
    if !common::maude_available() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("T.spthy"),
        include_str!("fixtures/certify/SharedTrace.spthy"),
    )
    .unwrap();
    let out = export(
        dir.path(),
        "out.lean",
        &["--prove=ordinary", "--quit-on-warning"],
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = fs::read_to_string(dir.path().join("out.lean")).unwrap();
    assert!(text.contains("holds_of_trace_reuse"));
    assert!(text.contains("«hidden».annotated (fun"));
    assert!(text.contains("«ordinary».certified"));
}
