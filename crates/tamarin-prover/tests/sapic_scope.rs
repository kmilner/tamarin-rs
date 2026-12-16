// Currently GPL 3.0; see README.md for licensing details.
// Derived from the upstream tamarin-prover sources referenced below.

//! Process call and binder checks for Theory/Sapic/Process.hs.

mod common;

#[test]
fn process_calls_check_capture_after_freshening() {
    if !common::maude_available() {
        return;
    }
    for (name, formal, action, diagnostic) in [
        ("matched", "x", "in(=x);", "CapturedEx CapturedIn x"),
        (
            "fresh",
            "pat_x",
            "new pat_x;",
            "CapturedEx CapturedNew pat_x",
        ),
        (
            "lookup",
            "pat_x",
            "lookup 'k' as pat_x in",
            "CapturedEx CapturedLookup pat_x",
        ),
        (
            "typed",
            "x",
            "in(x:bitstring);",
            "parameter x:bitstring of process P is bound again in its body",
        ),
    ] {
        let source = format!(
            "theory Call begin\nlet P({formal}) = {action} out({formal})\nprocess: P('a')\nend"
        );
        let (code, out, err) = common::run_raw("tamarin_sapic_scope", name, &source, &["-m=spthy"]);
        assert_eq!(code, 1, "{name}: {out}");
        assert!(err.contains(diagnostic), "{name}: {err}");
    }
}

#[test]
fn let_group_and_explicit_nesting_give_else_different_scopes() {
    if !common::maude_available() {
        return;
    }
    for (name, process, expected) in [
        ("group", "let x = 'a' y = 'b' in event Go(x,y) else K()", 1),
        (
            "nested",
            "let x = 'a' in (let y = 'b' in event Go(x,y) else K()) else K()",
            0,
        ),
    ] {
        let source =
            format!("theory LetScope begin\nlet K() = new x; out(x)\nprocess: {process}\nend");
        let (code, out, err) = common::run_raw(
            "tamarin_sapic_scope",
            name,
            &source,
            &["--quit-on-warning", "-d=0"],
        );
        assert_eq!(code, expected, "{name}: {out} {err}");
        assert_eq!(
            format!("{out}{err}").contains("Variable bound twice: x."),
            expected == 1
        );
    }
}

#[test]
fn nested_closed_calls_still_reject_repeated_local_binders() {
    if !common::maude_available() {
        return;
    }
    for (kind, binder) in [("new", "new x"), ("input", "in(x)")] {
        for (wrapper, params) in [("open", ""), ("closed", "()")] {
            let source = format!(
                "theory NestedClosedRebinding begin
                let C() = {binder}; {binder}; event Seen(x)
                let O{params} = C()
                process: O{params}
                end"
            );
            let (code, output, err) = common::run_raw(
                "tamarin_sapic_scope",
                &format!("{wrapper}_{kind}"),
                &source,
                &["--quit-on-warning"],
            );
            assert_eq!(code, 1, "{wrapper}/{kind}: {output}");
            assert!(
                output.contains("Variable bound twice") || err.contains("Variable bound twice"),
                "{wrapper}/{kind}: {output}\n{err}"
            );
        }
    }
}

#[test]
fn embedded_restriction_keeps_matched_parameter_free_under_shadowing() {
    if !common::maude_available() {
        return;
    }
    for (name, restriction, equality) in [
        ("plain", "All x #i. Seen(x) @ i ==> =x = x", "⇒ ('a' = x)"),
        (
            "matched_binder",
            "All #i =x. Seen(=x) @ i ==> =x = x",
            "⇒ (x = 'a')",
        ),
    ] {
        let source = format!(
            r#"theory Test begin
let P(x) = [] --[Seen(x), _restrict({restriction})]-> [B(x)]
process: event Seen('b'); P('a')
lemma reach: exists-trace "Ex #i. Seen('a') @ i"
end"#
        );
        let (code, out, err) = common::run_raw(
            "tamarin_sapic_scope",
            name,
            &source,
            &["--prove", "--quit-on-warning"],
        );
        assert_eq!(code, 0, "{out} {err}");
        assert!(out.contains(equality), "{out}");
        assert!(
            out.contains("reach (exists-trace): falsified - no trace found"),
            "{out}"
        );
    }
}

#[test]
fn saved_proofs_replay_with_generated_indices_above_u32() {
    if !common::maude_available() {
        return;
    }
    let source = r#"theory Test begin
process: new z.4294967295; event Seen(z.4294967295); out(z.4294967295)
lemma reach: exists-trace "Ex x #i. Seen(x) @ i"
end"#;
    let dir = tempfile::tempdir().unwrap();
    let saved = dir.path().join("saved.spthy");
    let output = format!("--output={}", saved.display());
    let (code, out, err) = common::run_raw(
        "tamarin_sapic_scope",
        "large",
        source,
        &["--prove", &output],
    );
    assert_eq!(code, 0, "{out} {err}");
    let proof = std::fs::read_to_string(&saved).unwrap();
    assert!(proof.contains("z.4294967296"), "{proof}");

    let (code, out, err) = common::run_binary(&[], &[&saved]);
    assert_eq!(code, 0, "{out} {err}");
    assert!(out.contains("reach (exists-trace): verified"), "{out}");
}
