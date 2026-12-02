//! Process-boundary tests: proved-only must not even probe a Maude executable.

use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Fixture {
    dir: PathBuf,
}

impl Fixture {
    fn new(theory: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "tamarin-native-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("input.spthy"), theory).unwrap();
        // The marker is a shell builtin, so it works even with an empty PATH.
        let trap = dir.join("maude");
        std::fs::write(
            &trap,
            format!(
                "#!/bin/sh\nprintf called > '{}'/called\nexit 91\n",
                dir.display()
            ),
        )
        .unwrap();
        std::fs::set_permissions(&trap, std::fs::Permissions::from_mode(0o755)).unwrap();
        Self { dir }
    }

    fn command(&self) -> Command {
        self.command_on("proved-only")
    }

    fn command_on(&self, backend: &str) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"));
        cmd.arg(format!("--algebra-backend={backend}"))
            .arg(format!("--with-maude={}", self.dir.join("maude").display()))
            .arg("--processors=2")
            .arg("--maude-processes=4")
            .env("PATH", "")
            .env_remove("TAM_RS_NATIVE_REFERENCE")
            .env_remove("TAM_RS_VARIANT_CHECK_WORK")
            .env_remove("TAM_RS_VARIANT_CHECK_SEARCH")
            .env_remove("TAM_RS_MAUDE_VARIANTS_WORK")
            .env_remove("TAM_RS_MAUDE_VARIANTS_FUEL")
            .env_remove("TAM_DBG_VARIANTS");
        cmd
    }

    fn run(&self, args: &[&str]) -> Output {
        let output = self
            .command()
            .args(args)
            .arg(self.dir.join("input.spthy"))
            .output()
            .unwrap();
        assert!(
            !self.dir.join("called").exists(),
            "proved-only invoked Maude"
        );
        output
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

const SIMPLE: &str = include_str!("fixtures/native_pairing.spthy");

/// A build with lean-unification runs on native when no backend is named:
/// it needs no Maude (the one `--with-maude` names fails when started, and
/// `PATH` is empty) and prints what `--algebra-backend=native` prints.
/// `--maude-processes` does not start one either.
#[cfg(feature = "lean-unification")]
#[test]
fn native_is_the_default_backend() {
    let fixture = Fixture::new(SIMPLE);
    let prove = |backend: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_tamarin-rs"));
        if let Some(backend) = backend {
            command.arg(format!("--algebra-backend={backend}"));
        }
        let output = command
            .arg(format!(
                "--with-maude={}",
                fixture.dir.join("maude").display()
            ))
            .args(["--processors=2", "--maude-processes=4", "--prove"])
            .arg(fixture.dir.join("input.spthy"))
            .env("PATH", "")
            .output()
            .unwrap();
        assert!(
            !fixture.dir.join("called").exists(),
            "{backend:?} invoked Maude"
        );
        let (code, stdout, error) = outcome(&output);
        assert_eq!(code, Some(0), "{backend:?}: {stdout}\n{error}");
        stdout
    };
    let default = prove(None);
    assert!(
        default.contains("Maude version not used (native)"),
        "{default}"
    );
    assert_eq!(default, prove(Some("native")));
}

#[cfg(feature = "lean-unification")]
#[test]
fn reference_proves_mixed_subterm_and_reducible_ground_equations_with_dh() {
    let fixture = Fixture::new(include_str!("fixtures/native_mixed_subterms.spthy"));
    let output = fixture
        .command()
        .env("TAM_RS_NATIVE_REFERENCE", "1")
        .args(["--processors", "1"])
        .arg("--prove")
        .arg(fixture.dir.join("input.spthy"))
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        stdout.contains("recovered (exists-trace): verified"),
        "{stdout}"
    );
    assert!(!stdout.contains("wellformedness check failed"), "{stdout}");
    assert!(!fixture.dir.join("called").exists());
}

#[cfg(feature = "lean-unification")]
#[test]
fn user_equation_chain_and_pairing_prove_both_traces_without_maude() {
    let fixture = Fixture::new(include_str!("fixtures/native_user_equations_pairing.spthy"));
    for reference in ["0", "1"] {
        let output = fixture
            .command()
            .env("TAM_RS_NATIVE_REFERENCE", reference)
            .arg("--prove")
            .arg(fixture.dir.join("input.spthy"))
            .output()
            .unwrap();
        assert!(!fixture.dir.join("called").exists());
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success(),
            "{stdout}\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        for lemma in ["specialized", "open_case"] {
            assert!(
                stdout.contains(&format!("{lemma} (exists-trace): verified")),
                "{stdout}"
            );
        }
        assert!(!stdout.contains("wellformedness check failed"), "{stdout}");
    }
}

/// On a table the certifier does not accept, proved-only uses the family of
/// the contract export of Maude's listings only after the Lean certificate
/// checker accepted it: it counts as assumed, never as native Rust. A family
/// that does not fit in the checker's work bound stops the run, with the
/// checker's reason, instead of being used, and the bound changes no result
/// otherwise.
#[cfg(feature = "lean-unification")]
#[test]
fn the_checked_listing_counts_as_assumed_and_a_refused_one_stops_the_run() {
    let fixture = Fixture::new(include_str!("fixtures/native_user_equations_pairing.spthy"));
    let run = |work: Option<&str>| {
        let mut command = fixture.command();
        if let Some(work) = work {
            command.env("TAM_RS_VARIANT_CHECK_WORK", work);
        }
        let output = command
            .env("TAM_ALGEBRA_STATS", "1")
            .args(["--processors", "1"])
            .arg("--prove")
            .arg(fixture.dir.join("input.spthy"))
            .output()
            .unwrap();
        assert!(!fixture.dir.join("called").exists());
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        let results: Vec<String> = stdout
            .lines()
            .filter(|line| line.contains("(exists-trace)") || line.contains("(all-traces)"))
            .map(str::to_owned)
            .collect();
        // Fresh answers by origin, and the families the contract export
        // listed, summed over the sessions of the run.
        let mut seen = std::collections::BTreeMap::new();
        let mut listed = 0;
        for line in stderr.lines() {
            if let Some(row) = line.strip_prefix("[ALGEBRA_PROVENANCE] variants fresh: ") {
                for cell in row.split(' ') {
                    if let Some((name, count)) = cell.split_once('=') {
                        *seen.entry(name.to_owned()).or_insert(0u64) +=
                            count.parse::<u64>().unwrap();
                    }
                }
            } else if let Some(row) = line.strip_prefix("[VARIANT_ROUTES] proved_maude_listing=") {
                listed += row.parse::<u64>().unwrap();
            }
        }
        (output.status.success(), results, seen, listed, stderr)
    };
    let (ok, results, seen, listed, stderr) = run(None);
    assert!(ok, "{stderr}");
    assert!(!results.is_empty(), "{stderr}");
    assert!(listed > 0, "{stderr}");
    assert!(seen["assumed"] > 0, "{seen:?}");
    assert_eq!(seen["native_rust"], 0, "{seen:?}");

    // Without a bound the checker accepts the same families.
    let (ok, unbounded, seen, _, stderr) = run(Some("0"));
    assert!(ok, "{stderr}");
    assert_eq!(unbounded, results);
    assert_eq!(seen["native_rust"], 0, "{seen:?}");

    // A bound of one position admits no family of this theory.
    let (ok, refused, _, _, stderr) = run(Some("1"));
    assert!(!ok, "{stderr}");
    assert!(refused.is_empty(), "{refused:?}");
    for part in [
        "no in-process route lists the variants of ",
        " on --algebra-backend=proved-only: the certificate checker did not accept the listing",
        "variants not certified: out of budget",
        "--algebra-backend=maude computes them with Maude",
    ] {
        assert!(stderr.contains(part), "{part}: {stderr}");
    }

    let fixture = Fixture::new(SIMPLE);
    let output = fixture
        .command()
        .env("TAM_RS_VARIANT_CHECK_WORK", "some")
        .arg("--prove")
        .arg(fixture.dir.join("input.spthy"))
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("TAM_RS_VARIANT_CHECK_WORK"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// The search bound of the variant certificate checker
/// (`TAM_RS_VARIANT_CHECK_SEARCH`), on the production path that reaches it:
/// proved-only submits the contract export's family on a table the certifier
/// refuses (this theory's) to the checker. A bound of one search step stops
/// the checker on the first family it is given, and the run stops with the
/// checker's reason; the family is neither used nor dropped in silence. With
/// the default bound, and with none, the same run proves the same results
/// from checked families.
#[cfg(feature = "lean-unification")]
#[test]
fn the_variant_checkers_search_bound_stops_the_run_and_the_default_does_not() {
    let fixture = Fixture::new(include_str!("fixtures/native_user_equations_pairing.spthy"));
    let run = |search: Option<&str>| {
        let mut command = fixture.command();
        if let Some(search) = search {
            command.env("TAM_RS_VARIANT_CHECK_SEARCH", search);
        }
        let output = command
            .env("TAM_ALGEBRA_STATS", "1")
            .args(["--processors", "1"])
            .arg("--prove")
            .arg(fixture.dir.join("input.spthy"))
            .output()
            .unwrap();
        assert!(!fixture.dir.join("called").exists());
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        let results: Vec<String> = stdout
            .lines()
            .filter(|line| line.contains("(exists-trace)") || line.contains("(all-traces)"))
            .map(str::to_owned)
            .collect();
        // Fresh variant answers that count as assumed: the checked families.
        let assumed: u64 = stderr
            .lines()
            .filter_map(|line| line.strip_prefix("[ALGEBRA_PROVENANCE] variants fresh: "))
            .flat_map(|row| row.split(" | ").next().unwrap_or("").split(' '))
            .filter_map(|cell| cell.strip_prefix("assumed="))
            .map(|count| count.parse::<u64>().unwrap())
            .sum();
        (output.status.success(), results, assumed, stderr)
    };
    let (ok, results, assumed, stderr) = run(None);
    assert!(ok, "{stderr}");
    assert!(!results.is_empty(), "{stderr}");
    assert!(assumed > 0, "{stderr}");
    assert!(!stderr.contains("out of budget"), "{stderr}");

    let (ok, unbounded, assumed, stderr) = run(Some("0"));
    assert!(ok, "{stderr}");
    assert_eq!(unbounded, results);
    assert!(assumed > 0, "{stderr}");

    let (ok, stopped, _, stderr) = run(Some("1"));
    assert!(!ok, "{stderr}");
    assert!(stopped.is_empty(), "{stopped:?}");
    assert!(
        stderr.contains(
            "out of budget: one Lean variant check was stopped after 1 search steps and \
             decided nothing (TAM_RS_VARIANT_CHECK_SEARCH sets the bound, 0 removes it)"
        ),
        "{stderr}"
    );

    let fixture = Fixture::new(SIMPLE);
    let output = fixture
        .command()
        .env("TAM_RS_VARIANT_CHECK_SEARCH", "some")
        .arg("--prove")
        .arg(fixture.dir.join("input.spthy"))
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("TAM_RS_VARIANT_CHECK_SEARCH: expected a number of search steps"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// The marker theory's `merge(red, red) = red` is not AC-coherent, so the
/// contract export of Maude's listings gives up on every request, and says
/// why. No other in-process route lists variants, so native and proved-only
/// alike stop the run with an error that names the request, the backend and
/// the reason, and points at the Maude backend. The theory's AC Coherence
/// warning is printed on stderr before the error, and no proof is printed.
#[cfg(feature = "lean-unification")]
#[test]
fn the_ac_marker_theory_stops_native_and_proved_only_with_the_coherence_error() {
    let fixture = Fixture::new(include_str!("fixtures/native_ac_marker_trace.spthy"));
    let count = |stderr: &str, key: &str| {
        stderr
            .lines()
            .filter_map(|line| line.strip_prefix("[ALGEBRA_STATS] "))
            .flat_map(|line| line.split(' '))
            .filter_map(|cell| cell.split_once('='))
            .filter(|(name, _)| *name == key)
            .map(|(_, count)| count.parse::<u64>().unwrap())
            .sum::<u64>()
    };
    for backend in ["native", "proved-only"] {
        let output = fixture
            .command_on(backend)
            // The old name of TAM_ALGEBRA_STATS, which is still read.
            .env("TAM_MAUDE_CACHE_STATS", "1")
            .args(["--processors=1", "--prove"])
            .arg(fixture.dir.join("input.spthy"))
            .output()
            .unwrap();
        assert!(
            !fixture.dir.join("called").exists(),
            "{backend} invoked Maude"
        );
        let (code, stdout, error) = outcome(&output);
        assert_ne!(code, Some(0), "{backend}: {stdout}\n{error}");
        assert!(!stdout.contains("verified"), "{backend}: {stdout}");
        assert!(!stdout.contains("falsified"), "{backend}: {stdout}");
        for part in [
            format!(
                "error: {backend} algebra backend failed: no in-process route lists the \
                 variants of "
            ),
            format!(
                " on --algebra-backend={backend}: the proved export of Maude's variant listings \
                 gave up: the equations are not AC-coherent"
            ),
            "No incomplete set of variants was used; --algebra-backend=maude computes them with \
             Maude"
                .to_owned(),
        ] {
            assert!(error.contains(&part), "{backend}: {part}: {error}");
        }
        assert!(!error.contains("Maude error"), "{backend}: {error}");
        let all = String::from_utf8_lossy(&output.stderr);
        let warning = all
            .find("AC Coherence Warning")
            .unwrap_or_else(|| panic!("{backend}: {all}"));
        assert!(warning < all.find("error:").unwrap(), "{backend}: {all}");
        let gave_up = count(&all, "maude_variants_proved_gave_up");
        assert!(gave_up > 0, "{backend}: {all}");
        assert_eq!(
            count(&all, "maude_variants_proved_gave_up_incoherent"),
            gave_up,
            "{backend}: {all}"
        );
        for key in [
            "maude_variants_proved",
            "maude_variants_refused",
            "maude_variants_declined",
        ] {
            assert_eq!(count(&all, key), 0, "{backend}: {key}: {all}");
        }
    }
}

/// On proved-only the constraint solver takes no normal-form verdict from
/// the Rust check `norm::go_nf`: every one is the proved normalizer's reply
/// compared with the term, on a certified table (Diffie-Hellman) and on one
/// the certifier does not accept (user equations, where the verdicts are
/// proved too, though reducts are not). The proofs are native's, which still
/// asks `go_nf`.
#[cfg(feature = "lean-unification")]
#[test]
fn proved_only_takes_no_normal_form_verdict_from_rust() {
    for theory in [
        include_str!("fixtures/native_dh_agreement.spthy"),
        include_str!("fixtures/native_user_equations_pairing.spthy"),
    ] {
        let fixture = Fixture::new(theory);
        let prove = |backend: &str| {
            let output = fixture
                .command_on(backend)
                .env("TAM_ALGEBRA_STATS", "1")
                .args(["--processors=1", "--prove"])
                .arg(fixture.dir.join("input.spthy"))
                .output()
                .unwrap();
            assert!(!fixture.dir.join("called").exists());
            let (code, stdout, error) = outcome(&output);
            assert_eq!(code, Some(0), "{backend}: {stdout}\n{error}");
            let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
            // The normal-form cells of the solver's tally: `go_nf`'s
            // verdicts, decided structurally or after asking the matcher.
            let go_nf: u64 = stderr
                .lines()
                .filter_map(|line| line.strip_prefix("[ALGEBRA_PROVENANCE] solver ("))
                .filter_map(|line| {
                    line.split(" | ")
                        .find(|part| part.starts_with("normal_form "))
                })
                .flat_map(|part| part.split(' ').skip(1))
                .filter_map(|cell| cell.split_once('='))
                .map(|(_, count)| count.parse::<u64>().unwrap())
                .sum();
            let asked: u64 = stderr
                .lines()
                .filter_map(|line| line.strip_prefix("[NORMAL_FORMS] proved_asked="))
                .map(|line| line.split(' ').next().unwrap().parse::<u64>().unwrap())
                .sum();
            let lines: Vec<String> = stdout
                .lines()
                .map(|line| line.replace("not used (native)", "not used (proved-only)"))
                .collect();
            (lines, go_nf, asked, stderr)
        };
        let (proved_only, rust, asked, stderr) = prove("proved-only");
        assert_eq!(rust, 0, "{stderr}");
        assert!(asked > 0, "{stderr}");
        let (native, rust, asked, stderr) = prove("native");
        assert!(rust > 0, "{stderr}");
        assert_eq!(asked, 0, "{stderr}");
        assert_eq!(native, proved_only);
    }
}

/// Rules with a destructor or an inverse above an exponentiation or an
/// exclusive-or of two received messages. The contract export of Maude's
/// listings lists their families, and the proofs are those of the Maude
/// backend. Where it gives up (here
/// after one question), no in-process route lists them: the run stops with
/// an error that names the term and the backend and points at the Maude
/// backend, without asking Maude, and nothing reaches stdout.
#[cfg(feature = "lean-unification")]
#[test]
fn rule_variants_come_from_the_contract_export_or_stop_the_run() {
    for theory in [
        include_str!("fixtures/native_folded_decryption.spthy"),
        include_str!("fixtures/native_folded_projection.spthy"),
        include_str!("fixtures/native_folded_inverse.spthy"),
    ] {
        let fixture = Fixture::new(theory);
        for backend in ["native", "proved-only"] {
            let output = fixture
                .command_on(backend)
                .arg("--prove")
                .arg(fixture.dir.join("input.spthy"))
                .output()
                .unwrap();
            let (code, stdout, stderr) = outcome(&output);
            assert_eq!(code, Some(0), "{backend}: {stdout}\n{stderr}");
            assert!(
                stdout.contains("reachable (exists-trace): verified (4 steps)"),
                "{backend}: {stdout}"
            );
            let output = fixture
                .command_on(backend)
                .env("TAM_RS_MAUDE_VARIANTS_WORK", "1")
                .arg("--prove")
                .arg(fixture.dir.join("input.spthy"))
                .output()
                .unwrap();
            let (code, stdout, stderr) = outcome(&output);
            assert_ne!(code, Some(0), "{backend}: {stdout}\n{stderr}");
            assert!(output.stdout.is_empty(), "{backend}: {stdout}");
            for part in [
                "no in-process route lists the variants of ".to_owned(),
                format!(" on --algebra-backend={backend}: the proved export of Maude's variant listings ran out of fuel or work"),
                "No incomplete set of variants was used; --algebra-backend=maude computes them with Maude".to_owned(),
            ] {
                assert!(stderr.contains(&part), "{backend}: {stderr}");
            }
            assert!(
                !fixture.dir.join("called").exists(),
                "{backend} invoked Maude"
            );
        }
    }
}

#[cfg(feature = "lean-unification")]
#[test]
fn proved_only_parse_only_never_probes_or_starts_maude() {
    let fixture = Fixture::new(SIMPLE);
    let output = fixture.run(&["--parse-only"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stdout}\n{stderr}");
    assert!(stdout.contains("NativePairing"), "{stdout}");
    assert!(!stderr.contains("Maude tool:"), "{stderr}");
    // It asks the Lean library nothing, so it does not name its build.
    assert!(!stderr.contains("tamarin-algebra "), "{stderr}");
}

#[cfg(feature = "lean-unification")]
#[test]
fn pairing_and_bilinear_proofs_complete_without_probing_or_starting_maude() {
    let nested = SIMPLE.replace(
        "rule Emit:",
        "rule NestedProjection:\n  [In(x)] --[ Seen(fst(snd(x))) ]-> []\n\nrule Emit:",
    );
    for (theory, lemma) in [
        (nested.as_str(), "reachable"),
        (SIMPLE, "reachable"),
        (
            include_str!("fixtures/native_joint_projections.spthy"),
            "projected",
        ),
        (
            include_str!("fixtures/native_commutative.spthy"),
            "recorded",
        ),
    ] {
        let fixture = Fixture::new(theory);
        let output = fixture.run(&["--prove"]);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{stdout}\n{stderr}");
        assert!(
            stdout.contains(&format!("{lemma} (exists-trace): verified (2 steps)")),
            "{stdout}"
        );
        assert!(
            stdout.contains("Maude version not used (proved-only)"),
            "{stdout}"
        );
        assert!(!stderr.contains("Maude tool:"), "{stderr}");
        // Which build of the Lean library answered, and that its proofs
        // were checked, on stderr only.
        let build = stderr
            .lines()
            .find(|line| line.starts_with("tamarin-algebra "))
            .unwrap_or_else(|| panic!("{stderr}"));
        if std::env::var_os("TAMARIN_ALGEBRA_SKIP_PROOFS").is_none() {
            assert!(build.ends_with(", proofs checked"), "{build}");
        }
        assert!(!stdout.contains("tamarin-algebra"), "{stdout}");
    }
}

#[cfg(feature = "lean-unification")]
#[test]
fn unsupported_theory_fails_without_publishing_proofs_or_output_files() {
    // Two rules for the same redex give distinct irreducible observations:
    // the equations are not confluent, the checker rejects the family the
    // contract export of Maude's listings lists on the premise that they
    // are, and the session stops.
    let fixture = Fixture::new(&SIMPLE.replace(
        "rule Emit:",
        "functions: pick/1\nequations: pick(<x,y>) = x, pick(<x,y>) = y\n\nrule Pick:\n  [In(x)] --[ Seen(pick(x)) ]-> []\n\nrule Emit:",
    ));
    let out_path = fixture.dir.join("result.spthy");
    let output = fixture.run(&["--prove", &format!("--output={}", out_path.display())]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{stdout}\n{stderr}");
    for part in [
        "no in-process route lists the variants of LIST(x, pick(x)) on \
         --algebra-backend=proved-only: the certificate checker did not accept the listing",
        "the equations may not be convergent or AC-coherent)",
        "--algebra-backend=maude computes them with Maude",
    ] {
        assert!(stderr.contains(part), "{stderr}");
    }
    assert!(!stdout.contains("verified"), "{stdout}");
    assert!(
        !out_path.exists(),
        "unsupported analysis published an output file"
    );
}

/// The Maude backend refuses a theory whose equations have a name constant
/// before it starts Maude, and names the backends that support it.
#[test]
fn the_maude_backend_refuses_a_name_constant_in_the_equations() {
    let fixture = Fixture::new(include_str!("fixtures/native_named_equation.spthy"));
    let output = fixture
        .command_on("maude")
        .arg("--prove")
        .arg(fixture.dir.join("input.spthy"))
        .output()
        .unwrap();
    let (code, stdout, _) = outcome(&output);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_ne!(code, Some(0), "{stdout}\n{stderr}");
    assert!(
        stderr.contains(
            "the equations have a name constant, which the Maude backend does not support"
        ),
        "{stderr}"
    );
    assert!(stderr.contains("--algebra-backend=native"), "{stderr}");
    assert!(
        !stdout.contains("verified") && !stdout.contains("falsified"),
        "{stdout}"
    );
}

/// An equation with a fresh name constant, `f(x, ~'c') = x`. The name is one
/// constant in the rewrite table, the module's equations and every variants
/// query, so each backend proves what depends on the equation and on `~'c'`
/// and `~'d'` being two names: the variant of `f(y, z)` that binds `z` to
/// `~'c'` (a name the query does not have) reads back as that name. Every
/// family of variants is the proved export's, used without the checker on
/// the certified table, and no Maude is started.
#[cfg(feature = "lean-unification")]
#[test]
fn a_name_constant_in_the_equations_is_one_name_on_every_route() {
    let fixture = Fixture::new(include_str!("fixtures/native_named_equation.spthy"));
    for backend in ["native", "proved-only"] {
        let output = fixture
            .command_on(backend)
            .env("TAM_ALGEBRA_STATS", "1")
            .arg("--prove")
            .arg(fixture.dir.join("input.spthy"))
            .output()
            .unwrap();
        assert!(
            !fixture.dir.join("called").exists(),
            "{backend} invoked Maude"
        );
        let (code, stdout, _) = outcome(&output);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(code, Some(0), "{backend}: {stdout}\n{stderr}");
        for verdict in [
            "hidden_stays_secret (all-traces): verified",
            "leaked_is_known (all-traces): falsified - found trace",
            "pair_without_knowing_z (exists-trace): verified",
            "pair_needs_z (all-traces): falsified - found trace",
        ] {
            assert!(stdout.contains(verdict), "{backend}: {verdict}\n{stdout}");
        }
        // The variant `z = ~'c'` of the rule `Check`.
        assert!(stdout.contains("z     = ~'c'"), "{backend}: {stdout}");
        let counters = |prefix: &str| -> std::collections::BTreeMap<String, u64> {
            let mut seen = std::collections::BTreeMap::new();
            for line in stderr.lines() {
                if let Some(row) = line.strip_prefix(prefix) {
                    let fresh = row.split(" | ").next().unwrap_or("");
                    for cell in fresh.split(' ') {
                        if let Some((name, count)) = cell.split_once('=') {
                            *seen.entry(name.to_owned()).or_insert(0) +=
                                count.parse::<u64>().unwrap();
                        }
                    }
                }
            }
            seen
        };
        // Every variant answer is the proved export's on the certified table.
        let variants = counters("[ALGEBRA_PROVENANCE] variants fresh: ");
        assert!(variants["proved"] > 0, "{backend}: {variants:?}");
        for origin in ["assumed", "native_rust", "shared_rust", "maude"] {
            assert_eq!(variants[origin], 0, "{backend}: {origin} {variants:?}");
        }
        assert!(
            stderr.contains("[ALGEBRA_PROVENANCE] rewrite table: certified"),
            "{backend}: {stderr}"
        );
        assert!(
            !stderr.contains("no in-process route lists the variants"),
            "{backend}: {stderr}"
        );
    }
}

/// The installation self-test compares against a Maude installation, so
/// proved-only refuses it before probing anything. Interactive mode is
/// supported: `crates/tamarin-server/tests/routes_proved_only_backend.rs` and
/// `scripts/interactive_backend_check.sh` drive it.
#[cfg(feature = "lean-unification")]
#[test]
fn proved_only_installation_self_test_is_explicitly_rejected_without_probing() {
    let fixture = Fixture::new(SIMPLE);
    let output = fixture.command().arg("test").output().unwrap();
    assert!(!fixture.dir.join("called").exists());
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr)
        .contains("the installation self-test is not yet supported"));
}

#[cfg(not(feature = "lean-unification"))]
#[test]
fn proved_only_mode_requires_the_lean_feature_before_probing() {
    let fixture = Fixture::new(SIMPLE);
    let output = fixture.run(&["--prove"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr)
        .contains("requires a build with the lean-unification feature"));
}

#[cfg(feature = "lean-unification")]
#[test]
fn multiset_proof_and_output_complete_without_any_maude_process() {
    let fixture = Fixture::new(include_str!("fixtures/lean_unification.spthy"));
    let out_path = fixture.dir.join("result.spthy");
    let output = fixture.run(&["--prove", &format!("--output={}", out_path.display())]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stdout}\n{stderr}");
    for lemma in ["reachable", "conjunction_reachable"] {
        assert!(
            stdout.contains(&format!("{lemma} (exists-trace): verified (4 steps)")),
            "{stdout}"
        );
    }
    let theory = std::fs::read_to_string(out_path).unwrap();
    assert!(
        theory.contains("Maude version not used (proved-only)"),
        "{theory}"
    );
    assert!(!stderr.contains("Maude tool:"), "{stderr}");
}

#[cfg(feature = "lean-unification")]
#[test]
fn declared_constructors_proof_completes_without_maude() {
    let fixture = Fixture::new(include_str!("fixtures/native_constructors.spthy"));
    let output = fixture.run(&["--prove"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stdout}\n{stderr}");
    assert!(
        stdout.contains("reachable (exists-trace): verified"),
        "{stdout}"
    );
}

#[cfg(feature = "lean-unification")]
#[test]
fn cancellation_proves_the_only_possible_residual_without_maude() {
    let fixture = Fixture::new(include_str!("fixtures/native_cancellation.spthy"));
    let output = fixture.run(&["--prove"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stdout}\n{stderr}");
    assert!(
        stdout.contains("reachable (exists-trace): verified (3 steps)"),
        "{stdout}"
    );
    assert!(
        stdout.contains("only_residual (all-traces): verified (3 steps)"),
        "{stdout}"
    );
}

#[cfg(feature = "lean-unification")]
#[test]
fn protocol_can_select_the_shared_witness_branch_without_maude() {
    let fixture = Fixture::new(include_str!("fixtures/native_shared_offset.spthy"));
    let output = fixture.run(&["--prove"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stdout}\n{stderr}");
    assert!(
        stdout.contains("shared_reachable (exists-trace): verified (3 steps)"),
        "{stdout}"
    );
}

/// Parallel search shares the native session among its jobs. What it prints
/// must not depend on how many workers there are, or on which job computed
/// an answer first: one worker and eight give the same proofs.
#[cfg(feature = "lean-unification")]
#[test]
fn stdout_is_the_same_for_one_worker_and_for_many() {
    for theory in [
        include_str!("fixtures/native_dh_agreement.spthy"),
        include_str!("fixtures/native_shared_exponent.spthy"),
        include_str!("fixtures/native_user_equations_pairing.spthy"),
        include_str!("fixtures/lean_unification.spthy"),
    ] {
        let fixture = Fixture::new(theory);
        let prove = |workers: &str| {
            let output = fixture.run(&["--processors", workers, "--prove"]);
            let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(output.status.success(), "{stdout}\n{stderr}");
            assert!(stdout.contains("summary of summaries"), "{stdout}");
            stdout
                .lines()
                .filter(|line| !line.contains("processing time"))
                .map(|line| format!("{line}\n"))
                .collect::<String>()
        };
        let serial = prove("1");
        for _ in 0..3 {
            assert_eq!(prove("8"), serial);
        }
    }
}

/// What a run printed and how it ended, without the line that times it.
fn outcome(output: &Output) -> (Option<i32>, String, String) {
    let stdout = String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|line| !line.contains("processing time"))
        .map(|line| format!("{line}\n"))
        .collect();
    let error = String::from_utf8_lossy(&output.stderr)
        .lines()
        .filter(|line| line.starts_with("error:"))
        .map(|line| format!("{line}\n"))
        .collect();
    (output.status.code(), stdout, error)
}

/// A failed algebra query belongs to the search job that ran into it. The
/// case `Hard` runs out of budget, and a search on one worker never visits
/// it: `Easy` comes first and is solved. On eight workers `Hard` is started
/// beside `Easy`, fails while it is still wanted, and is discarded once
/// `Easy` is solved. Its failure must go with it, so that the run ends as
/// it does on one worker.
#[cfg(feature = "lean-unification")]
#[test]
fn a_discarded_search_job_takes_its_failure_with_it() {
    let fixture = Fixture::new(include_str!("fixtures/native_budget_speculative.spthy"));
    for budget in ["4000000", "100000"] {
        let prove = |workers: &str| {
            let output = fixture
                .command()
                .env("TAM_RS_ALGEBRA_SEARCH_WORK", budget)
                .args(["--processors", workers, "--prove"])
                .arg(fixture.dir.join("input.spthy"))
                .output()
                .unwrap();
            outcome(&output)
        };
        let serial = prove("1");
        assert_eq!(serial.0, Some(0), "{serial:?}");
        assert!(
            serial.1.contains("reach (exists-trace): verified"),
            "{serial:?}"
        );
        for _ in 0..5 {
            assert_eq!(prove("8"), serial, "budget {budget}");
        }
    }
}

/// The counterpart: the case that runs out of budget is the first one, so a
/// search on one worker visits it and fails. Eight workers must fail with
/// the same error and print the same, however the job that failed and the
/// jobs beside it are scheduled.
#[cfg(feature = "lean-unification")]
#[test]
fn a_failure_on_the_path_of_the_search_fails_every_number_of_workers() {
    let fixture = Fixture::new(include_str!("fixtures/native_budget_required.spthy"));
    for budget in ["4000000", "100000"] {
        let prove = |workers: &str| {
            let output = fixture
                .command()
                .env("TAM_RS_ALGEBRA_SEARCH_WORK", budget)
                .args(["--processors", workers, "--prove"])
                .arg(fixture.dir.join("input.spthy"))
                .output()
                .unwrap();
            outcome(&output)
        };
        let serial = prove("1");
        assert_eq!(serial.0, Some(1), "{serial:?}");
        assert!(serial.2.contains("out of budget"), "{serial:?}");
        assert!(!serial.1.contains("verified"), "{serial:?}");
        for _ in 0..5 {
            assert_eq!(prove("8"), serial, "budget {budget}");
        }
    }
}

/// The native backend hands what the Maude backend sends to Maude to the
/// proved exports. It never probes or starts Maude, and prints what
/// proved-only prints, but for the line that names the backend.
#[cfg(feature = "lean-unification")]
#[test]
fn native_prints_what_proved_only_prints_without_maude() {
    for theory in [
        include_str!("fixtures/native_dh_agreement.spthy"),
        include_str!("fixtures/native_shared_exponent.spthy"),
        include_str!("fixtures/native_cancellation.spthy"),
        SIMPLE,
    ] {
        let fixture = Fixture::new(theory);
        let prove = |backend: &str| {
            let output = fixture
                .command_on(backend)
                .args(["--processors=1", "--prove"])
                .arg(fixture.dir.join("input.spthy"))
                .output()
                .unwrap();
            assert!(
                !fixture.dir.join("called").exists(),
                "{backend} invoked Maude"
            );
            let (code, stdout, stderr) = outcome(&output);
            assert_eq!(code, Some(0), "{backend}: {stdout}\n{stderr}");
            stdout
                .lines()
                .filter(|line| !line.contains("processing time"))
                .map(|line| line.replace("not used (native)", "not used (proved-only)"))
                .collect::<Vec<_>>()
        };
        let native = prove("native");
        assert!(native.iter().any(|line| line.contains("verified")));
        assert_eq!(native, prove("proved-only"));
    }
}

/// `f(s(x)) = s(f(x))` lacks the finite variant property, so no search for
/// a complete family of the variants of `f(x)` ends. On both backends the
/// contract export of Maude's listings gives up when its fuel (here a small
/// one, and no bound on its questions) runs out of layers, and says so, so
/// the run fails with an error that
/// names the term and the backend, says why the export gave up and points
/// at the Maude backend, without using an incomplete family or asking Maude.
/// The Subterm Convergence warning of the equation is printed on stderr
/// before it, and nothing reaches stdout.
#[cfg(feature = "lean-unification")]
#[test]
fn variants_without_a_finite_family_stop_the_run_with_an_error() {
    let fixture = Fixture::new(include_str!("fixtures/native_infinite_variants.spthy"));
    for backend in ["native", "proved-only"] {
        let output = fixture
            .command_on(backend)
            .env("TAM_RS_MAUDE_VARIANTS_FUEL", "64")
            .env("TAM_RS_MAUDE_VARIANTS_WORK", "0")
            .env("TAM_DBG_VARIANTS", "1")
            .arg(fixture.dir.join("input.spthy"))
            .output()
            .unwrap();
        assert!(
            !fixture.dir.join("called").exists(),
            "{backend} invoked Maude"
        );
        let (code, stdout, stderr) = outcome(&output);
        assert_ne!(code, Some(0), "{backend}: {stdout}\n{stderr}");
        assert!(output.stdout.is_empty(), "{backend}: {stdout}");
        for part in [
            format!(
                "no in-process route lists the variants of LIST(x, f(x), f(x)) on \
                 --algebra-backend={backend}: the proved export of Maude's variant listings \
                 ran out of fuel or work, as it does on equations without the finite variant \
                 property. No incomplete set of variants was used"
            ),
            "No incomplete set of variants was used; --algebra-backend=maude computes them \
             with Maude"
                .to_owned(),
        ] {
            assert!(stderr.contains(&part), "{backend}: {stderr}");
        }
        let all = String::from_utf8_lossy(&output.stderr);
        // The contract export of Maude's listings gives up when its fuel
        // runs out.
        assert!(
            all.contains("[variants] proved Maude listing: GaveUp(Exhausted)"),
            "{backend}: {all}"
        );
        let warning = all
            .find(SUBTERM_WARNING)
            .unwrap_or_else(|| panic!("{backend}: {all}"));
        assert!(warning < all.find("error:").unwrap(), "{backend}: {all}");
        assert!(!all.contains("AC Coherence Warning"), "{backend}: {all}");
    }
}

/// The Subterm Convergence warning of `f(s(x)) = s(f(x))`, as the
/// wellformedness report prints it.
#[cfg(feature = "lean-unification")]
const SUBTERM_WARNING: &str = "WARNING: the following wellformedness checks failed!

Subterm Convergence Warning
===========================

  User-defined equations must be convergent and have the finite variant property. The following \
equations are not subterm convergent. If you are sure that the set of equations is nevertheless \
convergent and has the finite variant property, you can ignore this warning and continue 

    f(s(x)) = s(f(x))
";

/// A protocol rule whose variants no in-process route lists fails the run
/// before the wellformedness report exists. The Subterm Convergence and AC Coherence
/// warnings that the error points at are then computed for the error
/// (the latter by a new session of the backend) and printed on stderr
/// before it, in the report's words; nothing reaches stdout.
#[cfg(feature = "lean-unification")]
#[test]
fn unlisted_rule_variants_print_the_equation_warnings_first() {
    let fixture = Fixture::new(
        "theory Both begin\n\
         functions: f/1, s/1, merge/2 [AC]\n\
         equations: f(s(x)) = s(f(x))\n\
         equations [convergent]: merge(x, x) = x\n\
         rule Apply: [In(x)] --[ Seen(f(x)) ]-> [Out(f(x))]\n\
         lemma seen: exists-trace \"Ex z #i. Seen(z) @ i\"\n\
         end\n",
    );
    for backend in ["native", "proved-only"] {
        let output = fixture
            .command_on(backend)
            .env("TAM_RS_MAUDE_VARIANTS_FUEL", "64")
            .args(["--no-ndc", "--prove"])
            .arg(fixture.dir.join("input.spthy"))
            .output()
            .unwrap();
        assert!(
            !fixture.dir.join("called").exists(),
            "{backend} invoked Maude"
        );
        let all = String::from_utf8_lossy(&output.stderr);
        assert_ne!(output.status.code(), Some(0), "{backend}: {all}");
        assert!(output.stdout.is_empty(), "{backend}: {all}");
        let error = all
            .find(&format!(
                "error: {backend} algebra backend failed: no in-process route lists the \
                 variants of LIST(x, f(x)) on"
            ))
            .unwrap_or_else(|| panic!("{backend}: {all}"));
        let subterm = all
            .find(SUBTERM_WARNING)
            .unwrap_or_else(|| panic!("{backend}: {all}"));
        let coherence = all
            .find(
                "AC Coherence Warning
====================

  The following equations rewrite at an AC operator,",
            )
            .unwrap_or_else(|| panic!("{backend}: {all}"));
        assert!(
            all[coherence..].contains(
                "    (x merge x) = x
    extension: (x merge x merge r.1) = (x merge r.1)
"
            ),
            "{backend}: {all}"
        );
        assert!(subterm < coherence && coherence < error, "{backend}: {all}");
    }
}

/// Native is refused for the installation self-test, as proved-only is.
#[cfg(feature = "lean-unification")]
#[test]
fn native_installation_self_test_is_rejected_without_probing() {
    let fixture = Fixture::new(SIMPLE);
    let output = fixture.command_on("native").arg("test").output().unwrap();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("native supports batch"));
    assert!(!fixture.dir.join("called").exists());
}

/// A theory whose first two rules have no reducible function symbol, beside
/// one that has (`sdec`).
#[cfg(feature = "lean-unification")]
const IRREDUCIBLE_RULES: &str = "theory IrreducibleRules\nbegin\n\
     builtins: symmetric-encryption\n\
     rule A:\n  [ Fr(~k) ] --[ S(~k) ]-> [ Out(senc(~k, ~k)) ]\n\
     rule B:\n  [ In(x), Fr(~n) ] --> [ Out(<x, ~n>) ]\n\
     rule C:\n  [ In(c), Fr(~k) ] --> [ Out(sdec(c, ~k)) ]\n\
     end\n";

/// A rule without reducible function symbols is its own only variant. Native
/// takes it so without asking, as the Maude backend does; proved-only asks
/// the backend for the variants of its terms, gets the identity from the
/// proved export of Maude's listings, and keeps the rule as native does.
#[cfg(feature = "lean-unification")]
#[test]
fn proved_only_asks_the_backend_for_the_variants_of_rules_without_reducible_symbols() {
    use tamarin_term::algebra_backend::AlgebraBackend;
    use tamarin_term::algebra_provenance::{Command, Origin, VariantRoute};
    use tamarin_term::algebra_session::AlgebraSession;
    use tamarin_theory::theory::TheoryItem;

    let load = |backend| {
        let parsed = tamarin_parser::parse_theory(IRREDUCIBLE_RULES, &[]).expect("parse");
        let mut theory = tamarin_theory::elaborate::elaborate(&parsed).expect("elaborate");
        let algebra = AlgebraSession::start_for_tamarin_theory(
            "",
            theory.signature.clone(),
            backend,
            Default::default(),
        )
        .expect("start");
        tamarin_theory::tools::rule_variants::populate_rule_variants(&mut theory, &algebra, None)
            .expect("populate variants");
        (theory, algebra)
    };
    let (native, native_algebra) = load(AlgebraBackend::Native);
    let (proved, proved_algebra) = load(AlgebraBackend::ProvedOnly);
    let asked = |algebra: &AlgebraSession| algebra.provenance().total(Command::Variants);
    // Native asks for the variants of `C` alone, proved-only for all three.
    assert_eq!(asked(&native_algebra), 1);
    assert_eq!(asked(&proved_algebra), 3);
    let snapshot = proved_algebra.provenance();
    assert_eq!(snapshot.fresh(Command::Variants, Origin::Proved), 3);
    assert_eq!(
        proved_algebra.variant_route_count(VariantRoute::ProvedMaudeListing),
        3
    );
    // Both keep the two irreducible rules as they are.
    let rules = |theory: &tamarin_theory::theory::Theory| {
        theory
            .items
            .iter()
            .filter_map(|item| match item {
                TheoryItem::Rule(rule) => Some(rule.clone()),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let (native, proved) = (rules(&native), rules(&proved));
    assert_eq!(native.len(), 3);
    for (n, p) in native.iter().zip(&proved).take(2) {
        assert_eq!(n.variants, p.variants);
    }
}

/// The build's certificate of the precomputed intruder rules: the
/// Diffie-Hellman and bilinear-pairing files the binary embeds, read with
/// their own signatures, are the rules built from the variants the proved
/// export of Maude's listings gives (two queries per file), every answer of
/// the session that built them is proved, and the texts are the ones whose
/// digests the binary records (`CERTIFIED_DH_SHA256`, `CERTIFIED_BP_SHA256`).
/// Proved-only uses these readings without certifying them again
/// (`intruder_variants::require_certified`), so this test is what certifies
/// them.
#[cfg(feature = "lean-unification")]
#[test]
fn the_precomputed_intruder_rules_are_certified_by_the_proved_variants() {
    use tamarin_term::algebra_provenance::{Command, Origin};
    use tamarin_theory::intruder_variants::{
        certify_intruder_variant_rules, sha256_hex, IntruderVariantsFile,
    };
    for file in [IntruderVariantsFile::Dh, IntruderVariantsFile::Bp] {
        assert!(file.embedded_text_is_certified(), "{}", file.path());
        assert_eq!(
            sha256_hex(file.text()),
            file.certified_digest()
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>()
        );
        let rules = file.fixed_reading();
        let certificate = certify_intruder_variant_rules(file, rules).expect("certified");
        assert_eq!(
            certificate.equal + certificate.subsumed,
            certificate.candidates
        );
        assert_eq!(certificate.proved_listings, 2, "{certificate:?}");
        let provenance = certificate.provenance;
        assert_eq!(provenance.fresh(Command::Variants, Origin::Proved), 2);
        for command in [
            Command::Unify,
            Command::Match,
            Command::Reduce,
            Command::Variants,
        ] {
            let proved = provenance.fresh(command, Origin::Proved)
                + provenance.cached(command, Origin::Proved);
            assert_eq!(provenance.total(command), proved, "{certificate:?}");
        }
    }
}

/// Proved-only takes the precomputed rules on the build's certificate where
/// the theory's signature reads the files as their own signatures do and the
/// binary links the pinned revision of tamarin-algebra, and says so on
/// stderr under `TAM_DBG_VARIANTS`; standard output is native's. A binary
/// that links another build of the library (a path patch to a dirty tree,
/// say) certifies the files at run time instead, and prints the same. A
/// theory with a symbol `mult` of its own (Diffie-Hellman) or `em` of its
/// own (bilinear pairing) reads `c_mult` or the `em` rules differently: that
/// reading is certified at run time and refused, as before.
#[cfg(feature = "lean-unification")]
#[test]
fn proved_only_takes_the_precomputed_rules_on_the_builds_certificate() {
    use tamarin_term::algebra_backend::{algebra_build, pinned_algebra_revision};
    const BUILD: &str = "taken on the build's certificate";
    const RUN_TIME: &str = "certified at run time";
    const UNPINNED: &str = "certified at run time (the linked tamarin-algebra is not the pinned";
    let pinned = algebra_build().is_some_and(|build| build.is_pinned(pinned_algebra_revision()));
    let theory = |builtin: &str, functions: &str| {
        Fixture::new(&format!(
            "theory Route\nbegin\n\nbuiltins: {builtin}\n{functions}\nrule A:\n  [ Fr( ~k ) ] --> \
             [ Out( 'g'^~k ) ]\n\nlemma reachable: exists-trace \"Ex #i k. K( k ) @ i\"\n\nend\n"
        ))
    };
    let run = |fixture: &Fixture, backend: &str| {
        let output = fixture
            .command_on(backend)
            .env("TAM_DBG_VARIANTS", "1")
            .arg("--prove")
            .arg(fixture.dir.join("input.spthy"))
            .output()
            .unwrap();
        let (code, stdout, error) = outcome(&output);
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        (code, stdout, error, stderr)
    };
    let routes = |stderr: &str, path: &str| {
        let lines: Vec<&str> = stderr
            .lines()
            .filter(|line| line.starts_with("[INTRUDER_RULES]") && line.contains(path))
            .collect();
        (
            lines.iter().filter(|line| line.contains(BUILD)).count(),
            lines.iter().filter(|line| line.contains(RUN_TIME)).count(),
        )
    };
    let (dh, bp) = (
        "data/intruder_variants_dh.spthy",
        "data/intruder_variants_bp.spthy",
    );
    for (builtin, files) in [
        ("diffie-hellman", &[dh][..]),
        ("bilinear-pairing", &[dh, bp][..]),
    ] {
        let fixture = theory(builtin, "");
        let (code, proved_only, error, stderr) = run(&fixture, "proved-only");
        assert_eq!(code, Some(0), "{builtin}: {proved_only}\n{error}");
        for file in files {
            let expected = if pinned { (1, 0) } else { (0, 1) };
            assert_eq!(routes(&stderr, file), expected, "{builtin}: {stderr}");
        }
        assert_eq!(
            stderr.contains("certified in"),
            !pinned,
            "{builtin}: {stderr}"
        );
        assert_eq!(stderr.contains(UNPINNED), !pinned, "{builtin}: {stderr}");
        assert!(
            proved_only.contains("reachable (exists-trace): verified"),
            "{proved_only}"
        );
        let (_, native, _, native_stderr) = run(&fixture, "native");
        assert!(
            !native_stderr.contains("[INTRUDER_RULES]"),
            "{native_stderr}"
        );
        // The line that names the backend differs.
        let strip = |text: &str| {
            text.lines()
                .filter(|line| !line.contains("not used ("))
                .collect::<Vec<_>>()
                .join("\n")
        };
        assert_eq!(strip(&proved_only), strip(&native));
    }
    for (builtin, functions, refused, rule) in [
        (
            "diffie-hellman",
            "functions: mult/2\n",
            dh,
            "its rule 5 (`rule (modulo AC) c_mult:",
        ),
        (
            "bilinear-pairing",
            "functions: em/2\n",
            bp,
            "(`rule (modulo AC) c_em:",
        ),
    ] {
        let fixture = theory(builtin, functions);
        let (code, stdout, error, stderr) = run(&fixture, "proved-only");
        assert_ne!(code, Some(0), "{functions}: {stdout}");
        assert_eq!(routes(&stderr, refused), (0, 1), "{functions}: {stderr}");
        assert!(
            error.contains(&format!(
                "the precomputed intruder rules in {refused} are not certified by the proved variants"
            )) && error.contains(rule),
            "{functions}: {error}"
        );
    }
}

/// A rule's own `variants` block is used as written on every backend; a
/// proved-only run says so once on stderr, `--quiet` drops the line, and
/// standard output is native's.
#[cfg(feature = "lean-unification")]
#[test]
fn proved_only_notes_the_variants_a_theory_supplies() {
    const NOTE: &str = "note: the theory's own variants are used as written, not computed or \
                        checked by proved code: 1 rule's `variants` block; results assume they \
                        are right, as Maude-based Tamarin also assumes";
    let fixture = Fixture::new(
        "theory ManualVariants\nbegin\n\nfunctions: f/1\n\nrule R:\n  [ In( x ) ] --[ R( f(x) ) ]-> \
         [ Out( f(x) ) ]\n variants\n  rule (modulo AC) R___VARIANT_1:\n     [ In( x ) ] --[ R( \
         f(x) ) ]-> [ Out( f(x) ) ]\n\nlemma reachable: exists-trace \"Ex x #i. R(x) @ i\"\n\nend\n",
    );
    let run = |backend: &str, quiet: bool| {
        let mut command = fixture.command_on(backend);
        if quiet {
            command.arg("--quiet");
        }
        let output = command
            .arg("--prove")
            .arg(fixture.dir.join("input.spthy"))
            .output()
            .unwrap();
        let (code, stdout, error) = outcome(&output);
        assert_eq!(code, Some(0), "{backend}: {stdout}\n{error}");
        (stdout, String::from_utf8_lossy(&output.stderr).into_owned())
    };
    let (proved_only, stderr) = run("proved-only", false);
    assert_eq!(stderr.matches(NOTE).count(), 1, "{stderr}");
    assert!(
        stderr.contains(&format!("[Theory ManualVariants] {NOTE}")),
        "{stderr}"
    );
    assert!(!proved_only.contains("own variants"), "{proved_only}");
    assert!(
        proved_only.contains("reachable (exists-trace): verified"),
        "{proved_only}"
    );
    let (quiet, stderr) = run("proved-only", true);
    assert!(!stderr.contains("own variants"), "{stderr}");
    let (native, stderr) = run("native", false);
    assert!(!stderr.contains("own variants"), "{stderr}");
    let strip = |text: &str| {
        text.lines()
            .filter(|line| !line.contains("processing time") && !line.contains("not used ("))
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert_eq!(strip(&proved_only), strip(&native));
    assert_eq!(strip(&quiet), strip(&proved_only));
    assert!(!fixture.dir.join("called").exists());
}

/// The certification of a precomputed file accepts only a session whose
/// every answer came from a proved export alone: an answer that rests on the
/// convergence premise of an uncertified table counts against it.
#[cfg(feature = "lean-unification")]
#[test]
fn an_answer_on_the_convergence_premise_is_not_proved() {
    use tamarin_term::algebra_backend::AlgebraBackend;
    use tamarin_term::algebra_session::AlgebraSession;
    use tamarin_term::function_symbols::{Constructability, NoEqSym, Privacy};
    use tamarin_term::lterm::{LSort, LVar};
    use tamarin_term::rewriting::RRule;
    use tamarin_term::subterm_rule::rrule_to_ctxt_st_rule;
    use tamarin_term::term::f_app_no_eq;
    use tamarin_term::vterm::var_term;
    use tamarin_theory::intruder_variants::answers_not_proved;
    let sym = |name: &[u8], arity| {
        NoEqSym::new(name, arity, Privacy::Public, Constructability::Constructor)
    };
    // `f(g(x)) = x` and `g(a) = b` are not confluent (`f(g(a))`), so the
    // certifier does not accept the table.
    let (f, g, a, b) = (sym(b"f", 1), sym(b"g", 1), sym(b"a", 0), sym(b"b", 0));
    let x = var_term(LVar::new("x", LSort::Msg, 0));
    let mut sig = tamarin_term::maude_sig::pair_maude_sig();
    sig.st_fun_syms.extend([f, g, a, b]);
    for rule in [
        RRule::new(f_app_no_eq(f, vec![f_app_no_eq(g, vec![x.clone()])]), x),
        RRule::new(
            f_app_no_eq(g, vec![f_app_no_eq(a, vec![])]),
            f_app_no_eq(b, vec![]),
        ),
    ] {
        sig.st_rules.insert(rrule_to_ctxt_st_rule(&rule).unwrap());
    }
    let handle = AlgebraSession::start_for_tamarin_theory(
        "/nonexistent/maude",
        sig.refresh(),
        AlgebraBackend::ProvedOnly,
        Default::default(),
    )
    .unwrap();
    assert!(answers_not_proved(&handle.provenance()).is_empty());
    let reduced = handle
        .reduce(&f_app_no_eq(g, vec![f_app_no_eq(a, vec![])]))
        .unwrap();
    assert_eq!(reduced, f_app_no_eq(b, vec![]));
    assert!(handle.convergence_assumed());
    assert_eq!(
        answers_not_proved(&handle.provenance()),
        vec!["1 reduce requests".to_owned()]
    );
}

/// A precomputed rule that is not built from the proved variants is refused,
/// and so is a file that lacks one of the built rules.
#[cfg(feature = "lean-unification")]
#[test]
fn a_tampered_precomputed_intruder_rule_is_refused() {
    use tamarin_theory::intruder_variants::{
        certify_intruder_variant_rules, mk_dh_intruder_variants, IntruderVariantsFile,
    };
    let rules = mk_dh_intruder_variants(&tamarin_term::maude_sig::dh_maude_sig());
    // A destructor whose conclusion is another destructor's.
    let (first, other) = (rules.len() - 3, rules.len() - 2);
    assert_ne!(rules[first].conclusions, rules[other].conclusions);
    let mut tampered = rules.clone();
    tampered[first].conclusions = rules[other].conclusions.clone();
    let refusal = certify_intruder_variant_rules(IntruderVariantsFile::Dh, &tampered)
        .expect_err("a tampered rule");
    assert!(
        refusal
            .to_string()
            .contains(&format!("its rule {} (`rule (modulo AC) d_exp:", first + 1)),
        "{refusal}"
    );
    let mut lacking = rules.clone();
    lacking.pop();
    let refusal = certify_intruder_variant_rules(IntruderVariantsFile::Dh, &lacking)
        .expect_err("a missing rule");
    assert!(
        refusal
            .to_string()
            .contains("it lacks the rule `rule (modulo AC) d_inv:"),
        "{refusal}"
    );
}
