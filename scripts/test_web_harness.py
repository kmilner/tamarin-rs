#!/usr/bin/env python3
"""Focused regression tests for parity-gate cache and certificate helpers."""

import contextlib
import html
import io
import importlib.util
import json
import os
import pathlib
import socket
import shlex
import subprocess
import tempfile
import threading
import unittest
from unittest import mock

import upstream_regressions as UPSTREAM


HERE = pathlib.Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("web_diff", HERE / "web_diff.py")
WEB_DIFF = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(WEB_DIFF)
URL_SPEC = importlib.util.spec_from_file_location("web_url_key", HERE / "web_url_key.py")
WEB_URL_KEY = importlib.util.module_from_spec(URL_SPEC)
assert URL_SPEC.loader is not None
URL_SPEC.loader.exec_module(WEB_URL_KEY)
CRAWL_SPEC = importlib.util.spec_from_file_location("web_crawl", HERE / "web_crawl.py")
WEB_CRAWL = importlib.util.module_from_spec(CRAWL_SPEC)
assert CRAWL_SPEC.loader is not None
CRAWL_SPEC.loader.exec_module(WEB_CRAWL)

# Gate configuration is explicit test input, never ambient process state.
# Keep ordinary tool discovery (notably PATH), but prevent a developer's cache
# or corpus overrides from redirecting supposedly isolated scenarios.
GATE_ENV_KEYS = set("""
    ALLOWLIST ALLOW_ORACLE_REV_MISMATCH ALLOW_STALE_BIN
    BIN CACHE CORPUS CORPUS_ROOT DERIV
    DERIVCHECK_TIMEOUT DIFFDIR DOT_FP EXEC_FP EXEC_FP_SALT EXTRA_FLAGS
    FAIL_ON_CAPPED FAMILY FILE_TIMEOUT FLAGS_MAP HS_CACHE HS_FP HS_FP_SALT
    HS_PATH HS_PORT HS_N HS_MAXHEAP HS_RTS INPUT_MANIFEST_BIN JOBS MAUDE_PATH MAX_NODES OUT
    PORT_FREE_TIMEOUT READY_TIMEOUT REF RESULTS_ROOT RESULTS_TSV RETRY_TIMEOUT ROOT RS_BIN
    RS_FP RS_PATH RS_PORT SERVER_MEM_KB SERVER_STOP_TIMEOUT TAMARIN_RS_CACHE_ROOT
    TAM_RS_NO_AUTO_BUILD TIMEOUT WEB_CACHE_ROOT WEB_CRAWL_TIMEOUT WEB_FLAGS_MAP
    WEB_LEDGER WEB_ORACLE_SHA256 WEB_PRODUCER_PROTOCOL_FP WEB_TEST_PORT
    WEB_WORK_ROOT WEB_FETCH_JOBS
""".split())


def clean_environment(overrides=None):
    env = os.environ.copy()
    for key in GATE_ENV_KEYS:
        env.pop(key, None)
    if overrides is not None:
        env.update(overrides)
    return env


def run_shell(script, *, temp_dir=None, env=None, check=True):
    """Run a harness scenario with an isolated scratch directory."""
    if temp_dir is None:
        with tempfile.TemporaryDirectory() as owned_temp:
            return run_shell(script, temp_dir=owned_temp, env=env, check=check)

    run_env = clean_environment(env)
    run_env["HARNESS_TMP"] = str(temp_dir)
    # Source a real scenario file so failures in it and in sourced helpers
    # report their actual filenames and line numbers, without full Bash tracing.
    scenario = pathlib.Path(temp_dir) / "scenario.sh"
    scenario.write_text(script)
    report_failure = (
        r'''trap 'printf "Scenario failed at %s:%s: %s (exit %s)\n" '''
        r'''"${BASH_SOURCE[0]}" "$LINENO" "$BASH_COMMAND" "$?" >&2' ERR; '''
        'source "$1"'
    )
    result = subprocess.run(
        ["bash", "-E", "-c", report_failure, "harness", str(scenario)],
        cwd=HERE.parent,
        env=run_env,
        capture_output=True,
        text=True,
    )
    if check and result.returncode:
        raise AssertionError(
            f"shell scenario exited {result.returncode}\n"
            f"stdout:\n{result.stdout}\nstderr:\n{result.stderr}"
        )
    return result


class ProofCorpusSelection(unittest.TestCase):
    def test_fast_corpus_includes_upstream_proof_regressions(self):
        corpus = set((HERE / "parity_corpus.txt").read_text().splitlines())
        fast = (HERE / "parity_corpus_fast.txt").read_text().splitlines()
        self.assertEqual(len(fast), len(set(fast)))
        self.assertLessEqual(set(fast), corpus)
        regressions = {rel for rel in corpus
                       if rel.startswith(("regression/", "../../tamarin-prover-testing/"))}
        self.assertLessEqual(regressions, set(fast))
        for name in ("negated-equivalence", "msr-injective-last",
                     "soundness-sapic-destructor-patterns", "soundness-sapic-channel-alias"):
            self.assertIn("regression/trace/" + name + ".spthy", fast)
        # Rejected before proof search; cli_e2e pins that failure instead.
        self.assertNotIn("sp14/GDH.spthy", fast)
        self.assertIn("sp14/GDH.spthy", corpus)

    def test_corpus_is_unique_and_sources_exist(self):
        root = HERE.parent
        corpus = (HERE / "parity_corpus.txt").read_text().splitlines()
        self.assertEqual(len(corpus), len(set(corpus)))
        for rel in corpus:
            with self.subTest(theory=rel):
                self.assertTrue((root / "tamarin-prover/examples" / rel).is_file())

    def test_regression_recipes_preserve_required_proof_options(self):
        rows = [line.split("\t", 1) for line in
                (HERE / "file_flags.tsv").read_text().splitlines()
                if line and not line.startswith("#")]
        self.assertEqual(len(rows), len(dict(rows)), "duplicate flag-map entry")
        flags = dict(rows)
        for rel, recipe in flags.items():
            sidecar = HERE.parent / "tamarin-prover/examples" / (rel + ".test.json")
            if not sidecar.is_file():
                continue
            with self.subTest(theory=rel):
                candidates = []
                for case in json.loads(sidecar.read_text())["tests"]:
                    args = {arg for arg in case.get("args", [])
                            if arg != "--prove" and not arg.startswith("--derivcheck-timeout")}
                    # The proof gate may report warnings; upstream command
                    # tests independently enforce --quit-on-warning.
                    args.discard("--quit-on-warning")
                    candidates.append(args)
                    if "partial-evaluation" in case.get("checks", []):
                        candidates.append(args | {"--partial-evaluation=summary"})
                self.assertIn(set(shlex.split(recipe)) - {"--quit-on-warning"}, candidates)


class UpstreamCommandRegressions(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="upstream commands ")
        self.addCleanup(temporary.cleanup)
        self.root = pathlib.Path(temporary.name)
        self.runner = mock.Mock()
        self.runner.RegressionFailure = RuntimeError

    def sidecar(self, relative, tests):
        source = self.root / "examples" / relative
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text("theory Test begin end\n")
        pathlib.Path(str(source) + ".test.json").write_text(json.dumps({"tests": tests}))
        return source

    def test_loading_upstream_assertions_leaves_the_generated_tree_unchanged(self):
        (self.root / "regressionTestCommands.py").write_text("sentinel = 42\n")
        runner = UPSTREAM.load_runner(self.root)
        self.assertEqual(runner.sentinel, 42)
        self.assertFalse((self.root / "__pycache__").exists())

    def test_discovers_every_configuration_and_slow_case_without_a_list(self):
        self.sidecar("first/same.spthy", [{"name": "default"},
                     {"name": "variant", "args": ["-DVARIANT"], "slow": True}])
        self.sidecar("second/same.spthy", [{"name": "default"}])
        cases, excluded = UPSTREAM.discover(self.root, self.runner)
        self.assertEqual(len(cases), 3)
        self.assertEqual(len({case[0] for case in cases}), 3)
        self.assertEqual(excluded, [])
        self.assertEqual(cases[1][2]["args"], ["-D=VARIANT"])
        self.assertEqual(self.runner.validate.call_count, 3)
        self.sidecar("new.spthy", [{"name": "newly-added"}])
        self.assertEqual(len(UPSTREAM.discover(self.root, self.runner)[0]), 4)

    def test_exclusions_are_per_command_and_reported(self):
        scenarios = [{"name": "trace"}, {"name": "diff", "args": ["--diff"]}]
        for index, args in enumerate((
                ["--output-module=proverif"], ["--output-module", "proverifequiv"],
                ["-m=deepsec"], ["-m", "proverif"])):
            scenarios.append({"name": f"export{index}", "args": args})
        self.sidecar("diff-in-the-filename.spthy", scenarios)
        self.sidecar("negated-equivalence.spthy", [{"name": "trace"}])
        cases, excluded = UPSTREAM.discover(self.root, self.runner)
        self.assertEqual(len(cases), 2)
        self.assertEqual(len(excluded), 5)
        self.assertTrue(all(item["reason"] for item in excluded))
        self.assertEqual(self.runner.validate.call_count, 7)

    def test_empty_selection_missing_theories_and_duplicate_names_fail(self):
        with self.assertRaisesRegex(ValueError, "No supported"):
            UPSTREAM.discover(self.root, self.runner)
        source = self.sidecar("test.spthy", [{"name": "diff", "args": ["--diff"]}])
        with self.assertRaisesRegex(ValueError, "No supported"):
            UPSTREAM.discover(self.root, self.runner)
        source.unlink()
        with self.assertRaisesRegex(ValueError, "Missing theory"):
            UPSTREAM.discover(self.root, self.runner)
        self.sidecar("test.spthy", [{"name": "same"}, {"name": "same"}])
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            UPSTREAM.discover(self.root, self.runner)

    def test_malformed_or_unknown_assertions_fail_before_any_case_runs(self):
        source = self.sidecar("test.spthy", [{"name": "valid"}])
        sidecar = pathlib.Path(str(source) + ".test.json")
        for document in ({"tests": []}, {"tests": [{"name": "valid"}], "typo": 1}):
            sidecar.write_text(json.dumps(document))
            with self.assertRaisesRegex(ValueError, "non-empty tests list"):
                UPSTREAM.discover(self.root, self.runner)
        self.sidecar("test.spthy", [{"name": "valid"}])
        self.sidecar("unsupported.spthy", [{"name": "new-assertion", "future": True}])
        def validate(case):
            if "future" in case:
                raise ValueError("unknown assertion")

        self.runner.validate.side_effect = validate
        with mock.patch.object(UPSTREAM, "load_runner", return_value=self.runner):
            with self.assertRaisesRegex(ValueError, "unknown assertion"):
                UPSTREAM.run(self.root, pathlib.Path("rust"), 1, self.root / "results")
        self.runner.run_test.assert_not_called()

    def test_roundtrips_require_upstream_baselines_and_keep_every_check(self):
        checks = ["roundtrip", "partial-evaluation"]
        self.sidecar("trace/test.spthy", [{"name": "roundtrip", "checks": checks}])
        with self.assertRaises(FileNotFoundError):
            UPSTREAM.discover(self.root, self.runner)
        baseline = self.root / "case-studies-regression/fast-tests/trace/test_analyzed.spthy"
        baseline.parent.mkdir(parents=True)
        baseline.write_text("upstream verdicts")
        cases, _ = UPSTREAM.discover(self.root, self.runner)
        self.runner.verdicts.assert_called_once_with("upstream verdicts")
        self.assertEqual(cases[0][2]["checks"], checks)
        self.assertEqual(cases[0][2]["baseline"], "trace/test_analyzed.spthy")
        self.assertEqual(cases[0][3], self.root / "case-studies-regression/fast-tests")

    def test_diagnostic_adapters_preserve_assertions_and_reject_upstream_changes(self):
        relative = pathlib.Path("regression/negative/missing-end.spthy")
        original = {"name": "missing-end", "exit_code": 1, "contains": ["unexpected end of input"],
                    "matches": [{"regex": "summary", "max": 0}], "timeout": 60}
        adapted = UPSTREAM.rust_case(relative, original)
        self.assertEqual(adapted["matches"], original["matches"])
        self.assertEqual(adapted["timeout"], 60)
        self.assertEqual(adapted["exit_code"], 1)
        self.assertIn('expected theory item, "end"; found end of input', adapted["contains"])
        self.assertEqual(original["contains"], ["unexpected end of input"])
        original["contains"].append("a new upstream assertion")
        with self.assertRaisesRegex(ValueError, "Review the Rust diagnostic adapter"):
            UPSTREAM.rust_case(relative, original)

    def test_failed_assertions_fail_the_run_and_keep_all_results(self):
        self.sidecar("test.spthy", [{"name": "good"}, {"name": "bad"},
                     {"name": "diff", "args": ["--diff"]}])

        def invoke(source, case, binary, baseline, artifacts):
            if case["name"] == "bad":
                raise RuntimeError("wrong proof verdict")

        self.runner.run_test.side_effect = invoke
        results = self.root / "results"
        with mock.patch.object(UPSTREAM, "load_runner", return_value=self.runner):
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(UPSTREAM.run(self.root, pathlib.Path("rust"), 2, results), 1)
        report = json.loads((results / "results.json").read_text())
        self.assertEqual(len(report["results"]), 2)
        self.assertEqual(len(report["excluded"]), 1)
        self.assertEqual(sum(item["error"] is not None for item in report["results"]), 1)
        self.assertIn("wrong proof verdict", (results / "test.spthy/bad/failure.txt").read_text())


class TestingSourceSetup(unittest.TestCase):
    def test_sources_only_applies_patches_and_reuses_tree_without_building(self):
        run_shell(
            r'''
set -e
t=$HARNESS_TMP
git init -q "$t/upstream"
printf 'original\n' > "$t/upstream/input"
printf '.stack-work/\n' > "$t/upstream/.gitignore"
git -C "$t/upstream" add .
git -C "$t/upstream" -c user.name=Test -c user.email=test@example.invalid commit -qm initial
git init -q "$t/repo"
git -C "$t/repo" -c protocol.file.allow=always submodule add -q "$t/upstream" tamarin-prover
mkdir -p "$t/repo/scripts" "$t/repo/patches" "$t/bin"
cp setup.sh "$t/repo/setup.sh"
cp scripts/gate_common.sh "$t/repo/scripts/gate_common.sh"
printf 'patched\n' > "$t/repo/tamarin-prover/input"
git -C "$t/repo/tamarin-prover" diff > "$t/repo/patches/test.patch"
printf 'original\n' > "$t/repo/tamarin-prover/input"
printf 'test.patch\n' > "$t/repo/patches/series"
printf '#!/bin/sh\nexit 99\n' > "$t/bin/stack"
chmod +x "$t/bin/stack"
export PATH="$t/bin:$PATH"
bash "$t/repo/setup.sh" testing-sources
test "$(cat "$t/repo/tamarin-prover/input")" = original
test "$(cat "$t/repo/tamarin-prover-testing/input")" = patched
mkdir -p "$t/repo/tamarin-prover-testing/.stack-work"
printf keep > "$t/repo/tamarin-prover-testing/.stack-work/artifact"
bash "$t/repo/setup.sh" testing-sources > "$t/second.log"
grep -F 'testing tree already has the current patch series' "$t/second.log"
test "$(cat "$t/repo/tamarin-prover-testing/.stack-work/artifact")" = keep
test "$(cat "$t/repo/tamarin-prover-testing/input")" = patched
'''
        )


class CorpusEntryPoint(unittest.TestCase):
    """Exercise dispatch without launching a prover or touching real caches."""

    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="corpus entry ")
        self.addCleanup(temporary.cleanup)
        self.root = pathlib.Path(temporary.name)
        self.scripts = self.root / "scripts"
        self.scripts.mkdir()
        self.entry = self.scripts / "test.sh"
        self.entry.write_text((HERE / "test.sh").read_text())
        for suite, engine in (("proof", "corpus_file_diff.sh"),
                              ("web", "web_parity.sh")):
            (self.scripts / engine).write_text(
                f'echo "engine={suite}"\n'
                'for key in ALLOWLIST JOBS HS_N FILE_TIMEOUT RESULTS_TSV '
                'DIFFDIR TAM_RS_NO_AUTO_BUILD HS_PATH RS_PATH MAUDE_PATH; do\n'
                '    printf "%s=%s\\n" "$key" "${!key:-}"\n'
                'done\n'
                f'exit "${{STUB_{suite.upper()}_EXIT:-0}}"\n'
            )

    def run_entry(self, *args, **overrides):
        return subprocess.run(
            ["bash", str(self.entry), *args], cwd=self.root,
            env=clean_environment(overrides), text=True, capture_output=True,
        )

    def outputs(self, suite):
        return sorted((self.scripts / "results").glob(f"{suite}.*"))

    def test_help_and_invalid_arguments_do_not_start_runs(self):
        for args, status in ((("--help",), 0), ((), 2),
                             (("unknown",), 2), (("proof", "extra"), 2)):
            with self.subTest(args=args):
                self.assertEqual(self.run_entry(*args).returncode, status)
        self.assertFalse((self.scripts / "results").exists())

    def test_regressions_prepare_sources_only_and_propagate_failure(self):
        (self.scripts / "gate_common.sh").write_text(
            'oom_prologue() { :; }\n'
            'rs_stale_check() { echo "checked $1"; }\n'
            'resolve_maude() { echo /test/maude; }\n'
            'maude_on_path() { :; }\n')
        (self.root / "setup.sh").write_text('echo "setup=$1"\n[ "$1" = testing-sources ]\n')
        (self.scripts / "upstream_regressions.py").write_text(
            'import sys\nprint(sys.argv[1:])\nsys.exit(1)\n')
        binary = self.root / "Rust binary"
        binary.write_text("#!/bin/sh\nexit 0\n")
        binary.chmod(0o755)
        result = self.run_entry("regressions", RS_PATH=str(binary), JOBS="3")
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("setup=testing-sources", result.stdout)
        self.assertIn(str(binary), result.stdout)
        self.assertIn("'--jobs', '3'", result.stdout)

    def test_default_corpora_and_isolated_outputs(self):
        for suite, corpus, jobs in (("proof", "parity_corpus.txt", 2),
                                    ("web", "websweep_residual.txt", 1)):
            with self.subTest(suite=suite):
                result = self.run_entry(suite)
                self.assertEqual(result.returncode, 0, result.stderr)
                output, = self.outputs(suite)
                log = (output / "run.log").read_text()
                self.assertIn(f"ALLOWLIST={self.scripts / corpus}\n", log)
                self.assertIn(f"JOBS={jobs}\n", log)
                self.assertIn("FILE_TIMEOUT=600\n", log)
                self.assertIn("TAM_RS_NO_AUTO_BUILD=1\n", log)
                self.assertIn(f"RESULTS_TSV={output / 'results.tsv'}\n", log)
                self.assertIn(f"DIFFDIR={output / 'diffs'}\n", log)
                self.assertEqual((output / "exit-code").read_text(), "0\n")
        self.assertEqual(self.run_entry("proof").returncode, 0)
        self.assertEqual(len(self.outputs("proof")), 2)

    def test_single_suite_preserves_overrides_and_failure(self):
        overrides = dict(ALLOWLIST="custom corpus.txt", JOBS="3", HS_N="2",
                         FILE_TIMEOUT="900", RESULTS_TSV="custom.tsv",
                         DIFFDIR="custom diffs", HS_PATH="/sealed/hs",
                         RS_PATH="/sealed/rs", MAUDE_PATH="/sealed/maude")
        result = self.run_entry("proof", STUB_PROOF_EXIT="7", **overrides)
        self.assertEqual(result.returncode, 7, result.stderr)
        output, = self.outputs("proof")
        log = (output / "run.log").read_text()
        for key, value in overrides.items():
            self.assertIn(f"{key}={value}\n", log)
        self.assertEqual((output / "exit-code").read_text(), "7\n")

    def test_all_runs_both_after_failure_and_does_not_leak_defaults(self):
        for proof, web in ((0, 0), (3, 0), (0, 4), (3, 4)):
            with self.subTest(proof=proof, web=web):
                result = self.run_entry("all", STUB_PROOF_EXIT=str(proof),
                                        STUB_WEB_EXIT=str(web))
                self.assertEqual(result.returncode, int(bool(proof or web)))
                self.assertIn("engine=proof", result.stdout)
                self.assertIn("engine=web", result.stdout)
                self.assertIn("JOBS=2\n", result.stdout)
                self.assertIn("JOBS=1\n", result.stdout)

    def test_all_rejects_ambiguous_paths_before_starting(self):
        for key in ("ALLOWLIST", "CACHE", "RESULTS_TSV", "DIFFDIR"):
            with self.subTest(key=key):
                result = self.run_entry("all", **{key: "custom"})
                self.assertEqual(result.returncode, 2)
                self.assertIn(key, result.stderr)
        self.assertFalse((self.scripts / "results").exists())

    def test_results_root_override(self):
        destination = self.root / "other results"
        result = self.run_entry("web", RESULTS_ROOT=str(destination))
        self.assertEqual(result.returncode, 0, result.stderr)
        output, = destination.glob("web.*")
        self.assertTrue((output / "run.log").is_file())
        self.assertFalse((self.scripts / "results").exists())


class ShellScenarioDiagnostics(unittest.TestCase):
    def test_reports_the_failed_command_without_shell_trace_noise(self):
        with self.assertRaises(AssertionError) as failure:
            run_shell('set -e\nprintf "useful output\\n"\nfalse\n')
        message = str(failure.exception)
        self.assertIn("scenario.sh:3: false (exit 1)", message)
        self.assertIn("useful output", message)
        self.assertNotIn("+ printf", message)

    def test_reports_failures_inside_shell_functions(self):
        result = run_shell('set -e\nfailing_helper() { false; }\nfailing_helper\n', check=False)
        self.assertEqual(result.returncode, 1)
        self.assertIn("scenario.sh:2: false (exit 1)", result.stderr)

    def test_reports_the_source_file_for_a_failing_helper(self):
        with tempfile.TemporaryDirectory() as td:
            (pathlib.Path(td) / "helper.sh").write_text("false\n")
            result = run_shell('set -e\n. "$HARNESS_TMP/helper.sh"\n', temp_dir=td, check=False)
        self.assertEqual(result.returncode, 1)
        self.assertIn("helper.sh:1: false (exit 1)", result.stderr)


class ParserDiagnosticNormalization(unittest.TestCase):
    @staticmethod
    def normalize(stderr):
        return subprocess.run(
            ["bash", "-c", ". scripts/gate_common.sh; nerr"],
            cwd=HERE.parent,
            # Normalization must not preflight installed provers or Maude.
            env=clean_environment({
                "HS_PATH": "/nonexistent/haskell-oracle",
                "RS_BIN": "/nonexistent/tamarin-rs",
                "MAUDE_PATH": "/nonexistent/maude",
            }),
            input=stderr,
            text=True, capture_output=True, check=True,
        ).stdout

    def test_syntax_frames_agree(self):
        hs = '\"bad.spthy\" (line 2, column 1):\nunexpected \"?\"\nexpecting \"end\"\n'
        rs = "error: Unexpected input\n  ┌─ bad.spthy:2:1\n  │\n2 │ ?\n  │ ^\n  = expected end\n\n"
        self.assertEqual(self.normalize(hs), "<parser diagnostic>\n")
        self.assertEqual(self.normalize(rs), self.normalize(hs))

    def test_runtime_errors_remain_visible(self):
        for message in ["error: oracle failed\n", "tamarin-prover: runtime failure\n", "unknown diagnostic format\n"]:
            self.assertEqual(self.normalize(message), message)
            rs = "error: Bad syntax\n  ┌─ bad.spthy:2:1\n  │ ^\n\n"
            self.assertEqual(self.normalize(message + rs + message), message + "<parser diagnostic>\n" + message)
            self.assertEqual(self.normalize(rs.rstrip() + "\n" + message), "<parser diagnostic>\n" + message)

    def test_unframed_error_headers_remain_visible(self):
        for stderr in [
            "error: oracle failed\nerror: transport failed\n",
            "error: oracle failed\n\n",
            "error: oracle failed\n  │ runtime detail\n",
            "error: oracle failed\n  ┌─ incomplete location\n",
            "error: oracle failed\nother warning\n",
        ]:
            with self.subTest(stderr=stderr):
                self.assertEqual(self.normalize(stderr), stderr)

    def test_adjacent_frames_agree(self):
        rs = "error: Bad syntax\n  ┌─ bad.spthy:2:1\n  │ ^\n"
        self.assertEqual(self.normalize(rs + rs), "<parser diagnostic>\n" * 2)

    def test_real_cli_diagnostics_agree(self):
        binary = HERE.parent / "target/release/tamarin-rs"
        sources = [
            "theory T begin\n?\nend\n",
            "theory T begin\nbuiltins: hasing\nend\n",
            "theory T begin\nfunctions: f/1, f/2\nend\n",
            "theory T begin\n/* unterminated\ncomment\n",
        ]
        with tempfile.TemporaryDirectory() as td:
            theory = pathlib.Path(td) / "bad.spthy"
            for source in sources:
                with self.subTest(source=source):
                    theory.write_text(source)
                    result = subprocess.run(
                        [str(binary), "--parse-only", str(theory)],
                        env=clean_environment(),
                        text=True, capture_output=True, timeout=10,
                    )
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertTrue(result.stderr.startswith("error: "), result.stderr)
                    self.assertEqual(self.normalize(result.stderr), "<parser diagnostic>\n")
                    runtime = "error: oracle failed\n"
                    self.assertEqual(
                        self.normalize(runtime + result.stderr + runtime),
                        runtime + "<parser diagnostic>\n" + runtime,
                    )

    def test_unrecognized_haskell_messages_are_not_suppressed(self):
        hs = '\"bad.spthy\" (line 2, column 1):\nunexpected \"?\"\nsemantic detail\nerror: oracle failed\n'
        self.assertEqual(self.normalize(hs), "<parser diagnostic>\nsemantic detail\nerror: oracle failed\n")

    def test_existing_warning_rules_still_apply(self):
        stderr = "[Open Chains] Too many chain constraints\n" * 2 + "[Saturating Sources] noise\nother warning\n"
        self.assertEqual(self.normalize(stderr), "[Open Chains] Too many chain constraints\nother warning\n")


class DiffArtifactNames(unittest.TestCase):
    def test_json_html_fields_follow_the_response_schema(self):
        def canonical(value):
            return WEB_DIFF.canon("json", json.dumps(value))
        self.assertNotEqual(canonical({"path": "<b>x</b>"}), canonical({"path": "<b >x</b>"}))
        self.assertNotEqual(canonical({"alert": "<b>x</b>\ny"}),
                         canonical({"alert": "<b>x</b><br>y"}))
        self.assertNotEqual(canonical({"alert": "x\ny"}), canonical({"alert": "x y"}))

    def test_json_pair_skips_equal_html_and_preserves_scalar_distinctions(self):
        import web_normalize as normalizer
        left = {"html": "<b>same</b>", "title": "Title", "redirect": "/thy/trace/1/main"}
        right = {**left, "redirect": "/thy/trace/2/main"}
        with mock.patch.object(normalizer, "canon_html", wraps=normalizer.canon_html) as html:
            a, b = normalizer.canon_json_pair(json.dumps(left), json.dumps(right))
            self.assertEqual(a, b)
            html.assert_not_called()
        for a, b in [(True, 1), (1, 1.0), (0.0, -0.0), ({"x": 1}, {"y": 1}),
                     ([1], [1, 2]), ({"html": "<b>x</b>"}, {"html": "<i>x</i>"})]:
            left, right = normalizer.canon_json_pair(json.dumps(a), json.dumps(b))
            self.assertNotEqual(left, right)
        self.assertEqual(normalizer.canon_json_pair("not JSON", "null"),
                         (normalizer.canon_json("not JSON"), normalizer.canon_json("null")))

    def test_closing_tags_comments_and_doctypes_are_significant(self):
        for body in ["one<!-- comment --> two", "one</stray> two", "one</br> two"]:
            self.assertNotEqual(WEB_DIFF.canon("html", body), WEB_DIFF.canon("html", "one two"))
        for a, b in [("<div><b>x</div>", "<div><b>x</b></div>"),
                     ("<b>x", "<b>x</b>"),
                     ("<!DOCTYPE html><html></html>", "<html></html>")]:
            self.assertNotEqual(WEB_DIFF.canon("html", a), WEB_DIFF.canon("html", b))

    def test_html_source_is_preserved_even_when_the_parser_ignores_it(self):
        for body in ["<script>x", "<style>y", "<b>x</B >", "&amp", "&#39",
                     "<?instruction x?>", "<![unknown]>", "<!-- unfinished",
                     "α\r\n<b>x</b>\n尾", "<b/>tail"]:
            self.assertEqual(WEB_DIFF.canon("html", body), body)
        self.assertEqual(
            WEB_DIFF.canon("html", '<p>Loaded at 12:34 from &quot;file&quot;)</p>'),
            '<p>Loaded at #)</p>',
        )

    def test_workdir_preparation_and_legacy_literal_paths(self):
        import web_normalize as normalizer
        roots = ("/outer", "/outer/inner", "/outer", None)
        self.assertEqual(WEB_DIFF.canon("text", "/outer/inner/x", roots), "/WEB-WORKDIR/x")
        self.assertEqual(WEB_DIFF.canon("text", "/tmp/tmp.literal/x"), "/tmp/tmp.literal/x")
        self.assertEqual(normalizer.prepare_workdirs(roots), ("/outer/inner", "/outer"))

    def test_attribute_class_order_and_interior_whitespace_are_significant(self):
        for a, b in [
            ('<a href="x" class="link">x</a>', '<a class="link" href="x">x</a>'),
            ('<b class="one two">x</b>', '<b class="two one">x</b>'),
            ('<b class="one two">x</b>', '<b class="one  two">x</b>'),
            ('<b>one two</b>', '<b>one  two</b>'),
            ('<b>one two</b>', '<b>one\ntwo</b>'),
        ]:
            for kind in ('html', 'json'):
                left, right = (a, b) if kind == 'html' else (json.dumps({'html': a}), json.dumps({'html': b}))
                self.assertNotEqual(WEB_DIFF.canon(kind, left), WEB_DIFF.canon(kind, right))
        self.assertNotEqual(WEB_DIFF.canon('html', '<b> one </b>'), WEB_DIFF.canon('html', '<b>one</b>'))

    def test_html_serialization_and_boundary_whitespace_are_significant(self):
        for a, b in [
            ('<input disabled>', '<input disabled="">'),
            ("<a href='x'>x</a>", '<a href="x">x</a>'),
            ('<b>x</b>', '<b >x</b>'),
            ('<b>x</b>', ' <b>x</b> '),
            ('<b>x</b><i>y</i>', '<b>x</b> <i>y</i>'),
            ('&#39;', '&apos;'), ('&gt;', '>'),
            ('<a title="Tamarin version x" href="one">', '<a title="Tamarin version x" href="two">'),
        ]:
            self.assertNotEqual(WEB_DIFF.canon('html', a), WEB_DIFF.canon('html', b))

    def test_layout_and_void_tag_spellings_are_preserved(self):
        canonical = lambda s: WEB_DIFF.canon("html", s)
        self.assertNotEqual(canonical("a<br>b"), canonical("a<br/>b"))
        self.assertNotEqual(canonical("a<br>b"), canonical("a b"))
        self.assertNotEqual(canonical("<pre>a</pre>"), canonical("a"))
        self.assertNotEqual(
            canonical('<html><head><script src="x"></script></head><body>x</body></html>'),
            canonical('<html><head><script src="x"></script></script></head><body>x</body></html>'),
        )

    def test_highlighting_and_proof_status_are_significant(self):
        for kind in ("html", "json"):
            def canonical(body):
                if kind == "json":
                    body = json.dumps({"title": body})
                return WEB_DIFF.canon(kind, body)

            plain = canonical("lemma example")
            highlighted = canonical('<span class="hl_keyword">lemma</span> example')
            self.assertNotEqual(plain, highlighted)
            self.assertNotEqual(
                canonical('<span class="hl_good">lemma example</span>'),
                canonical('<span class="hl_bad">lemma example</span>'),
            )
            self.assertNotEqual(
                canonical('<span style="color: red">example</span>'),
                canonical('<span style="color: green">example</span>'),
            )

    def test_invalid_source_case_routes_are_compared(self):
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            urls = [f"/thy/trace/1/{route}/cases/raw/0/0"
                    for route in ("json", "graph", "interactive-graph-def")]
            row = {"kind": "html", "status": 500, "body": "bounds error"}
            for other, expected in ((row, "MATCH"),
                                    ({**row, "status": 404}, "DIFF"),
                                    (None, "MISSING_RS")):
                for side, manifest in (("hs", dict.fromkeys(urls, row)),
                                       ("rs", dict.fromkeys(urls, other) if other else {})):
                    (root / f"{side}.json").write_text(json.dumps({
                        "manifest": manifest, "capped": False,
                    }))
                args = ["web_diff.py", str(root / "hs.json"),
                        str(root / "rs.json"), str(root / "out.tsv")]
                with mock.patch("sys.argv", args), mock.patch("builtins.print"):
                    WEB_DIFF.main()
                rows = (root / "out.tsv").read_text().splitlines()
                self.assertEqual(len(rows), 3)
                self.assertTrue(all(row.split("\t")[1] == expected for row in rows))

    def test_equal_bodies_skip_canonicalization_but_metadata_still_matters(self):
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            row = {"kind": "html", "status": 200, "body": "<b>same</b>"}
            for changed, expected in (({}, "MATCH"), ({"status": 404}, "DIFF"),
                                      ({"kind": "text"}, "DIFF")):
                for side, value in (("hs", row), ("rs", {**row, **changed})):
                    (root / f"{side}.json").write_text(json.dumps({
                        "manifest": {"/page": value}, "capped": True,
                    }))
                args = ["web_diff.py", str(root / "hs.json"),
                        str(root / "rs.json"), str(root / "out.tsv")]
                with mock.patch("sys.argv", args), \
                        mock.patch("builtins.print"), \
                        mock.patch.object(WEB_DIFF, "canon", wraps=WEB_DIFF.canon) as canon:
                    WEB_DIFF.main()
                self.assertEqual(canon.call_count, 0 if not changed else 2)
                rows = (root / "out.tsv").read_text().splitlines()
                self.assertEqual(len(rows), 3)  # both caps survive the shortcut
                self.assertEqual(rows[-1].split("\t")[1], expected)

    def test_long_urls_with_the_same_prefix_do_not_collide(self):
        prefix = "/thy/trace/1/main/proof/" + "case/" * 50
        left = WEB_DIFF.safe_name(prefix + "left")
        right = WEB_DIFF.safe_name(prefix + "right")
        self.assertNotEqual(left, right)
        self.assertLessEqual(len(left), 168)

    def test_name_and_url_keys_are_stable(self):
        url = "/thy/trace/1/main/message?proof=1"
        self.assertEqual(
            WEB_DIFF.safe_name(url),
            "_thy_trace_1_main_message_proof=1__c21ac20dd08016f7",
        )
        self.assertEqual(
            WEB_URL_KEY.norm_url_key(url), "/thy/trace/#/main/message?proof=1"
        )
        self.assertEqual(
            WEB_URL_KEY.norm_url_key("/thy/equiv/42/overview"),
            "/thy/equiv/#/overview",
        )

    def test_comparison_normalizes_each_manifest_workdir(self):
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            url = "/thy/trace/#/main/proof/example"
            hs_root = "/cache/web-work/run.HASKELL"
            rs_root = "/cache/web-work/run.RUST"
            common = {"kind": "text", "status": 200}
            for side, workdir in (("hs", hs_root), ("rs", rs_root)):
                doc = {
                    "workdir": workdir,
                    "manifest": {url: {
                        **common,
                        "body": f"oracle located at {workdir}/thy/oracle",
                    }},
                }
                (root / f"{side}.json").write_text(json.dumps(doc))
            subprocess.run(
                [
                    "python3",
                    str(HERE / "web_diff.py"),
                    str(root / "hs.json"),
                    str(root / "rs.json"),
                    str(root / "out.tsv"),
                ],
                check=True,
                capture_output=True,
                text=True,
            )
            self.assertEqual(
                (root / "out.tsv").read_text().split("\t")[1], "MATCH"
            )

    def test_workdir_normalization_handles_serialized_escaping(self):
        hs_root = '/cache/web&oracle"hs\'branch'
        rs_root = '/cache/web&oracle"rs\'branch'
        roots = (hs_root, rs_root)

        def escaped(root):
            return html.escape(root, quote=True).replace("&#x27;", "&#39;")

        hs = WEB_DIFF.canon(
            "html",
            f'<a href="{escaped(hs_root)}/x">'
            f"{escaped(hs_root)}</a>",
            roots,
        )
        rs = WEB_DIFF.canon(
            "html",
            f'<a href="{escaped(rs_root)}/x">'
            f"{escaped(rs_root)}</a>",
            roots,
        )
        self.assertEqual(hs, '<a href="/WEB-WORKDIR/x">/WEB-WORKDIR</a>')
        self.assertEqual(rs, hs)
        self.assertNotEqual(
            WEB_DIFF.canon(
                "html",
                f'<a href="{escaped(rs_root)}/x">changed</a>',
                roots,
            ),
            hs,
        )

        hs_json_root = '/cache/web\\oracle"hs'
        rs_json_root = '/cache/web\\oracle"rs'
        json_roots = (hs_json_root, rs_json_root)
        hs = WEB_DIFF.canon(
            "json",
            json.dumps({"nested": [{"path": f"{hs_json_root}/x"}]}),
            json_roots,
        )
        rs = WEB_DIFF.canon(
            "json",
            json.dumps({"nested": [{"path": f"{rs_json_root}/x"}]}),
            json_roots,
        )
        self.assertEqual(
            hs,
            '{\n "nested": [\n  {\n   "path": "/WEB-WORKDIR/x"\n  }\n ]\n}',
        )
        self.assertEqual(rs, hs)
        self.assertNotEqual(
            WEB_DIFF.canon(
                "json",
                json.dumps({"nested": [{"path": f"{rs_json_root}/changed"}]}),
                json_roots,
            ),
            hs,
        )


class PageFetching(unittest.TestCase):
    def test_fetches_overlap_but_results_keep_plan_order_and_http_failures(self):
        barrier = threading.Barrier(2)
        def fetch(base, path):
            barrier.wait(timeout=5)
            return (404 if path == "missing" else 200, "text/plain", path)
        paths = ["one", "missing", "three", "four"]
        with mock.patch.object(WEB_CRAWL, "http_get", side_effect=fetch):
            results = list(WEB_CRAWL.fetch_pages("http://localhost", paths, 2))
        self.assertEqual([p for p, _ in results], paths)
        self.assertEqual(results[1][1], (404, "text/plain", "missing"))

    def test_serial_and_parallel_crawls_record_the_same_plan(self):
        def fetch(base, path):
            if "/overview/help" in path:
                return 200, "text/html", '<a href="/thy/trace/1/main/proof/demo">demo</a>'
            if "/autoprove/" in path:
                return 200, "application/json", '{"redirect":"/thy/trace/2/overview/proof/demo"}'
            if "/overview/proof/" in path:
                return 200, "text/html", (
                    '<a href="/thy/trace/2/main/proof/demo/_">step</a>'
                    '<a href="/thy/trace/2/main/method/demo/1">method</a>')
            if "/main/method/" in path:
                self.assertIs(threading.current_thread(), threading.main_thread())
            return 200, "text/plain", path
        with tempfile.TemporaryDirectory() as td:
            output = pathlib.Path(td) / "crawl.json"
            docs = []
            for workers in (1, 2):
                with mock.patch.object(WEB_CRAWL, "http_get", side_effect=fetch), \
                        mock.patch.dict(os.environ, {"WEB_FETCH_JOBS": str(workers)}), \
                        mock.patch("sys.argv", ["crawl", "http://localhost", str(output)]), \
                        mock.patch("builtins.print"):
                    WEB_CRAWL.main()
                docs.append(json.loads(output.read_text()))
            self.assertEqual(docs[0], docs[1])
            urls = list(docs[0]["manifest"])
            prove = next(i for i, url in enumerate(urls) if "/autoprove/" in url)
            step = urls.index("/thy/trace/#/main/proof/demo/_")
            self.assertLess(prove, step)
            self.assertLess(urls.index("/thy/trace/#/main/method/demo/1"), step)


class ProofCacheReads(unittest.TestCase):
    def test_truncated_gzip_is_rejected_before_running_rust(self):
        run_shell(r'''
set -e
. scripts/gate_common.sh
source <(sed -n '/^rs_result()/p; /^rs_one() {/,/^}/p' scripts/corpus_file_diff.sh)
CACHE=$HARNESS_TMP CORPUS_ROOT=$HARNESS_TMP
printf theory > "$HARNESS_TMP/input.spthy"
ckey() { echo key; }
flags_for() { :; }
comparison_identity_unchanged() { return 0; }
printf 'proof\n' | gzip > "$CACHE/key.full.gz"
printf '0\n' > "$CACHE/key.rc"
cat > "$HARNESS_TMP/rs" <<'EOF'
#!/bin/sh
printf 'proof\n'
EOF
chmod +x "$HARNESS_TMP/rs"
RS_PATH=$HARNESS_TMP/rs MAUDE=unused FILE_TIMEOUT=10 DERIVCHECK_TIMEOUT=0
rs_one input.spthy > "$HARNESS_TMP/result"
grep $'\tMATCH\t' "$HARNESS_TMP/result"
printf '1\n' > "$CACHE/key.rc"
rs_one input.spthy > "$HARNESS_TMP/result"
grep $'\tRC_DIFF\t' "$HARNESS_TMP/result"
printf '0\n' > "$CACHE/key.rc"
printf 'different\n' | gzip > "$CACHE/key.full.gz"
rs_one input.spthy > "$HARNESS_TMP/result"
grep $'\tDIFF\t' "$HARNESS_TMP/result"
head -c -8 "$CACHE/key.full.gz" > "$CACHE/broken.gz"
mv "$CACHE/broken.gz" "$CACHE/key.full.gz"
RS_PATH=/must/not/be/run
rs_one input.spthy > "$HARNESS_TMP/result"
grep $'\tSKIP_NO_HS\t' "$HARNESS_TMP/result"
''')


class WebWorkers(unittest.TestCase):
    def test_interrupt_stops_active_crawls_and_removes_workdirs(self):
        run_shell(r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
HS_PORT=3021 RS_PORT=3022 JOBS=2
WEB_CACHE_SCRIPTS=$HARNESS_TMP
web_wait_port_free() { return 0; }
curl() { return 0; }
web_exec_server() { exec setsid sleep 60; }
cat > "$HARNESS_TMP/web_crawl.py" <<'PYTHON'
import os, signal, sys, time
from pathlib import Path
root = Path(os.environ["HARNESS_TMP"])
port = sys.argv[1].rsplit(":", 1)[1]
def stop(*_):
    (root / ("stopped-" + port)).touch()
    sys.exit(0)
signal.signal(signal.SIGTERM, stop)
(root / ("started-" + port)).touch()
time.sleep(60)
PYTHON
one_file() {
    WEB_ACTIVE_WORKDIR="$HARNESS_TMP/work-$HS_PORT"
    mkdir "$WEB_ACTIVE_WORKDIR"
    web_boot_crawl unused "$HS_PORT" "$WEB_ACTIVE_WORKDIR" unused hs '' ''
}
web_run_files "$HARNESS_TMP/out" a b & pool=$!
trap 'kill -TERM "$pool" 2>/dev/null || :; wait "$pool" || :' EXIT
for ((attempt=0; attempt<200; attempt++)); do
    [ -f "$HARNESS_TMP/started-3021" ] && [ -f "$HARNESS_TMP/started-3023" ] && break
    sleep 0.01
done
test "$attempt" -lt 200
started=$(gate_now_ms)
kill -TERM "$pool"
if wait "$pool"; then exit 1; fi
test "$(( $(gate_now_ms) - started ))" -lt 3000
trap - EXIT
for port in 3021 3023; do
    test -f "$HARNESS_TMP/stopped-$port"
    test ! -d "$HARNESS_TMP/work-$port"
done
''')

    def test_workers_use_distinct_ports_and_keep_rows_whole(self):
        run_shell(r'''
set -e
. scripts/web_cache.sh
HS_PORT=3021 RS_PORT=3022 JOBS=2
one_file() {
    # Rendezvous: both workers must run before either can finish.
    touch "$HARNESS_TMP/$HS_PORT"
    for ((attempt=0; attempt<100; attempt++)); do
        [ -f "$HARNESS_TMP/3021" ] && [ -f "$HARNESS_TMP/3023" ] && break
        sleep 0.01
    done
    [ "$attempt" -lt 100 ] || return 1
    printf '%s\t%s\t%s\n' "$1" "$HS_PORT" "$RS_PORT"
}
(web_run_files "$HARNESS_TMP/out" 'a file' b c d)
cut -f1 "$HARNESS_TMP/out" | sort > "$HARNESS_TMP/sorted"
printf 'a file\nb\nc\nd\n' > "$HARNESS_TMP/expected"
cmp "$HARNESS_TMP/sorted" "$HARNESS_TMP/expected"
awk -F '\t' 'NF != 3 || !(($2 == 3021 && $3 == 3022) || ($2 == 3023 && $3 == 3024)) { exit 1 }' "$HARNESS_TMP/out"
''')

    def test_idle_worker_takes_next_theory(self):
        run_shell(r'''
set -e
. scripts/web_cache.sh
HS_PORT=3021 RS_PORT=3022 JOBS=2
one_file() {
    if [ "$1" = slow ]; then
        for ((attempt=0; attempt<200; attempt++)); do
            [ -f "$HARNESS_TMP/finished" ] && break
            sleep 0.01
        done
        [ "$attempt" -lt 200 ] || return 1
    elif [ "$1" = third ]; then
        touch "$HARNESS_TMP/finished"
    fi
    echo "$1"
}
(web_run_files "$HARNESS_TMP/out" slow second third)
test "$(wc -l < "$HARNESS_TMP/out")" = 3
''')

    def test_worker_failure_and_invalid_ports_fail_the_run(self):
        run_shell(r'''
set -e
. scripts/web_cache.sh
HS_PORT=3021 RS_PORT=3022 JOBS=2
one_file() { [ "$1" != bad ] || return 1; echo "$1"; }
if (web_run_files "$HARNESS_TMP/out" good bad); then exit 1; fi
for JOBS in 0 -1 junk 999999999999999999999; do
    if (web_run_files "$HARNESS_TMP/out" good bad); then exit 1; fi
done
JOBS=2 RS_PORT=3023
if (web_run_files "$HARNESS_TMP/out" good bad); then exit 1; fi
RS_PORT=65535
if (web_run_files "$HARNESS_TMP/out" good bad); then exit 1; fi
JOBS=1 RS_PORT=3022
(web_run_files "$HARNESS_TMP/serial" good another)
test "$(cat "$HARNESS_TMP/serial")" = "$(printf 'good\nanother')"
''')


class CacheProfiles(unittest.TestCase):
    def test_manifest_fields_round_trip_and_external_path_identity(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
original=$'dir/with\ttab/and\nnewline'
encoded=$(manifest_encode "$original")
manifest_decode_into "$encoded" decoded
test "$decoded" = "$original"
case "$encoded" in *$'\t'*|*$'\n'*) exit 1;; esac
if manifest_decode_into x:0 invalid; then exit 1; fi
if manifest_decode_into x:00 invalid; then exit 1; fi
# Adjacent zero nibbles across byte boundaries are not a NUL byte.
manifest_decode_into x:700a decoded
test "$decoded" = $'p\n'
if manifest_decode_into x:7000 invalid; then exit 1; fi

# Absolute includes have no staged alias, but their physical identity still
# distinguishes equal-content files in different locations.
t=$HARNESS_TMP
printf same > "$t/a"; printf same > "$t/b"
root=$(manifest_encode "$t/root")
a=$(manifest_encode "$t/a")
b=$(manifest_encode "$t/b")
empty=$(manifest_encode '')
ha=$(_include_shas_from_manifest "$(printf 'S\t%s\t%s\nS\t%s\t%s\n' "$root" "$root" "$a" "$empty")")
hb=$(_include_shas_from_manifest "$(printf 'S\t%s\t%s\nS\t%s\t%s\n' "$root" "$root" "$b" "$empty")")
test "$ha" != "$hb"
'''
        )

    def test_execution_identity_uses_versions_across_binary_builds(self):
        run_shell(r'''
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
printf '%s\n' '#!/bin/sh' 'echo 3.5.1' > "$t/maude-a"
printf '%s\n' '#!/bin/sh' '# another platform build' 'echo 3.5.1' > "$t/maude-b"
chmod +x "$t/maude-a" "$t/maude-b"
execution_fingerprint "$t/maude-a" 30
first=$EXEC_FP
execution_fingerprint "$t/maude-b" 30
test "$first" = "$EXEC_FP"
execution_fingerprint "$t/maude-b" 31
test "$first" != "$EXEC_FP"
printf '%s\n' '#!/bin/sh' 'echo 3.6.0' > "$t/maude-b"
execution_fingerprint "$t/maude-b" 30
test "$first" != "$EXEC_FP"
printf '%s\n' '#!/bin/sh' 'exit 1' > "$t/maude-b"
if execution_fingerprint "$t/maude-b" 30; then exit 1; fi
''')

    def test_oracle_identity_tracks_revision_and_patches_across_rebuilds(self):
        run_shell(r'''
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
for build in a b; do
    printf '%s\n' '#!/bin/sh' "# build $build" 'echo tamarin-prover 1.13.0' \
        'echo "Git revision: abc123, branch: main"' > "$t/hs-$build"
    chmod +x "$t/hs-$build"
    printf 'binary_sha256=%s\npatch_series_sha256=patch-a\n' \
        "$(binary_sha256 "$t/hs-$build")" > "$t/hs-$build.tamarin-rs-oracle"
done
hs_fingerprint "$t/hs-a"
first=$HS_FP
hs_fingerprint "$t/hs-b"
test "$first" = "$HS_FP"
sed -i 's/patch-a/patch-b/' "$t/hs-b.tamarin-rs-oracle"
hs_fingerprint "$t/hs-b"
test "$first" != "$HS_FP"
sed -i 's/abc123/def456/' "$t/hs-a"
printf 'binary_sha256=%s\npatch_series_sha256=patch-a\n' \
    "$(binary_sha256 "$t/hs-a")" > "$t/hs-a.tamarin-rs-oracle"
hs_fingerprint "$t/hs-a"
test "$first" != "$HS_FP"
''')

    def test_oracle_version_probe_uses_the_configured_maude(self):
        run_shell(r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
printf '%s\n' '#!/bin/sh' 'echo 3.5.1' > "$t/backend"
cat > "$t/hs" <<'SH'
#!/bin/sh
case "$1" in --with-maude=*) backend=${1#*=} ;; *) exit 1 ;; esac
"$backend" --version >/dev/null || exit 1
echo 'tamarin-prover 1.13.0'
SH
chmod +x "$t/backend" "$t/hs"
# The backend has no default executable name; only the explicit path works.
oracle_rev_check "$t/hs" "$t/backend" "$t"
MAUDE_PATH="$t/backend" WEB_WORK_ROOT="$t/work" WEB_CACHE_ROOT="$t/cache"
unset HS_FP
web_cache_init "$t" scripts "$t/hs" 2
''')

    def test_oracle_validation_reuses_one_probe_and_checks_the_attestation(self):
        run_shell(r'''
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
export TEST_ORACLE_PIN=$(git rev-parse :tamarin-prover)
export TEST_ORACLE_CALLS="$t/calls"
printf '%s\n' '#!/bin/sh' 'echo 3.5.1' > "$t/backend"
cat > "$t/hs" <<'SH'
#!/bin/sh
case "$1" in --with-maude=*) ;; *) exit 1 ;; esac
echo called >> "$TEST_ORACLE_CALLS"
echo 'tamarin-prover 1.13.0'
echo "Git revision: $TEST_ORACLE_PIN (with uncommited changes), branch: HEAD"
SH
chmod +x "$t/hs" "$t/backend"
series=$(patch_series_fingerprint "$PWD")
printf 'binary_sha256=%s\npin=%s\npatch_series_sha256=%s\n' \
    "$(binary_sha256 "$t/hs")" "$TEST_ORACLE_PIN" "$series" > "$t/hs.tamarin-rs-oracle"
oracle_rev_check "$t/hs" "$t/backend" "$PWD"
test "$(wc -l < "$TEST_ORACLE_CALLS")" = 1
test "$ORACLE_SOURCE_STATUS" = verified
test "$ORACLE_REVISION" = "$TEST_ORACLE_PIN"
sed -i 's/^patch_series_sha256=.*/patch_series_sha256=wrong/' "$t/hs.tamarin-rs-oracle"
if (oracle_rev_check "$t/hs" "$t/backend" "$PWD") 2>"$t/error"; then exit 1; fi
grep -F 'different patch series' "$t/error"
printf '\n# replaced binary\n' >> "$t/hs"
if (oracle_rev_check "$t/hs" "$t/backend" "$PWD") 2>"$t/error"; then exit 1; fi
grep -F 'does not match any available setup.sh source attestation' "$t/error"
''')

    def test_summary_uses_recorded_input_identity(self):
        run_shell(r'''
set -e
CACHE=$HARNESS_TMP
RESULTS_TSV=$HARNESS_TMP/results
EXEC_FP_SALT=exec HS_FP_SALT=oracle
printf 'deleted.spthy\tMATCH\t1\t1\t0\tinput1\toutput1\nmissing.spthy\tRC_DIFF\t1\t1\t0\tinput2\toutput2\nskipped.spthy\tSKIP_NO_HS\t0\t0\t0\t-\t-\n' > "$RESULTS_TSV"
touch "$CACHE/input1__eexec__boracle__out2.rc"
ckey() { echo 'summary unexpectedly rebuilt an input key' >&2; return 1; }
source <(sed -n '/^rc_unknown=0$/,/^done < "$RESULTS_TSV"$/p' scripts/corpus_file_diff.sh)
test "$rc_unknown" = 1
''')

    def test_binary_metadata_fast_path_and_replacements(self):
        run_shell(r'''
set -e
. scripts/gate_common.sh
p=$HARNESS_TMP/binary
printf original > "$p"
capture_binary_identity "$p" digest_value state_value
# An unchanged executable requires no content read.
binary_sha256() { echo hashed >> "$HARNESS_TMP/hashes"; file_sha256 "$1"; }
binary_identity_unchanged "$p" "$digest_value" "$state_value"
test ! -e "$HARNESS_TMP/hashes"
# Metadata-only changes and callers without metadata still verify the bytes.
touch -d '2001-01-01' "$p"
binary_identity_unchanged "$p" "$digest_value" "$state_value"
binary_identity_unchanged "$p" "$digest_value"
test "$(wc -l < "$HARNESS_TMP/hashes")" = 2
capture_binary_identity "$p" digest_value state_value
cp -p "$p" "$HARNESS_TMP/timestamps"
printf modified > "$p"
touch -r "$HARNESS_TMP/timestamps" "$p"
if binary_identity_unchanged "$p" "$digest_value" "$state_value"; then exit 1; fi
# Replacing a target with the same size/mtime must also be detected.
cp -p "$HARNESS_TMP/timestamps" "$p"
capture_binary_identity "$p" digest_value state_value
printf replaced > "$HARNESS_TMP/new"
touch -r "$p" "$HARNESS_TMP/new"
mv "$HARNESS_TMP/new" "$p"
if binary_identity_unchanged "$p" "$digest_value" "$state_value"; then exit 1; fi
ln -s "$HARNESS_TMP/timestamps" "$HARNESS_TMP/link"
capture_binary_identity "$HARNESS_TMP/link" digest_value state_value
ln -sfn "$p" "$HARNESS_TMP/link"
if binary_identity_unchanged "$HARNESS_TMP/link" "$digest_value" "$state_value"; then exit 1; fi
rm "$p"
if binary_identity_unchanged "$p" "$digest_value" "$state_value"; then exit 1; fi
''')

    def test_producer_and_comparison_identities_detect_their_own_tools(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
printf '%s\n' '#!/bin/sh' 'echo hs-one' > "$t/hs"; printf '%s\n' '#!/bin/sh' 'echo 3.5.1' > "$t/maude"; printf rs > "$t/rs"
chmod +x "$t/hs" "$t/maude" "$t/rs"
hs_fingerprint "$t/hs"
execution_fingerprint "$t/maude" 30
rs_fingerprint "$t/rs"
producer_identity_unchanged
comparison_identity_unchanged
printf changed > "$t/rs"
producer_identity_unchanged
if comparison_identity_unchanged; then exit 1; fi
printf rs > "$t/rs"
rs_fingerprint "$t/rs"
printf changed > "$t/maude"
if producer_identity_unchanged; then exit 1; fi
'''
        )

    def test_web_profile_initialization_is_serialized(self):
        run_shell(
            r'''
set -e
t=$HARNESS_TMP
mkdir -p "$t/cache"
printf '%s\n' '#!/bin/sh' 'echo hs-one' > "$t/hs"; printf '%s\n' '#!/bin/sh' 'echo 3.5.1' > "$t/maude"
chmod +x "$t/hs" "$t/maude"
run_init() {
  CACHE="$t/cache" MAUDE_PATH="$t/maude" bash -c '
    . scripts/gate_common.sh
    . scripts/web_cache.sh
    web_cache_init "$HARNESS_TMP" scripts "$HARNESS_TMP/hs" "$1"
  ' _ "$1"
}
set +e
run_init one & a=$!
run_init two & b=$!
wait "$a"; ra=$?
wait "$b"; rb=$?
set -e
test $((ra == 0)) -ne $((rb == 0))
test -s "$t/cache/PROFILE"
'''
        )

    def test_port_polling_uses_short_sleeps_and_elapsed_deadline(self):
        run_shell(r'''
set -e
. scripts/web_cache.sh
# Model 100 ms sleeps and 200 ms probes without a wall-clock-sensitive test.
echo 0 > "$HARNESS_TMP/clock"
gate_now_ms() { cat "$HARNESS_TMP/clock"; }
sleep() {
    test "$1" = 0.1
    echo "$(( $(gate_now_ms) + 100 ))" > "$HARNESS_TMP/clock"
}
web_port_free() {
    echo "$(( $(gate_now_ms) + 200 ))" > "$HARNESS_TMP/clock"
    return 1
}
if PORT_FREE_TIMEOUT=1 web_wait_port_free 3021; then exit 1; fi
test "$(gate_now_ms)" = 1200
''')

    def test_web_shutdown_waits_for_the_complete_process_group(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
setsid bash -c 'trap "" TERM; sleep 30 & echo $! > "$1/child"' _ "$HARNESS_TMP" &
leader=$!
wait "$leader"
child=$(cat "$HARNESS_TMP/child")
kill -0 "$child"
SERVER_STOP_TIMEOUT=1 web_stop_group "$leader"
for _ in {1..20}; do
  state=$(ps -o stat= -p "$child" 2>/dev/null || true)
  case "$state" in ''|Z*) exit 0;; esac
  sleep .1
done
exit 1
'''
        )

    def test_shared_web_lifecycle_refuses_an_occupied_port(self):
        with socket.socket() as listener:
            listener.bind(("127.0.0.1", 0))
            listener.listen()
            port = listener.getsockname()[1]
            run_shell(
                r'''
set -e
. scripts/web_cache.sh
if web_port_free "$WEB_TEST_PORT"; then exit 1; fi
declare -F web_boot_crawl >/dev/null
''',
                env={"WEB_TEST_PORT": str(port)},
            )

    def test_isolated_python_ignores_a_stale_local_bytecode_cache(self):
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            module = root / "value.py"
            module.write_text("VALUE = 1\n")
            env = clean_environment()
            env["PYTHONPATH"] = td
            subprocess.run(["python3", "-c", "import value"], env=env, check=True)
            old_mtime = module.stat().st_mtime
            module.write_text("VALUE = 2\n")  # same size as the cached source
            os.utime(module, (old_mtime, old_mtime))
            run = run_shell(
                r'''
. scripts/web_cache.sh
web_python_isolated "$HARNESS_TMP/fresh-pycache" \
    python3 -c 'import value; print(value.VALUE)'
''',
                temp_dir=td,
                env=env,
            )
            self.assertEqual(run.stdout.strip(), "2")

    def test_crawl_lemma_metadata_is_required_and_uses_load_flags(self):
        run_shell(
            r'''
set -e
. scripts/web_cache.sh
parser_input_manifest() {
    test "$1" = theory.spthy
    test "$2" = '-D=ACTIVE'
    printf 'M\thas_lemmas\t%s\n' "$present"
}
present=0
test "$(web_crawl_args_for_theory theory.spthy '-D=ACTIVE')" = --allow-no-lemmas
present=1
test -z "$(web_crawl_args_for_theory theory.spthy '-D=ACTIVE')"
present=invalid
if web_crawl_args_for_theory theory.spthy '-D=ACTIVE'; then exit 1; fi
parser_input_manifest() { return 1; }
if web_crawl_args_for_theory theory.spthy; then exit 1; fi
parser_input_manifest() { printf 'S\troot\troot\n'; }
if web_crawl_args_for_theory theory.spthy; then exit 1; fi
'''
        )

    def test_diagnostics_publish_only_from_staging(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
mkdir -p "$t/staged" "$t/root"
ln -s "$t/root" "$t/root-link"
target=$(web_diagnostic_target "$t/root" '../../escape/file.spthy')
for alias in "$t/root/" "$t/root/./" "$t/root/sub/.." "$t/root-link"; do
    test "$target" = "$(web_diagnostic_target "$alias" '../../escape/file.spthy')"
done
test "$target" = "$(cd "$t" && web_diagnostic_target root '../../escape/file.spthy')"
case "$target" in "$t/root"/*) ;; *) exit 1;; esac
case "$target" in *'/../'*) exit 1;; esac
printf diagnostic > "$t/staged/page.diff"
test ! -e "$target/page.diff"

# Equivalent parent spellings must contend on the same lock.
lock_id=$(printf '%s' "$target" | sha256sum | cut -c1-16)
exec {held_fd}>"$t/root/.web-diagnostics.$lock_id.lock"
flock "$held_fd"
flock() {
    if [ "${1:-}" != -u ]; then
        readlink "/proc/$BASHPID/fd/$1" > "$t/flock-path"
        : > "$t/flock-entered"
    fi
    command flock "$@"
}
(
    exec {held_fd}>&-
    web_publish_diagnostics "$t/staged" "$t/root-link/../root/$(basename "$target")"
    : > "$t/finished"
) & publisher=$!
for _ in {1..100}; do
    [ ! -e "$t/flock-entered" ] || break
    sleep .01
done
test -e "$t/flock-entered"
test "$(cat "$t/flock-path")" = "$t/root/.web-diagnostics.$lock_id.lock"
test ! -e "$t/finished"
flock -u "$held_fd"; exec {held_fd}>&-
wait "$publisher"
test -e "$t/finished"
test "$(cat "$target/page.diff")" = diagnostic
test -d "$target" && test ! -L "$target"

# A failed staging copy leaves the previously published tree untouched.
rm "$t/staged/page.diff"
printf replacement > "$t/staged/other.diff"
cp() { return 1; }
if web_publish_diagnostics "$t/staged" "$target"; then exit 1; fi
test "$(cat "$target/page.diff")" = diagnostic
test ! -e "$target/other.diff"
unset -f cp
web_publish_diagnostics "$t/staged" "$target"
test ! -e "$target/page.diff"
test "$(cat "$target/other.diff")" = replacement

rm "$t/staged/other.diff"
web_publish_diagnostics "$t/staged" "$target"
test ! -e "$target"
'''
        )

    def test_conservative_manifest_catches_parser_omissions(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
mkdir -p "$t/sub"
printf '#include "sub/hidden.spthy"\n' > "$t/root.spthy"
printf 'first\n' > "$t/sub/hidden.spthy"
parser_input_manifest() { printf 'S\t%s\troot.spthy\n' "$1"; }
k1=$(input_content_key "$t/root.spthy")
printf 'second\n' > "$t/sub/hidden.spthy"
k2=$(input_content_key "$t/root.spthy")
test "$k1" != "$k2"
printf '#!/bin/sh\nfirst\n' > "$t/oracle-hidden"
k3=$(input_content_key "$t/root.spthy")
printf '#!/bin/sh\nsecond\n' > "$t/oracle-hidden"
k4=$(input_content_key "$t/root.spthy")
test "$k3" != "$k4"

# Syntax-invalid parity fixtures still get a conservative, content-sensitive
# identity instead of becoming permanently uncacheable.
parser_input_manifest() { echo 'syntax error' >&2; return 3; }
k5=$(input_content_key "$t/root.spthy")
printf 'third\n' > "$t/sub/hidden.spthy"
k6=$(input_content_key "$t/root.spthy")
test "$k5" != "$k6"
'''
        )

    def test_conservative_manifest_accepts_quoted_text_that_is_no_path(self):
        run_shell(
            r"""
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
# A formula quoted on one line can be longer than a file name may be. Asking
# whether it names a file then fails with ENAMETOOLONG, which Python 3.12
# raises instead of answering no.
formula=$(printf 'x%.0s' $(seq 300))
printf 'lemma l:\n  "%s"\nheuristic: o "ranking.py"\n' "$formula" > "$t/root.spthy"
printf '#!/bin/sh\nfirst\n' > "$t/ranking.py"
chmod +x "$t/ranking.py"
parser_input_manifest() { printf 'S\t%s\troot.spthy\n' "$1"; }
k1=$(input_content_key "$t/root.spthy")
# A quoted path to an executable beside the theory is still keyed.
printf '#!/bin/sh\nsecond\n' > "$t/ranking.py"
k2=$(input_content_key "$t/root.spthy")
test "$k1" != "$k2"
"""
        )

    def test_manifest_fallback_uses_exit_status_not_diagnostic_text(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
printf 'theory T begin end\n' > "$t/root.spthy"
parser_input_manifest() { echo 'arbitrary diagnostic wording' >&2; return "$status"; }
for status in 1 2 127 139; do
    if input_manifest "$t/root.spthy" 2>"$t/error"; then
        echo "expected fatal manifest status $status to prevent caching" >&2
        exit 1
    fi
    grep -Fq 'arbitrary diagnostic wording' "$t/error"
done
status=3
input_manifest "$t/root.spthy" > "$t/manifest"
test -s "$t/manifest"
'''
        )

    def test_cache_root_is_shared_and_migrates_main_legacy_directory(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
git init -q "$t/repo"
mkdir -p "$t/repo/scripts/.old"
printf preserved > "$t/repo/scripts/.old/entry"
resolved=$(shared_cache_dir "$t/repo" proof "$t/repo/scripts/.old")
test "$resolved" = "$t/repo/scripts/.gate_cache/proof"
test -f "$resolved/entry"
test ! -e "$t/repo/scripts/.old"
'''
        )

    def test_nonweb_proof_cache_publication_and_validation(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/proof_diff_common.sh
t=$HARNESS_TMP
printf payload > "$t/source"
cache_entry_lock "$t" key fd
cache_publish_proof "$t/key.rc" "$t/key.full.gz" 0 "$t/source"
cache_gzip_valid "$t/key.full.gz"
proof_cache_result "$t/key.rc" "$t/key.full.gz" status
test "$status" = 0
test "$(gzip -dc "$t/key.full.gz")" = payload
cache_entry_unlock "$fd"
printf invalid > "$t/key.rc"
if proof_cache_result "$t/key.rc" "$t/key.full.gz" status; then exit 1; fi
printf 124 > "$t/key.rc"
if proof_cache_result "$t/key.rc" "$t/key.full.gz" status; then exit 1; fi
rm -f "$t/key.rc" "$t/key.full.gz"
# The payload helper must stop if the status sidecar cannot be published.
cache_publish_text() { return 1; }
if cache_publish_proof "$t/key.rc" "$t/key.full.gz" 0 "$t/source"; then exit 1; fi
test ! -e "$t/key.full.gz"
printf broken > "$t/broken.gz"
if cache_gzip_valid "$t/broken.gz"; then exit 1; fi
'''
        )

    def test_silent_nonzero_run_is_transient(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
: > "$t/out"
: > "$t/err"
transient_silent_failure 1 "$t/out" "$t/err"
! transient_silent_failure 0 "$t/out" "$t/err"
printf diagnostic > "$t/err"
! transient_silent_failure 1 "$t/out" "$t/err"
'''
        )

    def test_shared_gate_output_has_one_writer(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
claim_output "$t/result.tsv" owner_fd
printf 'owner\n' > "$t/result.tsv"
(
    exec {owner_fd}>&-
    ! claim_output "$t/result.tsv" contender_fd
)
test "$(cat "$t/result.tsv")" = owner
exec {owner_fd}>&-
claim_output "$t/result.tsv" next_fd
test ! -s "$t/result.tsv"
'''
        )

    def test_missing_dep_info_input_marks_release_binary_stale(self):
        run = run_shell(
            r'''
. scripts/gate_common.sh
t=$HARNESS_TMP
mkdir -p "$t/repo/crates"
# An external/sealed executable's dep-info belongs to another source tree and
# is intentionally not interpreted against this checkout.
printf '#!/bin/sh\nexit 0\n' > "$t/external"
chmod +x "$t/external"
printf '%s: missing.rs\n' "$t/external" > "$t/external.d"
rs_stale_check "$t/external" "$t/repo"
test -n "$RS_FP"

# An in-tree Cargo target retains the strict source/dep-info freshness check.
mkdir -p "$t/repo/target/release"
bin="$t/repo/target/release/tamarin-rs"
printf '#!/bin/sh\nexit 0\n' > "$bin"
chmod +x "$bin"
printf '%s: missing.rs\n' "$bin" > "$bin.d"
rs_stale_check "$bin" "$t/repo"
''',
            check=False,
        )
        self.assertEqual(run.returncode, 2)
        self.assertIn("dep-info names missing source", run.stderr)

    def test_reference_generation_rejects_uncertified_proof_bytes(self):
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            corpus = root / "corpus"
            corpus.mkdir()
            theory = corpus / "t.spthy"
            theory.write_text("theory T begin\nend\n")
            (root / "allow").write_text("t.spthy\n")
            fake_bin = root / "fake-rs"
            fake_bin.write_text(
                "#!/usr/bin/env bash\n"
                "for arg in \"$@\"; do\n"
                "  if [ \"$arg\" = input-manifest ]; then\n"
                "    theory=${!#}; printf 'S\\t%s\\tt.spthy\\n' \"$theory\"; exit\n"
                "  fi\n"
                "done\n"
                "printf 'certified output\\n'\n"
            )
            fake_hs = root / "fake-hs"
            fake_hs.write_text("#!/bin/sh\necho 'Git revision: fake'\n")
            fake_maude = root / "maude"
            fake_maude.write_text("#!/bin/sh\necho fake-maude\n")
            for path in (fake_bin, fake_hs, fake_maude):
                path.chmod(0o755)
            env = clean_environment()
            env.update(
                BIN=str(fake_bin),
                MAUDE_PATH=str(fake_maude),
                CORPUS=str(corpus),
                ALLOWLIST=str(root / "allow"),
                FLAGS_MAP=str(root / "no-flags"),
                REF=str(root / "ref"),
                HS_PATH=str(fake_hs),
                ALLOW_ORACLE_REV_MISMATCH="1",
                EXTRA_FLAGS="",
            )
            identities = subprocess.run(
                [
                    "bash",
                    "-c",
                    r'''
set -e
. scripts/gate_common.sh
hs_fingerprint "$HS_PATH"
execution_fingerprint "$MAUDE_PATH" 30
scope=$(input_scope_fingerprint "$CORPUS" "$FLAGS_MAP" t.spthy)
key=$(input_content_key "$CORPUS/t.spthy")
out=$(printf 'certified output\n' | sha256sum | cut -d' ' -f1)
proof=$(printf 't.spthy\t%s\t%s\n' "$key" "$out" | sha256sum | cut -d' ' -f1)
printf '%s\n%s\n%s\n%s\n' "$scope" "$proof" "$HS_FP" "$EXEC_FP"
''',
                ],
                cwd=HERE.parent,
                env=env,
                check=True,
                capture_output=True,
                text=True,
            ).stdout.splitlines()
            scope, proof, oracle, execution = identities
            cert = root / "cert.log"
            cert.write_text(
                "DONE_CORPUS_FILE_DIFF verdict=OK files=1 "
                f"scope_sha256={scope} proof_outputs_sha256={'0' * 64} "
                f"oracle_sha256={oracle} execution_sha256={execution}\n"
            )
            run = subprocess.run(
                [
                    "bash",
                    "scripts/rs_ref_check.sh",
                    "generate",
                    "--certified-by",
                    str(cert),
                ],
                cwd=HERE.parent,
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
            self.assertIn("outputs differ from the certifying", run.stderr)
            self.assertFalse((root / "ref").exists())
            cert.write_text(
                "DONE_CORPUS_FILE_DIFF verdict=OK files=1 "
                f"scope_sha256={scope} proof_outputs_sha256={proof} "
                f"oracle_sha256={oracle} execution_sha256={execution}\n"
            )
            accepted = subprocess.run(
                [
                    "bash",
                    "scripts/rs_ref_check.sh",
                    "generate",
                    "--certified-by",
                    str(cert),
                ],
                cwd=HERE.parent,
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(accepted.returncode, 0, accepted.stdout + accepted.stderr)
            reference = (root / "ref").read_text()
            self.assertIn(f"# certified-proof-outputs-sha256: {proof}", reference)
            # The header names the log without the certifying machine's path.
            self.assertIn(
                f"# certified-by: {root.name}/cert.log (verdict=OK)\n", reference
            )
            self.assertNotIn(str(root), reference)

    def test_committed_records_name_files_without_machine_paths(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
test "$(portable_path_name "$t/repo/scripts/results/proof.x/run.log" "$t/repo")" = \
     scripts/results/proof.x/run.log
test "$(cd "$t" && portable_path_name repo/scripts/run.log "$t/repo")" = scripts/run.log
test "$(portable_path_name "$t/elsewhere/proof.x/run.log" "$t/repo")" = proof.x/run.log
test "$(portable_path_name "$t/repository/run.log" "$t/repo")" = repository/run.log
'''
        )

    def test_scope_certificate_includes_per_file_flags(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
mkdir -p "$t/corpus"
printf 'theory T begin\nend\n' > "$t/corpus/t.spthy"
input_manifest() { printf 'S\t%s\tt.spthy\n' "$1"; }
printf 't.spthy\t-D=A\n' > "$t/flags.tsv"
key=$(input_content_key "$t/corpus/t.spthy" '-D=A')
test "${#key}" -eq 64
first=$(input_scope_fingerprint "$t/corpus" "$t/flags.tsv" t.spthy)
printf 't.spthy\t-D=B\n' > "$t/flags.tsv"
second=$(input_scope_fingerprint "$t/corpus" "$t/flags.tsv" t.spthy)
test "$first" != "$second"
'''
        )

    def test_rs_reference_requires_full_certificate_before_proofs(self):
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            corpus = root / "corpus"
            corpus.mkdir()
            (corpus / "t.spthy").write_text("theory T begin\nend\n")
            (root / "allow").write_text("t.spthy\n")
            (root / "ref").write_text(
                "# maude: fake-maude\n"
                "# oracle: 123.456\n"
                "t.spthy\tstale\tdeadbeef\t1\n"
            )
            fake_bin = root / "fake-rs"
            fake_bin.write_text(
                "#!/bin/sh\n"
                "if [ \"$1\" = input-manifest ]; then\n"
                "  printf 'S\\t%s\\tt.spthy\\n' \"$2\"\n"
                "else\n"
                f"  touch {root / 'proved'}\n"
                "fi\n"
            )
            fake_maude = root / "maude"
            fake_maude.write_text("#!/bin/sh\necho fake-maude\n")
            fake_bin.chmod(0o755)
            fake_maude.chmod(0o755)
            env = clean_environment()
            env.update(
                BIN=str(fake_bin),
                MAUDE_PATH=str(fake_maude),
                CORPUS=str(corpus),
                ALLOWLIST=str(root / "allow"),
                FLAGS_MAP=str(root / "no-flags"),
                REF=str(root / "ref"),
            )
            run = subprocess.run(
                ["bash", "scripts/rs_ref_check.sh", "check"],
                cwd=HERE.parent,
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
            self.assertIn("valid 64-hex oracle certificate", run.stderr)
            self.assertFalse((root / "proved").exists())

    def test_web_flags_exclude_batch_only_modes(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
printf 'diff.spthy\t--diff\nauto.spthy\t--auto-sources\ndefine.spthy\t-D=A --stop-on-trace=seqdfs\n' \
    > "$t/flags.tsv"
WEB_FLAGS_MAP="$t/flags.tsv"
if web_flags_for diff.spthy 2>"$t/error"; then
    exit 1
fi
grep -F 'unsupported interactive flag for diff.spthy: --diff' "$t/error"
test "$(web_flags_for auto.spthy)" = '--auto-sources'
test "$(web_flags_for define.spthy)" = '-D=A --stop-on-trace=seqdfs'
WEB_FLAGS_MAP="$t/missing.tsv"
if web_flags_for define.spthy 2>"$t/error"; then
    exit 1
fi
grep -F "map is not readable: $t/missing.tsv" "$t/error"
'''
        )

    def test_manifest_follows_parser_preprocessing_and_heuristics(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
t=$HARNESS_TMP
mkdir -p "$t/corpus"
printf '%s\n' \
  'theory T begin' \
  '/* #include "commented-missing.spthy" */' \
  '#ifdef ACTIVE' \
  '#include "active-missing.spthy"' \
  '#else' \
  '#include /* gap */ "live.spthy"' \
  '#endif' \
  '#include "acc-item.spthy"' \
  'lemma x [heuristic=o   "rank"]: "T"' \
  'end' \
  '#include "trailing-missing.spthy"' > "$t/corpus/t.spthy"
: > "$t/corpus/live.spthy"
printf '%s\n' 'theory D begin' '#include "diff-item.spthy"' 'end' \
    > "$t/corpus/diff.spthy"
printf '%s\n' 'diffLemma observational [heuristic=o "diff-rank"]:' \
    > "$t/corpus/diff-item.spthy"
printf '%s\n' \
  'test blamed: "T"' \
  'lemma acc [heuristic=o "acc-rank"]:' \
  '  blamed accounts for "T"' > "$t/corpus/acc-item.spthy"
for rank in rank diff-rank acc-rank; do
    printf '#!/bin/sh\n' > "$t/corpus/$rank"
done

check_manifest() {
    local reader=$1 theory=$2 flags=$3 manifest tag source_field staged_field source staged
    shift 3
    manifest=$("$reader" "$t/corpus/$theory" "$flags")
    while IFS=$'\t' read -r tag source_field staged_field; do
        case "$tag" in S|O) ;; *) continue ;; esac
        manifest_decode_into "$source_field" source
        manifest_decode_into "$staged_field" staged
        test "$source" = "$t/corpus/$staged"
        printf '%s %s\n' "$tag" "$staged"
    done <<< "$manifest" > "$t/actual"
    diff -u <(printf '%s\n' "$@" | sort) <(sort "$t/actual")
}
# Check the parser's own dependencies, then the manifest consumed by the gates.
for reader in parser_input_manifest input_manifest; do
    check_manifest "$reader" t.spthy '' 'S t.spthy' 'S live.spthy' 'S acc-item.spthy' \
        'O rank' 'O acc-rank'
    check_manifest "$reader" diff.spthy --diff 'S diff.spthy' 'S diff-item.spthy' 'O diff-rank'
done
if input_manifest "$t/corpus/t.spthy" '-D=ACTIVE' 2>"$t/error"; then
    echo 'expected input_manifest to reject active-missing.spthy, but it succeeded' >&2
    exit 1
fi
grep -F 'active-missing.spthy' "$t/error"
'''
        )

    def test_deep_includes_are_fully_keyed_and_staged(self):
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "root.spthy").write_text(
                'theory T begin\n#include "i1.spthy"\nend\n'
            )
            for i in range(1, 11):
                next_include = f'#include "i{i + 1}.spthy"\n' if i < 10 else ""
                (root / f"i{i}.spthy").write_text(next_include)
            run_shell(
                r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
HS_FP_SALT=fingerprint
EXEC_FP_SALT=execution
manifest=$(input_manifest "$t/root.spthy")
test "$(_include_shas_from_manifest "$manifest" | wc -l)" -eq 10
k1=$(ckey root.spthy "$t/root.spthy")
printf '%s\n' '/* changed */' > "$t/i10.spthy"
k2=$(ckey root.spthy "$t/root.spthy")
test "$k1" != "$k2"
mkdir "$t/staged"
web_stage_inputs "$t/root.spthy" "$t/staged"
test -f "$t/staged/i10.spthy"
''',
                temp_dir=td,
            )

    def test_nonweb_cache_keys_include_oracle_scripts(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/proof_diff_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
mkdir -p "$t/corpus"
printf '%s\n' 'theory T begin' 'heuristic: o' 'end' > "$t/corpus/t.spthy"
printf '%s\n' '#!/bin/sh' 'echo first' > "$t/corpus/t.oracle"
chmod +x "$t/corpus/t.oracle"
HS_FP_SALT=fingerprint
EXEC_FP_SALT=execution

k1=$(ckey t.spthy "$t/corpus/t.spthy")
p1=$(proof_cache_key "$t/corpus/t.spthy" lemma)
printf '%s\n' '#!/bin/sh' 'echo second' > "$t/corpus/t.oracle"
k2=$(ckey t.spthy "$t/corpus/t.spthy")
p2=$(proof_cache_key "$t/corpus/t.spthy" lemma)
test "$k1" != "$k2"
test "$p1" != "$p2"

printf '%s\n' 'theory Q begin' 'heuristic: o "rank.sh"' 'end' > "$t/corpus/q.spthy"
printf '%s\n' '#!/bin/sh' 'echo first' > "$t/corpus/rank.sh"
q1=$(ckey q.spthy "$t/corpus/q.spthy")
printf '%s\n' '#!/bin/sh' 'echo second' > "$t/corpus/rank.sh"
q2=$(ckey q.spthy "$t/corpus/q.spthy")
test "$q1" != "$q2"

# Haskell's takeBaseName preserves a lone leading-dot component, so the
# default oracle for `.spthy` is `.spthy.oracle`, not `.oracle`.
printf '%s\n' 'theory Hidden begin' 'heuristic: o' 'end' > "$t/corpus/.spthy"
printf '%s\n' '#!/bin/sh' 'echo first' > "$t/corpus/.spthy.oracle"
h1=$(ckey .spthy "$t/corpus/.spthy")
printf '%s\n' '#!/bin/sh' 'echo second' > "$t/corpus/.spthy.oracle"
h2=$(ckey .spthy "$t/corpus/.spthy")
test "$h1" != "$h2"

printf '%s\n' '#!/bin/sh' 'echo first' > "$t/custom-ranker"
c1=$(proof_cache_key "$t/corpus/q.spthy" lemma "--heuristic=o --oraclename=$t/custom-ranker")
printf '%s\n' '#!/bin/sh' 'echo second' > "$t/custom-ranker"
c2=$(proof_cache_key "$t/corpus/q.spthy" lemma "--heuristic=o --oraclename=$t/custom-ranker")
test "$c1" != "$c2"

# CLI heuristics without --oraclename still resolve beside the theory and
# therefore need the same staged spelling when the web gate moves the input.
mkdir "$t/staged"
web_stage_inputs "$t/corpus/t.spthy" "$t/staged" '--heuristic=o'
test -f "$t/staged/t.oracle"
'''
        )

    def test_included_oracles_are_keyed_and_staged_with_their_modes(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/proof_diff_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
mkdir -p "$t/corpus/sub" "$t/staged"
printf '%s\n' 'theory T begin' '#include "sub/inc.spthy"' 'end' > "$t/corpus/t.spthy"
printf '%s\n' 'heuristic: o' 'lemma x [heuristic=o "rank"]: "T"' > "$t/corpus/sub/inc.spthy"
printf '%s\n' '#!/bin/sh' 'echo default-one' > "$t/corpus/sub/inc.oracle"
printf '%s\n' '#!/bin/sh' 'echo quoted-one' > "$t/corpus/sub/rank"
chmod +x "$t/corpus/sub/inc.oracle" "$t/corpus/sub/rank"
HS_FP_SALT=fingerprint
EXEC_FP_SALT=execution

c1=$(ckey t.spthy "$t/corpus/t.spthy")
p1=$(proof_cache_key "$t/corpus/t.spthy" x)
w1=$(web_cache_key t.spthy "$t/corpus/t.spthy")
printf '%s\n' '#!/bin/sh' 'echo default-two' > "$t/corpus/sub/inc.oracle"
c2=$(ckey t.spthy "$t/corpus/t.spthy")
p2=$(proof_cache_key "$t/corpus/t.spthy" x)
w2=$(web_cache_key t.spthy "$t/corpus/t.spthy")
test "$c1" != "$c2" && test "$p1" != "$p2" && test "$w1" != "$w2"

web_stage_inputs "$t/corpus/t.spthy" "$t/staged"
test -f "$t/staged/sub/inc.spthy"
test -f "$t/staged/sub/inc.oracle"
test -f "$t/staged/sub/rank"
test ! -e "$t/staged/sub/oracle"
test "$(stat -c %a "$t/staged/sub/rank")" = \
     "$(stat -c %a "$t/corpus/sub/rank")"

printf '%s\n' '#!/bin/sh' 'echo linked' > "$t/target-oracle"
chmod 755 "$t/target-oracle"
rm -f "$t/corpus/sub/rank"
ln -s "$t/target-oracle" "$t/corpus/sub/rank"
m1=$(web_cache_key t.spthy "$t/corpus/t.spthy")
# Group and other bits follow the checkout's umask, not the input.
chmod 775 "$t/target-oracle"
test "$m1" = "$(web_cache_key t.spthy "$t/corpus/t.spthy")"
chmod 644 "$t/target-oracle"
m2=$(web_cache_key t.spthy "$t/corpus/t.spthy")
test "$m1" != "$m2"
chmod 664 "$t/target-oracle"
test "$m2" = "$(web_cache_key t.spthy "$t/corpus/t.spthy")"
'''
        )

    def test_staging_preserves_trailing_newlines_in_paths(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
name=$'t.spthy\n'
dir=$'sub\n'
mkdir -p "$t/corpus/$dir" "$t/staged"
printf '%s\n' 'theory Wrong begin end' > "$t/corpus/t.spthy"
printf 'theory Right begin\n#include "%s/inc.spthy"\nend\n' "$dir" > "$t/corpus/$name"
printf '%s\n' 'rule R: [] --> []' > "$t/corpus/$dir/inc.spthy"
web_stage_inputs "$t/corpus/$name" "$t/staged"
cmp "$t/corpus/$name" "$t/staged/$name"
cmp "$t/corpus/$dir/inc.spthy" "$t/staged/$dir/inc.spthy"
test ! -e "$t/staged/t.spthy"
first=$(input_content_key "$t/corpus/$name")
printf '%s\n' 'theory Changed begin end' > "$t/corpus/t.spthy"
test "$first" = "$(input_content_key "$t/corpus/$name")"
printf '\nrule S: [] --> []\n' >> "$t/corpus/$dir/inc.spthy"
test "$first" != "$(input_content_key "$t/corpus/$name")"
'''
        )

    def test_staging_preserves_each_lexical_include_alias(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
mkdir -p "$t/corpus/a" "$t/corpus/b" "$t/staged"
printf '%s\n' 'theory T begin' '#include "a/inc.spthy"' \
    '#include "b/../a/inc.spthy"' 'end' > "$t/corpus/t.spthy"
: > "$t/corpus/a/inc.spthy"
web_stage_inputs "$t/corpus/t.spthy" "$t/staged"
test -d "$t/staged/b"
test -f "$t/staged/a/inc.spthy"
test -f "$t/staged/b/../a/inc.spthy"
'''
        )

    def test_staging_preserves_symlink_include_resolution(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
mkdir -p "$t/corpus" "$t/real" "$t/staged"
printf '%s\n' 'theory T begin' '#include "alias.inc"' 'end' > "$t/corpus/t.spthy"
printf '%s\n' '#include "nested.inc"' > "$t/real/fragment.inc"
ln -s ../real/fragment.inc "$t/corpus/alias.inc"
printf '%s\n' 'lemma correct: "T" by sorry' > "$t/corpus/nested.inc"
printf '%s\n' 'lemma wrong: "T" by sorry' > "$t/real/nested.inc"
web_stage_inputs "$t/corpus/t.spthy" "$t/staged"
cmp "$t/corpus/nested.inc" "$t/staged/nested.inc"

# The independent scanner must also follow the lexical include directory.
# Simulate the parser omitting that dependency and verify invalidation.
parser_input_manifest() { printf 'S\t%s\tt.spthy\n' "$1"; }
k1=$(input_content_key "$t/corpus/t.spthy")
printf '%s\n' 'lemma changed: "T" by sorry' > "$t/corpus/nested.inc"
k2=$(input_content_key "$t/corpus/t.spthy")
test "$k1" != "$k2"
'''
        )

    def test_staging_excludes_conservative_only_dependencies(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
mkdir -p "$t/corpus" "$t/staged"
printf '%s\n' 'theory T begin' '/* #include "unrelated.spthy" */' \
    '#ifdef UNUSED' '#include "inactive.spthy"' '#endif' 'end' > "$t/corpus/t.spthy"
printf '%s\n' 'theory Unrelated begin end' > "$t/corpus/unrelated.spthy"
printf '%s\n' 'theory Inactive begin end' > "$t/corpus/inactive.spthy"
web_stage_inputs "$t/corpus/t.spthy" "$t/staged"
test -f "$t/staged/t.spthy"
test ! -e "$t/staged/unrelated.spthy"
test ! -e "$t/staged/inactive.spthy"
k1=$(input_content_key "$t/corpus/t.spthy")
printf '%s\n' 'theory Changed begin end' > "$t/corpus/inactive.spthy"
k2=$(input_content_key "$t/corpus/t.spthy")
test "$k1" != "$k2"
'''
        )

    def test_staging_rejects_conflicting_destinations_before_copying(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
mkdir -p "$t/staged"
printf original > "$t/staged/shared.inc"
printf first > "$t/first.inc"
printf second > "$t/second.inc"
parser_input_manifest() {
    printf 'S\t%s\tshared.inc\nS\t%s\tsub/../shared.inc\n' "$t/first.inc" "$t/second.inc"
}
if web_stage_inputs "$t/first.inc" "$t/staged" 2>"$t/error"; then exit 1; fi
grep -F 'conflicting inputs for staged path' "$t/error"
test "$(cat "$t/staged/shared.inc")" = original
test ! -e "$t/staged/sub"
'''
        )

    def test_staging_rejects_relative_inputs_outside_destination(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
mkdir -p "$t/corpus/nested/a" "$t/staged/s1/s2"
printf '%s\n' 'theory T begin' '#include "../../../outside.spthy"' 'end' \
    > "$t/corpus/nested/a/t.spthy"
: > "$t/outside.spthy"
if web_stage_inputs "$t/corpus/nested/a/t.spthy" "$t/staged/s1/s2" 2>"$t/error"; then
    exit 1
fi
grep -F 'staged path escapes destination: ../../../outside.spthy' "$t/error"
'''
        )

    def test_staging_allows_dependencies_within_explicit_root(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
mkdir -p "$t/corpus/macros" "$t/corpus/heuristic" "$t/staged/thy"
printf '%s\n' 'theory T begin' 'heuristic: o "../heuristic/rank"' 'end' \
    > "$t/corpus/macros/t.spthy"
printf '#!/bin/sh\n' > "$t/corpus/heuristic/rank"
chmod 755 "$t/corpus/heuristic/rank"
web_stage_inputs "$t/corpus/macros/t.spthy" "$t/staged/thy" '' "$t/staged"
test -x "$t/staged/heuristic/rank"
'''
        )

    def test_missing_include_fails_manifest_keys_and_staging(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/proof_diff_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
mkdir -p "$t/corpus" "$t/staged"
printf '%s\n' 'theory T begin' '#include "missing.spthy"' 'end' > "$t/corpus/t.spthy"
HS_FP_SALT=fingerprint
EXEC_FP_SALT=execution
CACHE_VERSION=test

expect_failure() {
    if "$@" 2>"$t/error"; then
        echo "expected $* to reject missing.spthy, but it succeeded" >&2
        exit 1
    fi
    grep -Fq "$t/corpus/missing.spthy" "$t/error"
}
expect_failure ckey t.spthy "$t/corpus/t.spthy"
expect_failure proof_cache_key "$t/corpus/t.spthy" x
expect_failure web_cache_key t.spthy "$t/corpus/t.spthy"
expect_failure web_stage_inputs "$t/corpus/t.spthy" "$t/staged"
if file_sha256 "$t/corpus/absent.spthy" 2>"$t/error"; then
    exit 1
fi
grep -F "$t/corpus/absent.spthy" "$t/error"
if _include_shas_from_manifest \
        "$(printf 'S\t%s\tt.spthy\nS\t%s\tmissing.spthy\n' \
            "$t/corpus/t.spthy" "$t/corpus/absent.spthy")" 2>"$t/error"; then
    exit 1
fi
grep -F "$t/corpus/absent.spthy" "$t/error"
if input_manifest "$t/corpus/absent.spthy" 2>"$t/error"; then
    exit 1
fi
grep -F "$t/corpus/absent.spthy" "$t/error"
'''
        )

    def test_profiles_cover_execution_and_do_not_adopt_unproven_legacy(self):
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "hs").write_text("#!/bin/sh\necho oracle-one\n")
            (root / "plain.spthy").write_text("theory Plain begin\nend\n")
            (root / "inc.spthy").write_text("/* one */\n")
            (root / "with-inc.spthy").write_text(
                'theory Included begin\n#include "inc.spthy"\nend\n'
            )
            (root / "dot").write_text("#!/bin/sh\necho dot-one\n")
            scripts = root / "scripts"
            scripts.mkdir()
            for name in (
                "web_crawl.py",
                "web_url_key.py",
                "web_diff.py",
                "web_normalize.py",
            ):
                (scripts / name).write_bytes((HERE / name).read_bytes())
            (root / "hs").chmod(0o755)
            (root / "dot").chmod(0o755)
            run_shell(
                r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
t=$HARNESS_TMP
hs_fingerprint "$t/hs"
MAUDE_PATH="$t/hs"
PATH="$t:$PATH"
old=$(sha256sum "$t/plain.spthy" | cut -d' ' -f1)
mkdir -p "$t/pool"
printf '%s\n' '{"__plan_version__":2,"manifest":{}}' > "$t/pool/$old.hs.json"
printf '%s\n' "$HS_FP" > "$t/pool/$old.hs.fp"
WEB_CACHE_ROOT="$t/pool"; unset CACHE
DERIVCHECK_TIMEOUT=30 MAX_NODES=400 web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
web_comparator_init "$t/scripts"
first_cache=$CACHE
# Rebuilding either executable without a version change keeps the profile.
printf '\n# another build\n' >> "$t/hs"
printf '\n# another build\n' >> "$t/dot"
hs_fingerprint "$t/hs"
unset CACHE
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
test "$first_cache" = "$CACHE"
test "$(web_crawl_constant "$t/scripts/web_crawl.py" PLAN_VERSION)" = 2
test "$(web_crawl_constant "$t/scripts/web_crawl.py" PLAN_VERSION_KEY)" = __plan_version__
key=$(web_cache_key plain.spthy "$t/plain.spthy")
test ! -e "$CACHE/$key.hs.json"

mkdir -p "$t/legacy"
printf '%s\n' '{"manifest":{}}' > "$t/legacy/old.hs.json"
CACHE="$t/legacy"
if web_cache_init "$PWD" "$t/scripts" "$t/hs" 2 2>"$t/legacy-error"; then
    exit 1
fi
grep -F 'has no complete producer profile' "$t/legacy-error"
test ! -e "$CACHE/PROFILE"
test "$(cat "$CACHE/old.hs.json")" = '{"manifest":{}}'

CACHE="$first_cache"
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
test "$CACHE" = "$first_cache"

# Request deadlines do not affect a successful manifest and therefore do not
# fork the cache. Graphviz versions and derivation limits do.
unset CACHE; WEB_CRAWL_TIMEOUT=1
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
test "$first_cache" = "$CACHE"
unset CACHE; DERIVCHECK_TIMEOUT=31
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
test "$first_cache" != "$CACHE"
DERIVCHECK_TIMEOUT=30
printf '%s\n' '#!/bin/sh' 'echo dot-two' > "$t/dot"; chmod +x "$t/dot"
unset CACHE
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
test "$first_cache" != "$CACHE"

k1=$(web_cache_key with-inc.spthy "$t/with-inc.spthy")
printf '/* two */\n' > "$t/inc.spthy"
k2=$(web_cache_key with-inc.spthy "$t/with-inc.spthy")
test "$k1" != "$k2"

printf '%s\n' '#!/bin/sh' 'echo oracle-two' > "$t/hs"; chmod +x "$t/hs"
hs_fingerprint "$t/hs"
unset CACHE
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
test "$first_cache" != "$CACHE"

# Crawler edits invalidate an active run, but harmless edits between runs
# preserve captures. Semantic capture changes require a plan-version bump.
crawler_cache=$CACHE
printf '\n# changed crawler\n' >> "$t/scripts/web_crawl.py"
if web_harness_identity_unchanged; then exit 1; fi
unset CACHE
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
test "$crawler_cache" = "$CACHE"
unset CACHE
WEB_FETCH_JOBS=1 web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
test "$crawler_cache" = "$CACHE"
unset CACHE
web_cache_init "$PWD" "$t/scripts" "$t/hs" 3
test "$crawler_cache" != "$CACHE"
unset CACHE
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2

url_key_cache=$CACHE
printf '\n# changed URL key\n' >> "$t/scripts/web_url_key.py"
if web_harness_identity_unchanged; then exit 1; fi
unset CACHE
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
test "$url_key_cache" != "$CACHE"

# Shell staging and invocation behavior is producer identity too. Hashing the
# loaded protocol avoids coupling the profile to comparator/cache-only edits.
protocol_cache=$CACHE
web_crawl_args_for_theory() { printf '%s\n' --changed-producer-protocol; }
if web_harness_identity_unchanged; then exit 1; fi
unset CACHE
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
test "$protocol_cache" != "$CACHE"

# Lifecycle-only changes do not alter completed manifests and therefore keep
# the expensive producer profile reusable.
workdir_cache=$CACHE
web_make_workdir() { return 1; }
web_stop_group() { return 1; }
web_harness_identity_unchanged
unset CACHE
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
test "$workdir_cache" = "$CACHE"

# Comparison-only changes invalidate the in-flight verdict identity, but do not
# strand reusable Haskell manifests in another producer profile.
comparator_cache=$CACHE
printf '\n# changed normalizer\n' >> "$t/scripts/web_normalize.py"
web_harness_identity_unchanged
if web_comparator_identity_unchanged; then exit 1; fi
unset CACHE
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
web_comparator_init "$t/scripts"
test "$comparator_cache" = "$CACHE"
printf '\n# changed differ\n' >> "$t/scripts/web_diff.py"
web_harness_identity_unchanged
if web_comparator_identity_unchanged; then exit 1; fi
unset CACHE
web_cache_init "$PWD" "$t/scripts" "$t/hs" 2
web_comparator_init "$t/scripts"
test "$comparator_cache" = "$CACHE"
''',
                temp_dir=td,
            )

    def test_blank_haskell_load_is_not_cached(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
HS_CACHE=$HARNESS_TMP/cache
HS_PATH=$HARNESS_TMP/hs
MAUDE=maude
DERIVCHECK_TIMEOUT=5
mkdir -p "$HS_CACHE"
printf '#!/usr/bin/env bash\nprintf "\\n"\n' > "$HS_PATH"
chmod +x "$HS_PATH"
: > "$HARNESS_TMP/input.spthy"
ckey() { printf '%s\n' key; }
producer_identity_unchanged() { return 0; }
hs_load_cache_fill input "$HARNESS_TMP/input.spthy" key '' 5
test ! -e "$HS_CACHE/key.load.gz"

# Complete-looking output from a failed oracle process is not a reference.
printf '#!/usr/bin/env bash\nprintf "payload\\n"\nexit 1\n' > "$HS_PATH"
hs_load_cache_fill input "$HARNESS_TMP/input.spthy" key '' 5
test ! -e "$HS_CACHE/key.load.gz"
'''
        )

    def test_manifest_plan_probe_reads_only_declared_prefix(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
printf '%s\n' '{"base":"x","__plan_version__":2,"manifest":{"body":"__plan_version__: 9"}}' > "$HARNESS_TMP/manifest.json"
test "$(web_manifest_plan_version "$HARNESS_TMP/manifest.json" __plan_version__)" = 2
printf '%s\n' '{"base":"x","manifest":{},"__plan_version__":2}' > "$HARNESS_TMP/late.json"
if web_manifest_plan_version "$HARNESS_TMP/late.json" __plan_version__; then exit 1; fi
'''
        )

    def test_cache_publication_is_atomic_and_locked(self):
        run_shell(
            r'''
set -e
. scripts/gate_common.sh
. scripts/web_cache.sh
CACHE=$HARNESS_TMP/cache
WEB_CACHE_ORACLE_STAMP=oracle
mkdir -p "$CACHE"
printf '%s\n' '{"generation":0}' > "$HARNESS_TMP/a.json"
printf '%s\n' '{"generation":1}' > "$HARNESS_TMP/b.json"

# A second process cannot enter the same key while its lock is held.
web_cache_lock key
(
    # Do not retain the parent's lock descriptor in the contender.
    exec {WEB_CACHE_LOCK_FD}>&-
    : > "$HARNESS_TMP/attempted"
    web_cache_lock key
    : > "$HARNESS_TMP/acquired"
    web_cache_unlock
) & blocked_pid=$!
for _ in {1..100}; do
    [ ! -e "$HARNESS_TMP/attempted" ] || break
    sleep 0.01
done
test -e "$HARNESS_TMP/attempted"
test ! -e "$HARNESS_TMP/acquired"
web_cache_unlock
wait "$blocked_pid"
test -e "$HARNESS_TMP/acquired"

# A new writer prunes only a prior stage with the exact key-derived prefix and
# six-character mktemp suffix.
stage_id=$(printf '%s' key | sha256sum | cut -d' ' -f1)
mkdir "$CACHE/.${stage_id}.publish.A1b2C3"
mkdir "$CACHE/.${stage_id}.publish.D4e5F6"
mkdir "$CACHE/.${stage_id}.publish.A1b2C"
mkdir "$CACHE/.${stage_id}.publish.A1b2-3"
: > "$CACHE/.${stage_id}.publish.A1b2C3/.web-cache-stage"
web_cache_lock key
web_cache_publish key "$HARNESS_TMP/b.json"
web_cache_unlock
test ! -e "$CACHE/.${stage_id}.publish.A1b2C3"
test -d "$CACHE/.${stage_id}.publish.D4e5F6"
test -d "$CACHE/.${stage_id}.publish.A1b2C"
test -d "$CACHE/.${stage_id}.publish.A1b2-3"

writer() {
    local i source
    for ((i=0; i<100; i++)); do
        source=$HARNESS_TMP/a.json
        ((i % 2)) && source=$HARNESS_TMP/b.json
        web_cache_lock key
        web_cache_publish key "$source"
        web_cache_unlock
    done
}

reader() {
    local i snapshot
    for ((i=0; i<100; i++)); do
        snapshot=$(mktemp "$HARNESS_TMP/read.XXXXXX")
        web_cache_lock key
        if [ -f "$CACHE/key.hs.fp" ]; then
            test "$(cat "$CACHE/key.hs.fp")" = "$WEB_CACHE_ORACLE_STAMP"
            cp "$CACHE/key.hs.json" "$snapshot"
        fi
        web_cache_unlock
        [ ! -s "$snapshot" ] || python3 -c 'import json,sys; json.load(open(sys.argv[1]))' "$snapshot"
        rm -f "$snapshot"
    done
}

writer & writer_pid=$!
reader & reader_pid=$!
wait "$writer_pid"
wait "$reader_pid"
'''
        )


if __name__ == "__main__":
    unittest.main()
