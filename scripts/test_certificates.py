"""Check the Rust prover's verdicts against the published Lean checker."""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

FIXTURES = Path(__file__).resolve().parents[1] / "crates/tamarin-prover/tests/fixtures/certify"
SUMMARY = re.compile(r"^  (\w+) \((all-traces|exists-trace)\): (.+) \((\d+) steps\)$", re.M)
REPORT = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]+)\]", re.M)
CORE = {"propext", "Classical.choice", "Quot.sound"}
# The declarations these inputs must produce, independently of the export.
CLAIMS = {
    "Never": ("unique.certified", "never_start.attack", "some_go.certified", "twice.noTrace"),
    "DHExp": ("exponent_secret.certified", "gen_unique.certified"),
    "TamarinReplay": ("some.certified", "none.certified"),
    "CounterGrowth": ("distinct.certified",),
    "Annotated": ("Certified.prior_knowledge.annotated", "prior_input.certified"),
}
VERDICT = {
    "certified": "verified",
    "annotated": "verified",
    "attack": "falsified - found trace",
    "noTrace": "falsified - no trace found",
}


def check_reports(log, expected):
    reports = REPORT.findall(log)
    names = [name for name, _ in reports]
    if sorted(names) != sorted(expected):
        sys.exit(f"Expected axiom reports for {expected}, got {names}\n{log}")
    for name, axioms in reports:
        theory = name.split(".")[0]
        for axiom in axioms.split(","):
            axiom = axiom.strip()
            if axiom not in CORE and not re.fullmatch(
                rf"(?:TamarinReplay_?\.)?{theory}\.[\w.]+\._native\.native_decide\.ax_[0-9_]+", axiom
            ):
                sys.exit(f"{name} depends on unexpected axiom {axiom}")


def check_fixture(prover, support, work, theory):
    source = FIXTURES / f"{theory}.spthy"
    cert = work / f"{theory}.lean"
    proof = subprocess.check_output([prover, "--prove", source], text=True)
    export = subprocess.run([prover, "--cert", cert, source], text=True, capture_output=True)
    results = SUMMARY.findall(proof)
    if not results or results != SUMMARY.findall(export.stdout):
        sys.exit(f"{theory}: --prove and --cert must report identical results and step counts")

    if theory == "Unfinishable":
        if export.returncode == 0 or cert.exists() or any(
            status != "analysis cannot be finished" for _, _, status, _ in results
        ):
            sys.exit(f"Expected an unfinished search to fail export\n{export.stderr}")
        print(f"{theory}: refused to certify unfinished searches")
        return

    if export.returncode:
        sys.exit(export.stderr)
    expected = [f"{theory}.{claim}" for claim in CLAIMS[theory]]
    verdicts = sorted((lemma, status) for lemma, _, status, _ in results)
    if verdicts != sorted((n.split(".")[-2], VERDICT[n.split(".")[-1]]) for n in expected):
        sys.exit(f"Unexpected verdicts for {theory}: {verdicts}")

    lean = ["lake", "env", "lean", cert]
    result = subprocess.run(lean, cwd=support, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        sys.exit(result.stdout)
    check_reports(result.stdout, expected)
    print(f"{theory}: checked {', '.join(expected)}")

    if theory == "Never":
        # A syntactically valid change to the uniqueness claim invalidates the proof log.
        original = cert.read_text()
        altered = original.replace("==> #i = #j", "==> #i < #j", 1)
        if altered == original:
            sys.exit("Could not locate Never.unique for the negative check")
        cert.write_text(altered)
        bad = subprocess.run(lean, cwd=support, stdout=subprocess.PIPE, text=True)
        if not bad.returncode or "certificate for unique" not in bad.stdout:
            sys.exit(f"Expected Lean to reject the changed claim\n{bad.stdout}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("Usage: python3 scripts/test_certificates.py TAMARIN_RS LEAN_SUPPORT")
    with tempfile.TemporaryDirectory() as temp:
        for fixture in (*CLAIMS, "Unfinishable"):
            check_fixture(sys.argv[1], sys.argv[2], Path(temp), fixture)
