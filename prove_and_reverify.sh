#!/usr/bin/env bash
# Prove with the Rust port, re-verify with the reference Haskell prover.
#
#   ./prove_and_reverify.sh <theory.spthy> [extra prover flags…] > analyzed.spthy
#
# stdout receives the analyzed theory (the proof file) — but only once the
# Haskell re-check has agreed on every verdict — so redirecting stdout is a
# drop-in replacement for `tamarin-rs --prove --output=…`, with the
# re-verification as the added guarantee.  All progress/summary chatter goes
# to stderr.
#
# Exit status:
#   0  both provers agree; the proof file is on stdout
#   1  the Rust side failed (prover exit, or no lemma summaries to compare)
#   2  usage / environment error (bad arguments, missing binary)
#   3  the HS RE-CHECK rejected the proof: tamarin-prover exited nonzero on the
#      emitted theory, or its per-lemma verdicts differ from the Rust ones.
#      Nothing is written to stdout.
#
# tamarin-rs proves the theory and writes the analyzed output (the theory
# with embedded proof scripts) to a temp file; the Haskell tamarin-prover
# then loads that file WITHOUT --prove, which re-checks the embedded proof
# scripts step by step instead of searching from scratch.  Acceptance: the
# per-lemma verdicts (verified/falsified, per quantifier) of the Rust prove
# and the Haskell re-check agree for every lemma.  Step counts are NOT
# compared: re-checking a stored proof legitimately counts differently than
# the original search (upstream does the same on its own emit→recheck
# round-trip, e.g. Tutorial's exists-trace lemma: 5 steps → 7 steps).
#
# tamarin-rs runs on the algebra backend RS_ALGEBRA_BACKEND names (native
# unless set; maude for a binary built with --no-default-features); the
# Haskell re-check runs on Maude either way.  The extra flags go to both
# provers, so --algebra-backend, which Haskell does not know, cannot be one of
# them.
#
# Env: RS_PATH (default target/release/tamarin-rs), RS_ALGEBRA_BACKEND
#      (default native), HS_PATH (default: the
#      ./setup.sh testing oracle build), MAUDE_PATH, THREADS (worker count —
#      the engines take different flags, so the one knob maps to both:
#      RS `--processors=k`, HS `+RTS -Nk -RTS`; unset = each engine's
#      default, like a plain invocation).
set -u

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

[ $# -ge 1 ] || { echo "usage: $0 <theory.spthy> [extra prover flags…]" >&2; exit 2; }
thy="$1"; shift
[ -f "$thy" ] || { echo "no such theory file: $thy" >&2; exit 2; }

RS_PATH="${RS_PATH:-$repo_root/target/release/tamarin-rs}"
[ -x "$RS_PATH" ] || { echo "no Rust binary at $RS_PATH (cargo build --release)" >&2; exit 2; }
. "$repo_root/scripts/gate_common.sh" || exit 2
HS_PATH="$(resolve_hs_oracle "$repo_root")" || exit 2
echo "re-verifying with: $HS_PATH" >&2

# An explicit prover flag takes precedence over the environment on both runs.
explicit_maude=false
for arg in "$@"; do
    case "$arg" in --with-maude|--with-maude=*) explicit_maude=true; break ;; esac
done
if [ "$explicit_maude" = false ]; then
    maude="$(resolve_maude)" || exit 2
    set -- "$@" "--with-maude=$maude"
fi

rs_threads=(); hs_threads=()
if [ -n "${THREADS:-}" ]; then
    rs_threads=(--processors="$THREADS")
    hs_threads=(+RTS -N"$THREADS" -RTS)
fi

tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT

# Lemma verdict lines of the "summary of summaries" block, e.g.
#   secrecy (all-traces): verified (12 steps)
# with the step count elided.
summary_lines() {
    awk '/^summary of summaries:/ {f=1; next} f' "$1" \
        | grep -E '\((all-traces|exists-trace)\): ' \
        | sed -E 's/\([0-9]+ steps\)/(steps elided)/'
}

echo "=== prove (tamarin-rs) ===" >&2
t0=$SECONDS
"$RS_PATH" "$thy" --algebra-backend="$RS_ALGEBRA_BACKEND" --prove "${rs_threads[@]}" "$@" \
    --output="$tmp/analyzed.spthy" > "$tmp/rs.out" 2> "$tmp/rs.err"
rc=$?
[ $rc = 0 ] || { echo "tamarin-rs failed (exit $rc):" >&2; tail -5 "$tmp/rs.err" >&2; exit 1; }
echo "  proved in $((SECONDS - t0))s" >&2

echo "=== re-verify (tamarin-prover, re-checking the emitted proofs) ===" >&2
t0=$SECONDS
"$HS_PATH" "$tmp/analyzed.spthy" "${hs_threads[@]}" "$@" \
    > "$tmp/hs.out" 2> "$tmp/hs.err"
rc=$?
[ $rc = 0 ] || { echo "tamarin-prover failed (exit $rc):" >&2; tail -5 "$tmp/hs.err" >&2; exit 3; }
echo "  re-verified in $((SECONDS - t0))s" >&2

summary_lines "$tmp/rs.out" > "$tmp/rs.sum"
summary_lines "$tmp/hs.out" > "$tmp/hs.sum"
n=$(grep -c . "$tmp/rs.sum" || true)
[ "$n" -gt 0 ] || { echo "no lemma summaries found in the Rust output" >&2; exit 1; }

if diff "$tmp/rs.sum" "$tmp/hs.sum" > "$tmp/sum.diff"; then
    # The RS stdout summary block, minus its `output:` line (stdout IS the
    # output here), plus the Haskell re-check time as `reverify time:`.
    hs_time=$(grep -m1 '^  processing time:' "$tmp/hs.out" | sed 's/^ *processing time: *//')
    awk '/^=+$/{n++; print; if (n==2) exit; next} n==1' "$tmp/rs.out" \
        | grep -v '^  output:' \
        | sed "s|^  processing time: .*|&\n  reverify time: ${hs_time}|" > "$tmp/summary.block"
    { echo
      echo "AGREE: both provers report identical verdicts for all $n lemma(s):"
      echo
      sed 's/^/  /' "$tmp/summary.block"
    } >&2
    # The re-verified proof file is the payload: stdout only.  Mirror the
    # plain `--prove` stdout shape: the analyzed theory, a blank line, then
    # the bare summary block — both provers stop parsing at `end`, so the
    # result stays a loadable theory file.
    cat "$tmp/analyzed.spthy"
    printf '\n'
    cat "$tmp/summary.block"
else
    { echo
      echo "MISMATCH between the Rust prover and the Haskell re-verification"
      echo "(step counts are elided before comparison; nothing was written to stdout):"
      diff -u --label "rust prove" --label "haskell reverify" \
          "$tmp/rs.sum" "$tmp/hs.sum" | sed 's/^/  /'
    } >&2
    exit 3
fi
