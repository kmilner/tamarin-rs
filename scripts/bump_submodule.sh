#!/usr/bin/env bash
# Bump the tamarin-prover submodule while preserving both per-PR patch series:
# the oracle's (patches/series) and the embedded GUI's (patches/gui/series).
#
# Usage:
#   scripts/bump_submodule.sh [<ref>]           bump (default: origin/develop)
#   scripts/bump_submodule.sh --check [<ref>]   check only; change nothing
#
# Environment:
#   SKIP_BUILD=1   skip rebuilding the Haskell oracle, refreshing its server
#                  fixtures, and building the Rust release binary
#
# Each entry in patches/series is tried independently and in order. A patch
# whose reverse applies is reported as already upstream; remove that entry and
# file after confirming its PR landed. A conflicting patch is named precisely
# and must be refreshed from its PR before retrying the bump.
#
# The GUI series is checked against the new pin the way the GUI build applies
# it (scripts/gui_sources.sh), with the same two outcomes.
set -eu

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
sub="$root/tamarin-prover"
testdir="$root/tamarin-prover-testing"
rebasedir="$root/tamarin-prover-rebase"
series="$root/patches/series"
server_captures_rel="crates/tamarin-server/tests/fixtures/haskell-responses"
tmp="$(mktemp -d)"
owns_rebasedir=0

cleanup() {
    if [ "$owns_rebasedir" = 1 ] && [ -d "$rebasedir" ]; then
        git -C "$sub" worktree remove --force "$rebasedir" 2>/dev/null || true
    fi
    rm -rf "$tmp"
}
trap cleanup EXIT

die() { echo "ERROR: $*" >&2; exit 1; }

apply_series() {
    tree="$1"
    : > "$tmp/upstream"
    while IFS= read -r name || [ -n "$name" ]; do
        case "$name" in ''|'#'*) continue ;; esac
        patch="$root/patches/$name"
        [ -f "$patch" ] || die "patch listed in patches/series is missing: $name"
        if git -C "$tree" apply --reverse --check "$patch" 2>/dev/null; then
            echo "$name" >> "$tmp/upstream"
            echo "already upstream: $name"
        elif git -C "$tree" apply --check "$patch" 2>/dev/null; then
            git -C "$tree" apply "$patch"
            echo "applies cleanly:  $name"
        else
            die "$name no longer applies cleanly; refresh this patch from its upstream PR"
        fi
    done < "$series"
}

mode=bump
ref=origin/develop
case "${1:-}" in
    --check) mode=check; ref="${2:-origin/develop}" ;;
    -h|--help) sed -n '2,${/^#/!q;s/^# \{0,1\}//p;}' "$0"; exit 0 ;;
    --*) die "unknown option: $1" ;;
    ?*) ref="$1" ;;
esac

[ -f "$series" ] || die "missing patch series: $series"
[ -e "$sub/.git" ] || die "submodule not initialised — run ./setup.sh first"
[ ! -d "$rebasedir" ] || die "scratch worktree already exists: $rebasedir"

old="$(git -C "$root" rev-parse HEAD:tamarin-prover)"
if [ "$mode" = bump ]; then
    [ -z "$(git -C "$root" status --porcelain -- tamarin-prover patches "$server_captures_rel")" ] \
        || die "uncommitted submodule, patch, or Haskell server fixture changes — commit or reset first"
    [ "$(git -C "$sub" rev-parse HEAD)" = "$old" ] \
        || die "submodule checkout does not match the recorded pin — run ./setup.sh first"
fi

git -C "$sub" fetch origin
new="$(git -C "$sub" rev-parse --verify "$ref^{commit}")" \
    || die "cannot resolve '$ref' in the submodule"
oldshort="$(git -C "$sub" rev-parse --short "$old")"
newshort="$(git -C "$sub" rev-parse --short "$new")"
if [ "$mode" = bump ] && [ "$new" = "$old" ]; then
    echo "already at $ref ($newshort) — nothing to do"
    exit 0
fi

git -C "$sub" worktree add -q --detach "$rebasedir" "$new"
owns_rebasedir=1
echo "== checking patch series: $oldshort -> $newshort =="
apply_series "$rebasedir"

# The GUI build applies its series to the pristine pin, not to the oracle tree.
echo "== checking GUI patch series: $oldshort -> $newshort =="
git -C "$rebasedir" reset --hard -q
git -C "$rebasedir" clean -fdq
if ! bash "$root/scripts/gui_sources.sh" "$tmp/gui" "$rebasedir" > "$tmp/gui.log" 2>&1; then
    cat "$tmp/gui.log" >&2
    die "the GUI patch series no longer applies; refresh the named patch from its upstream change"
fi
cat "$tmp/gui.log"
sed -n 's|^already upstream: |gui/|p' "$tmp/gui.log" >> "$tmp/upstream"

if [ -s "$tmp/upstream" ]; then
    echo "NOTE: verify and remove these now-upstream patches:"
    sed 's/^/  /' "$tmp/upstream"
fi
if [ "$mode" = check ]; then
    echo "OK: both patch series apply to $newshort (nothing changed)"
    exit 0
fi

git -C "$sub" worktree remove --force "$rebasedir"
owns_rebasedir=0
git -C "$sub" checkout -q --detach "$new"
git -C "$root" add tamarin-prover

if [ -d "$testdir" ]; then
    git -C "$testdir" reset --hard -q "$new"
    git -C "$testdir" clean -fdq
fi

staged_outputs="tamarin-prover gitlink"
if [ "${SKIP_BUILD:-0}" != 1 ]; then
    "$root/setup.sh" testing
    "$root/crates/tamarin-server/tests/capture_haskell_fixtures.sh"
    git -C "$root" add "$server_captures_rel"
    staged_outputs="$staged_outputs and refreshed HTTP captures"
    (cd "$root" && cargo build --release)
else
    echo "WARNING: SKIP_BUILD=1 also skipped the Haskell server fixture capture" >&2
fi

cat <<EOF
== bumped tamarin-prover $oldshort -> $newshort ==
staged (not committed): $staged_outputs

The rebuilt oracle has a new fingerprint, so old cache entries stay isolated
for old checkouts while current gates refill their own generation. Re-certify:
  1. scripts/divergence_fixtures/capture.sh && git diff -- scripts/divergence_fixtures/expected
  2. scripts/capture_cli_refs.sh && cargo test -p tamarin-prover --test cli_refs
  3. ALLOWLIST=scripts/parity_corpus_fast.txt scripts/test.sh proof
     scripts/rs_ref_check.sh generate --certified-by <printed-output-directory>/run.log
  4. scripts/wf_gate.sh && scripts/pretty_gate.sh; run all three flag sweeps
  5. cargo test -p tamarin-server (HTTP captures refreshed automatically above;
     with SKIP_BUILD=1, build the oracle and run capture_haskell_fixtures.sh first)
  6. scripts/test.sh web
  7. scripts/capture_parse_refs.sh && cargo test -p tamarin-theory --test parse_table
  8. node --test scripts/test_cancel_ui.mjs && node scripts/test_gui.mjs
     (Cargo rebuilds the embedded GUI from the new pin and patches/gui/series)

These two corpus commands also fill/reuse their oracle caches. See scripts/README.md.
EOF
