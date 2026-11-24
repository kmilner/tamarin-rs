# Shared by capture.sh and check.sh — sourced, never executed.
#
# The output slices are the ones the corpus gates already compare, so a
# fixture verdict means the same thing a gate verdict does: strip_env, wf_block
# (wf_gate.sh) and theory_block (pretty_gate.sh) come from gate_common.sh, and
# summary_block below is the tail of stdout corpus_file_diff.sh compares in
# full.

# maude and dot live in linuxbrew here, and neither engine loads a theory
# without maude.
export PATH="/home/linuxbrew/.linuxbrew/bin:$PATH"
# Both engines are bounded: the OOM killer prefers this process tree, address
# space is capped, and every run is wrapped in `timeout`.
echo 1000 > /proc/self/oom_score_adj 2>/dev/null || true
ulimit -v 8388608 2>/dev/null || true

fixdir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../gate_common.sh
. "$fixdir/../gate_common.sh"
repo_root="$(dirname "$(dirname "$fixdir")")"
expected="$fixdir/expected"
manifest="$fixdir/fixtures.tsv"
RS_PATH="${RS_PATH:-$repo_root/target/release/tamarin-rs}"
FILE_TIMEOUT="${FILE_TIMEOUT:-300}"
# GHC RTS bounds for the oracle: one capability and a 2G heap cap, so a
# runaway load fails loudly instead of swapping the machine.
hs_rts=(+RTS -N1 -M2G -RTS)

die() { echo "ERROR: $*" >&2; exit 1; }

# The run summary: everything from `summary of summaries:` on, which carries
# the `WARNING: N wellformedness check failed!` count and the per-lemma
# verdicts.  `strip_env` has already dropped the `analyzed:` and
# `processing time:` lines.
summary_block() {
    awk -v slice=summary -f "$GATE_COMMON_DIR/load_output.awk"
}

# `slice <name> < raw-stdout` — cut one comparable block out of a theory load.
slice() {
    case "$1" in
        wf)      wf_block ;;
        theory)  theory_block ;;
        summary) summary_block ;;
        *)       die "unknown slice '$1' in $manifest" ;;
    esac
}

# The manifest's slice column is a comma-separated list, so one theory load can
# pin several blocks; `slices_of` expands it.
slices_of() { printf '%s\n' "$1" | tr ',' ' '; }

# `for_each_fixture <fn>` — call <fn> name slices mode flags for every row.
for_each_fixture() {
    local fn="$1" name sl mode flags
    while IFS=$'\t' read -r name sl mode flags; do
        case "$name" in ''|\#*) continue ;; esac
        [ -f "$fixdir/$name.spthy" ] || die "$manifest names $name but $name.spthy is missing"
        "$fn" "$name" "$sl" "$mode" "$flags"
    done < "$manifest"
}

# `census_fixture_dir` — cross-check the fixture directory against the manifest
# in both directions.  The scripts load, capture and compare only the files
# that the manifest names.  Without this census, a `.spthy` file that no row
# mentions would stay here undetected forever.  So would a capture that a
# retired row leaves behind.
census_fixture_dir() {
    local f
    declare -A claimed=([oracle_rev]=1)
    claim_one() {
        local name="$1" slices="$2" mode="$3" sl
        case "$mode" in
            match|diverge) ;;
            *) die "$manifest gives $name the unknown mode '$mode'" ;;
        esac
        claimed["$name.spthy"]=1
        for sl in $(slices_of "$slices"); do
            claimed["$name.$sl.hs.txt"]=1
            if [ "$mode" = diverge ]; then claimed["$name.$sl.rs.txt"]=1; fi
        done
    }
    for_each_fixture claim_one
    for f in "$fixdir"/*.spthy "$expected"/*; do
        # A first capture finds the expected/ directory empty.  The glob then
        # stays unexpanded.
        [ -e "$f" ] || continue
        [ -n "${claimed[$(basename "$f")]:-}" ] \
            || die "$(basename "$f") is claimed by no row of $manifest — add a row or delete the file"
    done
}

# `load <binary> <name> <flags> [rts…]` — load a fixture and print the stdout
# the slices are cut from.  Returns the engine's exit status.
load() {
    local bin="$1" name="$2" flags="$3"; shift 3
    local out rc; out="$(mktemp)"
    # shellcheck disable=SC2086
    ( cd "$fixdir" && timeout "$FILE_TIMEOUT" "$bin" $flags "$name.spthy" "$@" ) >"$out" 2>/dev/null
    rc=$?
    if [ "$rc" = 0 ]; then strip_env < "$out"; fi
    rm -f "$out"
    return "$rc"
}
