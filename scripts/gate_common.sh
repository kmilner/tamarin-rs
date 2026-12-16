# Shared gate plumbing. Source me:
#   [ -r "$(dirname "${BASH_SOURCE[0]}")/gate_common.sh" ] || exit 2
#   . "$(dirname "${BASH_SOURCE[0]}")/gate_common.sh"
# Owns the helpers the gate/sweep/triage scripts used to carry as private
# copies (which drifted): the OOM prologue, the three environment-line
# strip policies, the theory-load slices and the slice-gate row, flags_for,
# the Rust-binary build/locate step, the oracle fingerprint recipe, the `#include`
# digest + the gate cache key, the gate file list, the maude resolver, the
# Haskell-oracle and Maude resolvers, stale-RS-binary check and the
# oracle-rev-vs-pin preflight. Policy DIFFERENCES between the old copies
# are deliberate and stay separate named functions here (the three strip
# policies); only drifted duplicates were unified.
#
# This file defines functions, GATE_COMMON_DIR and RS_ALGEBRA_BACKEND only — it
# runs nothing and sources nothing, so sweep_common.sh can source it without
# cycles.

# Millisecond wall-clock timestamps for stage timings (GNU/uutils/BSD date).
gate_now_ms() {
    local ns
    ns=$(date +%s%N 2>/dev/null)
    case "$ns" in
        ''|*[!0-9]*) python3 -c 'import time; print(time.time_ns() // 1_000_000)' ;;
        *) printf '%s\n' "$((ns / 1000000))" ;;
    esac
}

GATE_COMMON_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# Exported: the normalizers below read files beside this one, also in the
# per-file workers the gates fork.
export GATE_COMMON_DIR

# The algebra backend every Rust prover run of the gates names explicitly:
# native, the default of a build with lean-unification. Its stdout is the
# Maude backend's but for the theory header's line "Maude version not used
# (native)" where Maude's names its version; every normalizer below blanks
# that line (maude_version_line.sed), so the comparisons with Haskell
# captures and the committed reference hashes hold on every backend. Set
# RS_ALGEBRA_BACKEND=maude for a binary built with --no-default-features. Exported, so that the per-file
# workers the gates fork read the same value.
RS_ALGEBRA_BACKEND="${RS_ALGEBRA_BACKEND:-native}"
export RS_ALGEBRA_BACKEND

# --- OOM prologue ------------------------------------------------------------
# oom_prologue [cap-kb]
#   Volunteer the calling process tree as the kernel's first OOM victim and cap
#   its address space (default 24 GiB; the sweeps' per-run cap is 16 GiB).
#   `ulimit -v` is per-process and inherited, so every prover child gets its
#   own ceiling — a runaway prover dies alone instead of taking the session.
oom_prologue() {
    echo 1000 > /proc/self/oom_score_adj 2>/dev/null || true
    ulimit -v "${1:-25165824}" 2>/dev/null || true
}

# --- environment-line strip policies -----------------------------------------
# Three DELIBERATELY different treatments of the volatile prover lines
# (Git revision / Compiled at / processing time / analyzed). Never unify them.
# All three blank the header's "Maude version" line the same way, by the one
# rule in maude_version_line.sed (see blank_maude_version below):
#
# strip_env — the GATE policy: drop volatile fields in the generated build
#   stamp and run summary. Stripping
#   `analyzed:` on both sides means the content-keyed caches need no
#   path rewrite when a hit comes from another checkout.
strip_env() {
    awk -v slice=normalized -f "$GATE_COMMON_DIR/load_output.awk" \
        | sed -E -f "$GATE_COMMON_DIR/maude_version_line.sed"
}
# strip_env_lines <file> — the TRIAGE policy: delete only the three lines no
#   run can reproduce, KEEPING `analyzed:` visible so the stricter triage
#   tools (diff_proof_raw.sh, corpus_raw_diff.sh) can still show a diff on a
#   line the gates ignore. Their caches rewrite the cached `analyzed:` path
#   to the current invocation's instead.
strip_env_lines() {
    grep -v -e '^Git revision:' -e '^Compiled at:' -e '^[[:space:]]*processing time:' "$1" \
        | sed -E -f "$GATE_COMMON_DIR/maude_version_line.sed"
}
# norm — the SWEEP policy: BLANK the four lines to placeholders on stdin.
#   A blanked line still pins that the line was printed and where, which is
#   what sweep_common.sh's nonempty_compared leans on (delete vs blank is the
#   difference between "no evidence" and "weak evidence").
norm() {
    sed -e 's/^Git revision:.*/GITREV/' -e 's/^Compiled at:.*/COMPILED/' \
        -e 's/^[[:space:]]*analyzed:.*/ANALYZED/' -e 's/^[[:space:]]*processing time:.*/PTIME/' \
        | sed -E -f "$GATE_COMMON_DIR/maude_version_line.sed"
}
# blank_maude_version — the one rule all three policies above share
#   (maude_version_line.sed): blank the theory header's "Maude version" line,
#   in which native and proved-only differ from the Maude backend and the
#   oracle. For text stored before that rule, such as a committed capture.
blank_maude_version() {
    sed -E -f "$GATE_COMMON_DIR/maude_version_line.sed"
}

# --- theory-load slices --------------------------------------------------------
# The blocks of no-prove load stdout that wf_gate.sh, pretty_gate.sh and the
# divergence fixtures compare.
#
# wf_block — the wellformedness report on stdin: either the success line, or
#   the WARNING block in the trailing wellformedness comment, up to its `*/`.
wf_block() {
    awk -v slice=wf -f "$GATE_COMMON_DIR/load_output.awk"
}
# theory_block — the pretty-printed theory echo on stdin: `theory … end`,
#   minus the trailing wf report and `Generated from:` build stamp, minus
#   everything after the closing `end` (the summary, which carries processing
#   time). A formal comment may quote a column-0 `end`, so the theory closes
#   at the LAST one. Interior comments (AC-variant blocks, guarded-formula
#   notes) are pretty-printer output and are kept.
theory_block() {
    awk -v slice=theory -f "$GATE_COMMON_DIR/load_output.awk"
}

# Compare the same slice of both load outputs. A gate can cache the oracle
# slice separately; a full load alone is enough, including under NO_HS_FILL.
slice_gate_one() {
    local rel="$1" slicer="$2" cached_slice="${3:-}"
    local f="$CORPUS_ROOT/$1" key checked_key fl hs rs d rrc tmp
    [ -f "$f" ] || { printf '%s\tSKIP_NO_HS\t0\n' "$rel"; return 0; }
    if ! key=$(ckey "$rel" "$f"); then
        printf '%s\tSKIP_INPUT_MANIFEST\t0\n' "$rel"
        return 0
    fi
    fl=$(flags_for "$rel")
    case " $fl " in *" --diff "*) printf '%s\tSKIP_UNSUPPORTED_DIFF\t0\n' "$rel"; return 0;; esac
    if [ -n "$cached_slice" ] && cache_gzip_valid "$HS_CACHE/$key.$cached_slice.gz"; then
        hs=$(zcat "$HS_CACHE/$key.$cached_slice.gz")
    elif cache_gzip_valid "$HS_CACHE/$key.load.gz"; then
        hs=$(zcat "$HS_CACHE/$key.load.gz" | "$slicer")
    else
        printf '%s\tSKIP_NO_HS\t0\n' "$rel"; return 0
    fi
    # Both slicers match something in every successful load, so an empty
    # oracle slice is missing evidence, not an empty block to compare.
    [ -n "$hs" ] || { printf '%s\tSKIP_NO_HS_SLICE\t0\n' "$rel"; return 0; }
    tmp=$(mktemp)
    # shellcheck disable=SC2086  # $fl must become distinct CLI arguments.
    timeout "$FILE_TIMEOUT" "$RS_PATH" --algebra-backend="$RS_ALGEBRA_BACKEND" --with-maude="$MAUDE" $fl --derivcheck-timeout="$DERIVCHECK_TIMEOUT" "$f" >"$tmp" 2>/dev/null
    rrc=$?
    if [ "$rrc" = 124 ]; then rm -f "$tmp"; printf '%s\tSKIP_RS_TIMEOUT\t0\n' "$rel"; return 0; fi
    if [ "$rrc" -ne 0 ]; then rm -f "$tmp"; printf '%s\tSKIP_RS_ERROR\t0\n' "$rel"; return 0; fi
    rs=$("$slicer" < "$tmp"); rm -f "$tmp"
    if ! checked_key=$(ckey "$rel" "$f") || [ "$checked_key" != "$key" ] \
            || ! comparison_identity_unchanged; then
        printf '%s\tSKIP_INPUT_CHANGED\t0\n' "$rel"; return 0
    fi
    d=$(diff <(printf '%s\n' "$hs") <(printf '%s\n' "$rs") | grep -c '^[<>]')
    if [ "$d" = 0 ]; then printf '%s\tMATCH\t0\n' "$rel"; else printf '%s\tDIFF\t%s\n' "$rel" "$d"; fi
}

# Normalize the two known pre-existing stderr divergences (NEITHER is any
# flag's — both reproduce on a plain `tamarin-prover <file>` run, and both are
# byte-identical between the current binary and a pre-branch build):
#
#   [Open Chains]        RS's derivation-check stage emits the "Too many chain
#                        constraints" warning twice where HS emits it once;
#                        consecutive duplicates of that exact line collapse.
#   [Saturating Sources] Both sides trace saturation progress on every CLI
#                        close (showSaturation = True), but the SEQUENCE COUNTS
#                        still differ structurally: HS traces once per force of
#                        a ClosedRuleCache thunk, RS once per saturation it
#                        actually runs — one extra sequence on a theory with a
#                        [sources] lemma, one where HS emits none on a theory
#                        whose proofs never consult a source case, and counts
#                        differing both ways under --auto-sources. 282 of
#                        the 372 case-studies-regression theories differ by
#                        these lines alone.
#
# Dropping them is the only way the stderr axis can police ANYTHING else: left
# in, the class alone paints the corpus red and a genuinely new warning hides
# in the noise. It is a real port gap, not an accepted divergence — closing it
# retires this filter.
#
# What that costs, measured by injecting lines into the RS side: a stderr line
# beginning "[Saturating Sources]" is invisible to every sweep whatever it says,
# and so is any difference in how many times the [Open Chains] warning repeats
# CONSECUTIVELY (the ledger's stderr-open-chains rows are the non-consecutive
# count differences, which do still surface). The parser-frame exception follows.
# Parser presentation differs deliberately. Only consume recognized frame lines;
# unexpected stderr, even after a parser error, must still reach the comparison.
# Rust uses an uncoded error header. Require the following source location
# before treating it as a parser frame, so ordinary runtime errors survive.
nerr() {
  awk '
    { duplicate_open = /^\[Open Chains\] Too many chain constraints/ && $0 == previous; previous = $0 }
    pending_error != "" {
      if ($0 ~ /^[[:space:]]+┌─ .+:[[:digit:]]+:[[:digit:]]+$/) {
        print "<parser diagnostic>"; rs_parser = 1; pending_error = ""; next
      }
      print pending_error; pending_error = ""
    }
    duplicate_open || /^\[Saturating Sources\]/ { next }
    rs_parser && /^$/ { rs_parser = 0; next }
    rs_parser && /^[[:space:]]*([[:digit:]]+[[:space:]]*)?(┌─|│|·|= )/ { next }
    hs_parser && /^(unexpected|expecting) / { next }
    { rs_parser = 0; hs_parser = 0 }
    /^error: / { pending_error = $0; next }
    /^".*" \(line [[:digit:]]+, column [[:digit:]]+\):$/ {
      print "<parser diagnostic>"; hs_parser = 1; next
    }
    { print }
    END { if (pending_error != "") print pending_error }
  '
}

# --- per-file canonical flags (file_flags.tsv) -------------------------------
# flags_for <relpath> — echo the extra prover flags for a corpus relpath
#   (empty if none, or if $FLAGS_MAP is unset/absent — a missing map means "no
#   flags", status 0).
flags_for() {
    [ -f "${FLAGS_MAP:-}" ] || return 0
    awk -F'\t' -v r="$1" '!/^#/ && $1==r {print $2; exit}' "$FLAGS_MAP"
}

# --- oracle and execution identity + gate cache key --------------------------
# patch_series_fingerprint <repo-root>
#   Hash the ordered patch list and every listed patch. This is the source
#   identity that setup.sh stamps beside the binary after its controlled build.
patch_series_fingerprint() {
    local repo=$1 series="$1/patches/series" name patch payload= sha
    [ -f "$series" ] || return 1
    while IFS= read -r name || [ -n "$name" ]; do
        case "$name" in ''|'#'*) continue ;; esac
        [ -f "$repo/patches/$name" ] || return 1
    done < "$series"
    while IFS= read -r name || [ -n "$name" ]; do
        case "$name" in ''|'#'*) continue ;; esac
        patch="$repo/patches/$name"
        sha=$(file_sha256 "$patch") || return 1
        payload+="$name"$'\t'"$sha"$'\n'
    done < "$series"
    printf '%s' "$payload" | sha256sum | cut -d' ' -f1
}

# file_sha256 <file> — hash one file without a pipeline hiding read failures.
file_sha256() {
    local line
    line=$(sha256sum < "$1") || return 1
    printf '%s\n' "${line%% *}"
}

# binary_sha256 <file> — the one executable-content fingerprint recipe.
binary_sha256() { file_sha256 "$1"; }

# Capture metadata around the hash so a concurrent replacement cannot attach
# new metadata to old bytes. ctime detects edits even if mtime is restored.
capture_binary_identity() {
    local path=$1 hash_var=$2 state_var=$3 before digest after
    before=$(stat -Lc '%d:%i:%s:%f:%y:%z' -- "$path") || return 1
    digest=$(binary_sha256 "$path") || return 1
    after=$(stat -Lc '%d:%i:%s:%f:%y:%z' -- "$path") || return 1
    [ "$before" = "$after" ] || return 1
    printf -v "$hash_var" '%s' "$digest"
    printf -v "$state_var" '%s' "$after"
    export "$hash_var" "$state_var"
}

# Capture the Rust binary used by the comparison half of a gate.  Its hash is
# deliberately not part of any Haskell cache key: rebuilding the port must not
# invalidate an expensive oracle cache, but a comparison already in flight
# must not silently straddle two Rust executables.
rs_fingerprint() {
    RS_FP_PATH=$1
    [ -x "$RS_FP_PATH" ] || return 1
    capture_binary_identity "$RS_FP_PATH" RS_FP RS_FILE_STATE || return 1
    export RS_FP_PATH RS_FP
}

binary_identity_unchanged() {
    local path=$1 expected=$2 state=${3:-} before after current
    before=$(stat -Lc '%d:%i:%s:%f:%y:%z' -- "$path") || return 1
    [ -z "$state" ] || [ "$before" != "$state" ] || return 0
    current=$(binary_sha256 "$path") || return 1
    after=$(stat -Lc '%d:%i:%s:%f:%y:%z' -- "$path") || return 1
    [ "$before" = "$after" ] && [ "$current" = "$expected" ]
}

rs_identity_unchanged() {
    [ -n "${RS_FP_PATH:-}" ] && [ -n "${RS_FP:-}" ] || return 1
    binary_identity_unchanged "$RS_FP_PATH" "$RS_FP" "${RS_FILE_STATE:-}"
}

# execution_fingerprint <maude-binary> <derivcheck-timeout>
#   Set EXEC_FP and EXEC_FP_SALT for every Haskell-output cache.  The oracle
#   version and Tamarin's derivation-check cap select reusable output across
#   platforms. Executable hashes only detect replacement during this run.
execution_fingerprint() {
    local maude=$1 deriv=$2 payload version
    [ -x "$maude" ] || {
        echo "execution_fingerprint: maude '$maude' is not executable" >&2
        return 1
    }
    capture_binary_identity "$maude" MAUDE_FP MAUDE_FILE_STATE || return 1
    MAUDE_FP_PATH=$maude
    version=$("$maude" --version) || return 1
    [ -n "$version" ] || return 1
    payload=$(printf 'format=2\nmaude_version=%s\nderivcheck_timeout=%s\n' \
        "$version" "$deriv") || return 1
    EXEC_FP=$(printf '%s' "$payload" | sha256sum | cut -d' ' -f1) || return 1
    EXEC_FP_SALT=${EXEC_FP:0:12}
}

# producer_identity_unchanged
# Check the executables captured at startup; rehash only if metadata changed.
# This guard detects a tool replaced during the run, independently of the
# portable versions used to select persistent cache entries.
execution_identity_unchanged() {
    [ -n "${MAUDE_FP_PATH:-}" ] && [ -n "${MAUDE_FP:-}" ] || return 1
    binary_identity_unchanged "$MAUDE_FP_PATH" "$MAUDE_FP" "${MAUDE_FILE_STATE:-}" || return 1
    if [ -n "${DOT_FP_PATH:-}" ]; then
        binary_identity_unchanged "$DOT_FP_PATH" "${DOT_FP:-}" "${DOT_FILE_STATE:-}" || return 1
    fi
}

producer_identity_unchanged() {
    execution_identity_unchanged || return 1
    [ -n "${HS_FP_PATH:-}" ] && [ -n "${HS_FP:-}" ] || return 1
    binary_identity_unchanged "$HS_FP_PATH" "$HS_BINARY_FP" "${HS_FILE_STATE:-}"
}

# Use after a Rust invocation has contributed to a verdict.  The oracle and
# execution identities protect the cached/reference side; the Rust identity
# protects the side being certified without coupling it to the cache key.
comparison_identity_unchanged() {
    producer_identity_unchanged && rs_identity_unchanged
}

# Rust-only checks have no Haskell producer, but still depend on Maude and the
# selected Rust executable remaining fixed for the duration of the run.
rs_execution_identity_unchanged() {
    execution_identity_unchanged && rs_identity_unchanged
}

# duration_seconds <GNU-timeout-duration>
# Convert the integer s/m/h/d spellings accepted by timeout(1), for deciding
# whether a cached timeout reached at least the cap requested by this run.
duration_seconds() {
    local value=$1 number unit factor
    if [[ "$value" =~ ^([0-9]+)([smhd]?)$ ]]; then
        number=${BASH_REMATCH[1]}
        unit=${BASH_REMATCH[2]}
        case $unit in
            ''|s) factor=1 ;;
            m) factor=60 ;;
            h) factor=3600 ;;
            d) factor=86400 ;;
        esac
        printf '%s\n' "$((number * factor))"
    else
        return 1
    fi
}

# hs_fingerprint <oracle-binary> [maude-binary] [repo-root]
# Capture version and source attestation once for both cache selection and
# oracle_rev_check. Executable bytes only verify the attestation and detect
# replacement during a run; persistent identities remain version-based.
hs_fingerprint() {
    local hs=$1 repo=${3:-$GATE_COMMON_DIR/..} output main stamp key value
    local stamp_binary stamp_pin stamp_series
    local -a maude_args=()
    capture_binary_identity "$hs" HS_BINARY_FP HS_FILE_STATE || return 1
    [ -z "${2:-}" ] || maude_args=("--with-maude=$2")
    output=$(timeout 60 "$hs" "${maude_args[@]}" --version 2>/dev/null) || return 1
    HS_VERSION=$(printf '%s\n' "$output" | head -1)
    [ -n "$HS_VERSION" ] || return 1
    HS_REVISION=$(printf '%s\n' "$output" | sed -n 's/^Git revision: \([^ ,]*\).*/\1/p')
    HS_ATTESTATION_STATUS=missing
    HS_ATTESTATION_PIN=
    HS_PATCH_SERIES=unattested
    main=$(git -C "$repo" worktree list --porcelain 2>/dev/null \
        | awk '/^worktree/{print $2; exit}') || main=
    for stamp in "${hs}.tamarin-rs-oracle" \
            "$repo/tamarin-prover-testing/.stack-work/tamarin-rs-oracle" \
            "${main:+$main/tamarin-prover-testing/.stack-work/tamarin-rs-oracle}"; do
        [ -r "$stamp" ] || continue
        HS_ATTESTATION_STATUS=mismatch
        stamp_binary= stamp_pin= stamp_series=
        while IFS='=' read -r key value || [ -n "$key" ]; do
            case "$key" in
                binary_sha256) stamp_binary=$value ;;
                pin) stamp_pin=$value ;;
                patch_series_sha256) stamp_series=$value ;;
            esac
        done < "$stamp"
        if [ "$stamp_binary" = "$HS_BINARY_FP" ]; then
            HS_ATTESTATION_STATUS=matched
            HS_ATTESTATION_PIN=$stamp_pin
            HS_PATCH_SERIES=$stamp_series
            break
        fi
    done
    HS_FP=$(printf 'format=2\nversion=%s\nrevision=%s\npatch_series=%s\n' \
        "$HS_VERSION" "$HS_REVISION" "$HS_PATCH_SERIES" | sha256sum | cut -d' ' -f1) || return 1
    HS_FP_SALT=${HS_FP:0:12}
    HS_FP_PATH=$hs
    export HS_BINARY_FP
}
# parser_input_manifest <theory> [flags]
#   Ask the real parser which include/preprocessor/oracle inputs are active.
#   Tagged TSV rows are `S<TAB>x:<hex-source><TAB>x:<hex-staged>` and `O<...>`.
#   Encoding keeps arbitrary Unix path bytes out of the delimiters. Missing
#   active inputs are fatal (exit 1). Syntax rejection (exit 3) falls back to the
#   independent conservative scanner in input_manifest: malformed theories
#   are part of the parity corpus too, and must remain comparable.
parser_input_manifest() {
    local theory flags=${2:-}
    # NUL termination preserves trailing newlines in the filename.
    IFS= read -r -d '' theory < <(realpath -z -- "$1") || return 1
    local bin=${INPUT_MANIFEST_BIN:-${RS_PATH:-${RS_BIN:-${BIN:-$GATE_COMMON_DIR/../target/release/tamarin-rs}}}}
    [ -x "$bin" ] || {
        echo "input_manifest: no executable Rust prover at '$bin'" >&2
        return 1
    }
    local -a argv=()
    [ -z "$flags" ] || read -r -a argv <<< "$flags"
    "$bin" "${argv[@]}" input-manifest "$theory"
}

# Manifest paths use `x:<hex bytes>` so tabs, newlines, and non-UTF-8 Unix path
# bytes cannot corrupt the line-oriented format. Accept legacy/raw fields too:
# this keeps test doubles and old binaries useful, while every current producer
# emits the encoded form. The caller names the destination variable so trailing
# newlines survive (command substitution would strip them).
manifest_decode_into() {
    local field=$1 var=$2 escaped= i pair
    case "$field" in
        x:*[!0-9a-f]*|x:?) return 1 ;;
        x:*)
            field=${field#x:}
            [ $(( ${#field} % 2 )) -eq 0 ] || return 1
            for ((i=0; i<${#field}; i+=2)); do
                pair=${field:i:2}
                [ "$pair" != 00 ] || return 1
                escaped+="\\x$pair"
            done
            printf -v "$var" '%b' "$escaped"
            ;;
        *) printf -v "$var" '%s' "$field" ;;
    esac
}

manifest_encode() {
    printf 'x:'
    printf '%s' "$1" | od -An -v -tx1 | tr -d ' \n'
}

# Put legacy/raw rows from test doubles or an older binary into the current
# representation before union/dedup. Current encoded rows pass through.
manifest_normalize() {
    local tag source staged
    while IFS=$'\t' read -r tag source staged; do
        case "$tag" in S|O) ;; *) continue;; esac
        # Current producers encode every field together. A legacy source path
        # is absolute, so use that field to classify the whole row; this avoids
        # misreading an old relative path literally named `x:beef` as hex.
        case "$source" in
            x:*) ;;
            *)
                source=$(manifest_encode "$source") || return 1
                staged=$(manifest_encode "$staged") || return 1
                ;;
        esac
        printf '%s\t%s\t%s\n' "$tag" "$source" "$staged"
    done
}

# input_manifest <theory> [flags]
#   Union the parser's exact manifest with a deliberately conservative,
#   parser-independent scan of existing includes and executable oracle paths.
#   Cache correctness must not depend solely on the Rust parser being tested:
#   if it accidentally omits an input, the independent side still invalidates
#   the entry. The parser remains authoritative for active missing includes;
#   other syntax failures retain the independent conservative identity.
input_manifest() {
    local theory=$1 flags=${2:-} exact conservative root root_field root_name_field error
    [ -f "$theory" ] && [ -r "$theory" ] || {
        echo "input_manifest: theory '$theory' is not a readable file" >&2
        return 1
    }
    error=$(mktemp) || return 1
    if exact=$(parser_input_manifest "$theory" "$flags" 2>"$error"); then
        exact=$(manifest_normalize <<< "$exact") || { rm -f "$error"; return 1; }
    else
        local status=$?
        if [ "$status" -ne 3 ]; then
            cat "$error" >&2
            rm -f "$error"
            return 1
        fi
        # The gate still runs both provers and compares their parse failure.
        # Key the attempt on every existing dependency the grammar-independent
        # scanner can see, rather than making malformed corpus fixtures
        # permanently uncacheable.
        exact=
    fi
    rm -f "$error"
    conservative=$(python3 "$GATE_COMMON_DIR/conservative_inputs.py" "$theory" "$flags") \
        || return 1
    IFS= read -r -d '' root < <(realpath -z -- "$theory") || return 1
    root_field=$(manifest_encode "$root") || return 1
    # Parameter expansion preserves a basename ending in newlines; command
    # substitution around basename(1) would silently remove them.
    root_name_field=$(manifest_encode "${root##*/}") || return 1
    {
        printf 'S\t%s\t%s\n' "$root_field" "$root_name_field"
        printf '%s\n%s\n' "$exact" "$conservative" | awk -F'\t' 'NF >= 3'
    } | LC_ALL=C awk -F'\t' '!seen[$0]++'
}

# shared_cache_root <repo-root>
#   One cache pool under the common/main worktree, shared by linked worktrees.
shared_cache_root() {
    local repo=$1 common shared
    if [ -n "${TAMARIN_RS_CACHE_ROOT:-}" ]; then
        printf '%s\n' "$TAMARIN_RS_CACHE_ROOT"
        return 0
    fi
    common=$(git -C "$repo" rev-parse --path-format=absolute --git-common-dir 2>/dev/null) \
        || common=
    if [ -n "$common" ]; then shared=$(dirname "$common"); else shared=$repo; fi
    printf '%s/scripts/.gate_cache\n' "$shared"
}

# shared_cache_dir <repo-root> <name> [legacy-dir]
#   Resolve a named cache below the common root.  On first use, an old cache in
#   the main checkout is renamed into place under a migration lock; a legacy
#   directory in any other worktree is left untouched for manual import.
shared_cache_dir() {
    local repo=$1 name=$2 legacy=${3:-} root target fd common shared
    root=$(shared_cache_root "$repo") || return 1
    mkdir -p "$root" || return 1
    target="$root/$name"
    exec {fd}>"$root/.migration.lock" || return 1
    flock "$fd" || { exec {fd}>&-; return 1; }
    if [ ! -e "$target" ] && [ -n "$legacy" ] && [ -d "$legacy" ]; then
        common=$(git -C "$repo" rev-parse --path-format=absolute --git-common-dir 2>/dev/null) \
            || common=
        shared=${common:+$(dirname "$common")}
        case "$legacy" in
            "$shared"/*) mv "$legacy" "$target" || { flock -u "$fd"; exec {fd}>&-; return 1; } ;;
            *) echo "shared_cache_dir: preserving worktree-local legacy cache $legacy; import it into $target manually" >&2 ;;
        esac
    fi
    mkdir -p "$target" || { flock -u "$fd"; exec {fd}>&-; return 1; }
    flock -u "$fd"; exec {fd}>&-
    printf '%s\n' "$target"
}

# Non-web cache publication primitives. Callers lock one key across their
# check/run/publish transaction; payloads are validated and atomically renamed
# from the destination filesystem.
cache_entry_lock() {
    local dir=$1 key=$2 var=$3 _cache_fd
    exec {_cache_fd}>"$dir/$key.lock" || return 1
    flock "$_cache_fd" || { exec {_cache_fd}>&-; return 1; }
    printf -v "$var" '%s' "$_cache_fd"
}
cache_entry_unlock() {
    local fd=$1
    flock -u "$fd"; exec {fd}>&-
}

# A nonzero run with no diagnostic or product is not reproducible evidence
# about its input: it commonly means the process could not start or was killed
# by its environment. Such a result must not become a durable cache entry.
transient_silent_failure() {
    [ "$1" -ne 0 ] && [ ! -s "$2" ] && [ ! -s "$3" ]
}

# claim_output <path> <fd-var>
# Hold an exclusive lock beside a shared result file for the caller's lifetime.
# Without it, two gate runs interleave rows and can manufacture both duplicate
# evidence and misleading row-count failures.
claim_output() {
    local target=$1 var=$2 _output_fd
    mkdir -p "$(dirname "$target")" || return 1
    exec {_output_fd}>"$target.lock" || return 1
    if ! flock -n "$_output_fd"; then
        echo "ERROR: another gate is writing '$target'" >&2
        exec {_output_fd}>&-
        return 1
    fi
    if ! : > "$target"; then
        exec {_output_fd}>&-
        return 1
    fi
    printf -v "$var" '%s' "$_output_fd"
}
cache_publish_text() {
    local target=$1 value=$2 tmp
    tmp=$(mktemp "$(dirname "$target")/.publish.XXXXXX") || return 1
    printf '%s' "$value" > "$tmp" && mv -f "$tmp" "$target" || { rm -f "$tmp"; return 1; }
}
cache_publish_gzip() {
    local target=$1 source=$2 tmp
    tmp=$(mktemp "$(dirname "$target")/.publish.XXXXXX") || return 1
    gzip -c "$source" > "$tmp" && gzip -t "$tmp" && mv -f "$tmp" "$target" \
        || { rm -f "$tmp"; return 1; }
}
cache_gzip_valid() { [ -f "$1" ] && gzip -t "$1" 2>/dev/null; }

# Fill the shared no-prove Haskell load artifact used by pretty_gate and
# wf_gate. The caller supplies the already-computed input key and flags; this
# helper owns the per-entry lock and rechecks both inputs and producer bytes
# before publishing.
hs_load_cache_fill() {
    local rel=$1 f=$2 key=$3 fl=$4 timeout_secs=$5
    local lock_fd tmp rc checked_key
    cache_entry_lock "$HS_CACHE" "$key" lock_fd || return 0
    cache_gzip_valid "$HS_CACHE/$key.load.gz" \
        && { cache_entry_unlock "$lock_fd"; return 0; }
    case " $fl " in *" --diff "*) cache_entry_unlock "$lock_fd"; return 0;; esac
    tmp=$(mktemp) || { cache_entry_unlock "$lock_fd"; return 0; }
    # shellcheck disable=SC2086  # $fl must become distinct CLI arguments.
    if timeout "$timeout_secs" "$HS_PATH" --with-maude="$MAUDE" $fl \
            --derivcheck-timeout="$DERIVCHECK_TIMEOUT" "$f" >"$tmp" 2>/dev/null; then
        rc=0
    else
        rc=$?
    fi
    # These gates cover valid loadable corpus inputs. Any nonzero status means
    # the stdout is not a reference result, even when it looks complete.
    if [ "$rc" -ne 0 ]; then
        echo "  HS FAILED   $rel (rc=$rc, cap ${timeout_secs}s) — nothing cached" >&2
        rm -f "$tmp"; cache_entry_unlock "$lock_fd"; return 0
    fi
    # Command substitution in the former producers stripped trailing newlines,
    # so one or more blank lines counted as empty. Preserve that contract while
    # streaming large outputs through a file.
    if ! grep -q . "$tmp"; then
        echo "  HS EMPTY!   $rel${fl:+  (flags: $fl)} — nothing cached" >&2
        rm -f "$tmp"; cache_entry_unlock "$lock_fd"; return 0
    fi
    if ! checked_key=$(ckey "$rel" "$f") || [ "$checked_key" != "$key" ] \
            || ! producer_identity_unchanged; then
        echo "  INPUT CHANGED  $rel while Haskell was running — nothing cached" >&2
        rm -f "$tmp"; cache_entry_unlock "$lock_fd"; return 0
    fi
    cache_publish_gzip "$HS_CACHE/$key.load.gz" "$tmp" || true
    rm -f "$tmp"
    cache_entry_unlock "$lock_fd"
}

# Publish proof stdout only after its exit status is durable. Callers hold the
# entry lock, so an orphaned .rc after a payload failure is harmless and the
# next fill may retry; the unsafe inverse (.full.gz without .rc) is impossible.
cache_publish_proof() {
    local rc_target=$1 payload_target=$2 rc=$3 source=$4
    cache_publish_text "$rc_target" "$rc" || return 1
    cache_publish_gzip "$payload_target" "$source"
}

_include_shas_from_manifest() {
    local manifest=$1 first=1 tag src_field rel_field src rel identity_rel sha
    while IFS=$'\t' read -r tag src_field rel_field; do
        [ "$tag" = S ] || continue
        if [ "$first" = 1 ]; then first=0; continue; fi
        manifest_decode_into "$src_field" src || return 1
        manifest_decode_into "$rel_field" rel || return 1
        sha=$(file_sha256 "$src") || return 1
        identity_rel=$rel
        case "$rel" in *$'\t'*|*$'\n'*) identity_rel=$rel_field;; esac
        if [ -z "$identity_rel" ]; then
            identity_rel=$src
            case "$src" in *$'\t'*|*$'\n'*) identity_rel=$src_field;; esac
            identity_rel="external:$identity_rel"
        fi
        printf '%s %s\n' "$sha" "$identity_rel"
    done <<< "$manifest"
}

_oracle_shas_from_manifest() {
    local manifest=$1 src_field rel_field src rel identity_rel sha mode
    local -a rows=()
    while IFS=$'\t' read -r tag src_field rel_field; do
        [ "$tag" = O ] || continue
        manifest_decode_into "$src_field" src || return 1
        manifest_decode_into "$rel_field" rel || return 1
        sha=$(file_sha256 "$src") || return 1
        mode=$(stat -Lc '%a' "$src") || return 1
        identity_rel=$rel
        case "$rel" in *$'\t'*|*$'\n'*) identity_rel=$rel_field;; esac
        if [ -z "$identity_rel" ]; then
            identity_rel=$src
            case "$src" in *$'\t'*|*$'\n'*) identity_rel=$src_field;; esac
            identity_rel="external:$identity_rel"
        fi
        rows+=("$sha $mode $identity_rel")
    done <<< "$manifest"
    [ "${#rows[@]}" -eq 0 ] || printf '%s\n' "${rows[@]}" | sort -u
}

# input_content_key <theory> [flags]
#   Canonical identity for every source input seen by the parser.  Producer
#   identity deliberately lives outside this key so the same helper can back
#   gate caches, proof caches, web caches and reference certificates.
input_content_key() {
    local theory=$1 flags=${2:-} theory_sha inc ora manifest payload
    theory_sha=$(file_sha256 "$theory") || return 1
    manifest=$(input_manifest "$theory" "$flags") || return 1
    inc=$(_include_shas_from_manifest "$manifest") || return 1
    ora=$(_oracle_shas_from_manifest "$manifest") || return 1
    payload=$(printf 'format=1\ntheory_sha256=%s\nflags_sha256=%s\nincludes:\n%s\noracles:\n%s\n' \
        "$theory_sha" "$(printf '%s' "$flags" | sha256sum | cut -d' ' -f1)" \
        "$inc" "$ora") || return 1
    printf '%s' "$payload" | sha256sum | cut -d' ' -f1
}

# input_scope_fingerprint <corpus-root> <flags-map> <relpath...>
#   Hash the exact sorted relpath/input-key pairs covered by a run.  This is a
#   certificate identity, not just a file count: a different same-sized
#   allowlist cannot certify a reference update.
input_scope_fingerprint() {
    local corpus=$1 flags_map=$2 rel key
    shift 2
    local tmp
    tmp=$(mktemp) || return 1
    local FLAGS_MAP=$flags_map
    for rel in "$@"; do
        key=$(input_content_key "$corpus/$rel" "$(flags_for "$rel")") || {
            rm -f "$tmp"
            return 1
        }
        printf '%s\t%s\n' "$rel" "$key" >> "$tmp" || {
            rm -f "$tmp"
            return 1
        }
    done
    LC_ALL=C sort -u "$tmp" -o "$tmp" || { rm -f "$tmp"; return 1; }
    file_sha256 "$tmp"
    local rc=$?
    rm -f "$tmp"
    return "$rc"
}
# ckey <relpath> <abs-file> — the gate cache key. Uses $HS_FP_SALT (set by
#   hs_fingerprint), $EXEC_FP_SALT (set by execution_fingerprint),
#   parser-selected dependencies and flags_for, so an entry whose
#   included fragments or oracle scripts changed, a flagged entry and an entry
#   produced by a different oracle binary are all a MISS. KEY FORMAT (shared by
#   corpus_file_diff.sh, wf_gate.sh, pretty_gate.sh and triage_diff_vs_hs.sh):
#     <sha256(canonical theory/include/oracle/flags identity)>
#                     __e<first 12 hex of EXEC_FP>__b<first 12 hex of HS_FP>__out3
#   out2 confined normalization to the generated trailer and summary; out3
#   also blanks the header's "Maude version" line (maude_version_line.sed).
ckey() {
    local h fl
    [ -n "${EXEC_FP_SALT:-}" ] || {
        echo "ckey: execution_fingerprint has not been computed" >&2
        return 1
    }
    fl=$(flags_for "$1")
    h=$(input_content_key "$2" "$fl") || return 1
    printf '%s__e%s__b%s__out3' "$h" "$EXEC_FP_SALT" "$HS_FP_SALT"
}

# --- gate file list ----------------------------------------------------------
# allowlist_guard — a set-but-unreadable ALLOWLIST is a typo, not a request for
#   the default: falling through would silently run something other than what
#   was asked for.
allowlist_guard() {
    if [ -n "${ALLOWLIST:-}" ] && [ ! -r "$ALLOWLIST" ]; then
        echo "ALLOWLIST '$ALLOWLIST' is not a readable file" >&2; exit 2
    fi
}
# filelist — the gates' shared precedence: explicit ALLOWLIST env > the
#   committed canonical corpus (scripts/parity_corpus.txt) > the sourcing
#   script's own filelist_fallback (corpus_file_diff.sh derives from PREV_TSV
#   or refuses; wf_gate.sh/pretty_gate.sh walk the corpus tree).
filelist() {
    if [ -n "${ALLOWLIST:-}" ]; then cat "$ALLOWLIST"
    elif [ -f "$GATE_COMMON_DIR/parity_corpus.txt" ]; then cat "$GATE_COMMON_DIR/parity_corpus.txt"
    else filelist_fallback; fi
}

# --- maude resolver ----------------------------------------------------------
# resolve_hs_oracle [repo-root] — print the oracle binary selected for a run.
# An explicit HS_PATH is authoritative and a broken value is a hard failure.
# Otherwise prefer this worktree's build, then the main worktree's shared build,
# then tamarin-prover on PATH.
resolve_hs_oracle() {
    local repo=${1:-$(cd "$GATE_COMMON_DIR/.." && pwd)} main c
    if [ -n "${HS_PATH:-}" ]; then
        if [ -x "$HS_PATH" ]; then printf '%s\n' "$HS_PATH"; return 0; fi
        echo "resolve_hs_oracle: HS_PATH='$HS_PATH' is not executable" >&2
        return 2
    fi
    for c in "$repo"/tamarin-prover-testing/.stack-work/install/*/*/*/bin/tamarin-prover; do
        if [ -x "$c" ]; then printf '%s\n' "$c"; return 0; fi
    done
    main=$(git -C "$repo" worktree list --porcelain 2>/dev/null \
        | awk '/^worktree/{print $2; exit}')
    if [ -n "$main" ] && [ "$main" != "$repo" ]; then
        for c in "$main"/tamarin-prover-testing/.stack-work/install/*/*/*/bin/tamarin-prover; do
            if [ -x "$c" ]; then printf '%s\n' "$c"; return 0; fi
        done
    fi
    if c=$(command -v tamarin-prover 2>/dev/null) && [ -n "$c" ]; then
        printf '%s\n' "$c"; return 0
    fi
    echo "resolve_hs_oracle: no Haskell tamarin-prover found in this worktree," \
         "the main worktree, or PATH" >&2
    return 2
}

# resolve_maude — print the one maude this run uses. Resolution order:
#     1. $MAUDE_PATH when set. Set-but-unusable is a HARD FAIL, never a
#        silent fall-through: a wrong MAUDE_PATH must not quietly become
#        whatever else is lying around.
#     2. `maude` on the operator's own PATH.
#     3. /home/linuxbrew/.linuxbrew/bin/maude (this box keeps maude off PATH).
#   Nothing resolving is a hard fail naming all three steps.
resolve_maude() {
    local m
    if [ -n "${MAUDE_PATH:-}" ]; then
        if [ -x "$MAUDE_PATH" ]; then printf '%s\n' "$MAUDE_PATH"; return 0; fi
        echo "resolve_maude: MAUDE_PATH='$MAUDE_PATH' is set but is not an executable" \
             "file — refusing to fall back to PATH or the linuxbrew install" \
             "(fix or unset MAUDE_PATH)" >&2
        return 2
    fi
    if m=$(command -v maude 2>/dev/null) && [ -n "$m" ]; then printf '%s\n' "$m"; return 0; fi
    if [ -x /home/linuxbrew/.linuxbrew/bin/maude ]; then
        printf '%s\n' /home/linuxbrew/.linuxbrew/bin/maude; return 0
    fi
    echo "resolve_maude: no maude found — \$MAUDE_PATH is unset, 'maude' is not on" \
         "PATH, and /home/linuxbrew/.linuxbrew/bin/maude does not exist." \
         "Install maude or set MAUDE_PATH." >&2
    return 2
}
# Make a backend named maude discoverable by child processes. Commands
# supporting --with-maude receive the selected executable explicitly.
maude_on_path() { PATH="$(dirname "$1"):$PATH"; export PATH; }

# --- preflights --------------------------------------------------------------
# oracle_rev_check <hs-bin> <maude> <repo-root>
#   The oracle IS the specification, so it must be the controlled setup.sh
#   build of the submodule pin plus the current ordered patch series. setup.sh
#   writes an attestation beside the executable containing those two source
#   identities and the executable's SHA-256; this check rejects a manually
#   rebuilt dirty worktree even when its base commit matches. The check is
#   skipped only when the repo has no readable gitlink. A binary built outside
#   a git checkout stamps `UNKNOWN`, which is rejected. Set
#   ALLOW_ORACLE_REV_MISMATCH=1 only for a deliberate cross-source comparison.
#   A byte-identical HS_PATH copy may use the canonical setup attestation.
#   Fingerprinting captures the version/revision using the explicit backend,
#   so no second process or attestation lookup is needed here.
oracle_rev_check() {
    local hs=$1 maude=$2 repo=$3 pin expected_series reason=
    hs_fingerprint "$hs" "$maude" "$repo" || {
        echo "ERROR: cannot fingerprint oracle '$hs'" >&2
        exit 2
    }
    ORACLE_REVISION=$HS_REVISION
    ORACLE_SOURCE_STATUS=verified
    ORACLE_SOURCE_NOTE=
    pin=$(git -C "$repo" rev-parse :tamarin-prover 2>/dev/null) || pin=
    if [ -z "$pin" ]; then
        ORACLE_SOURCE_STATUS=not-checked
        ORACLE_SOURCE_NOTE="no readable tamarin-prover gitlink"
        return 0
    fi
    if [ -z "$HS_REVISION" ]; then
        reason="prints no Git revision"
    elif [ "$HS_REVISION" != "$pin" ]; then
        reason="is revision $HS_REVISION but the submodule pin is $pin"
    elif [ "$HS_ATTESTATION_STATUS" = matched ]; then
        expected_series=$(patch_series_fingerprint "$repo") || expected_series=
        if [ "$HS_ATTESTATION_PIN" != "$pin" ]; then
            reason="attests pin ${HS_ATTESTATION_PIN:-missing}, expected $pin"
        elif [ -z "$expected_series" ] || [ "$HS_PATCH_SERIES" != "$expected_series" ]; then
            reason="was built with a different patch series"
        fi
    elif [ "$HS_ATTESTATION_STATUS" = mismatch ]; then
        reason="does not match any available setup.sh source attestation"
    else
        reason="has no setup.sh source attestation"
    fi
    if [ -n "$reason" ]; then
        ORACLE_SOURCE_STATUS=failed
        ORACLE_SOURCE_NOTE=$reason
        echo "ERROR: oracle '$hs' $reason — it would certify the port against" \
             "unverified Haskell sources (rebuild with ./setup.sh testing, or" \
             "ALLOW_ORACLE_REV_MISMATCH=1)" >&2
        if [ "${ALLOW_ORACLE_REV_MISMATCH:-0}" = 1 ]; then
            ORACLE_SOURCE_STATUS=waived
            ORACLE_SOURCE_NOTE="$reason (waived by ALLOW_ORACLE_REV_MISMATCH=1)"
        else
            exit 2
        fi
    else
        ORACLE_SOURCE_NOTE="revision and setup attestation match the submodule pin"
    fi
}

# rs_stale_check [rs-bin] [repo-root]  (defaults: $RS_BIN, $REPO)
#   Refuse to run when an in-tree target binary predates its sources — a stale
#   binary silently certifies the wrong code (ALLOW_STALE_BIN=1 overrides).
#   An external/sealed binary cannot truthfully be matched to this checkout by
#   Cargo dep-info or mtimes, so only fingerprint its contents for the run's
#   replacement guards. Its source provenance remains the caller's concern.
#
#   A `crates/**/*.rs` glob is not the whole input set. The binary also bakes
#   in files from OUTSIDE crates/ via `include_str!` — `tamarin-prover/data/
#   intruder_variants_{dh,bp}.spthy` are compiled into `intruder_variants.rs`,
#   so a submodule bump that edits them changes the port's behaviour on every
#   DH theory while leaving every path the glob covers untouched. Cargo already
#   records the complete list next to the binary in its dep-info file, so read
#   that when it is there rather than re-deriving it. Paths under `.git/` are
#   excluded: build.rs watches HEAD/refs/packed-refs to bake the revision and
#   timestamp into `Git revision:` / `Compiled at:`, and every gate normalizes
#   those two lines away, so a commit is not a reason to rebuild.
rs_stale_check() {
    local bin=${1:-$RS_BIN} repo=${2:-$REPO} newest= dep p missing= bin_abs target_abs
    bin_abs=$(realpath -m -- "$bin") || bin_abs=$bin
    target_abs=$(realpath -m -- "$repo/target") || target_abs=$repo/target
    case "$bin_abs" in
        "$target_abs"/*) ;;
        *)
            rs_fingerprint "$bin" || {
                echo "ERROR: cannot fingerprint Rust binary $bin" >&2
                exit 2
            }
            return 0
            ;;
    esac
    dep="$bin.d"
    if [ -f "$dep" ]; then
        while read -r p; do
            case $p in '' | */.git/*) continue ;; esac
            case $p in /*) ;; *) p="$repo/$p";; esac
            if [ ! -e "$p" ]; then missing=$p; break; fi
            if [ "$p" -nt "$bin" ]; then newest=$p; break; fi
        done < <(head -1 "$dep" | cut -d: -f2- | tr ' ' '\n')
    else
        # Older/non-Cargo builds have no dep-info. This conservative fallback
        # is necessarily broader, but must not replace Cargo's exact list when
        # it is available (test-only Rust files do not rebuild this binary).
        newest=$(find "$repo/crates" -name '*.rs' -newer "$bin" -print -quit 2>/dev/null)
    fi
    [ -n "$newest" ] || newest=$(find "$repo/crates" -name 'Cargo.toml' -newer "$bin" -print -quit 2>/dev/null)
    # The workspace root manifests are inputs too: a dependency bump there
    # rebuilds the binary but leaves every file under crates/ untouched.
    [ -n "$newest" ] || newest=$(find "$repo/Cargo.toml" "$repo/Cargo.lock" -newer "$bin" -print -quit 2>/dev/null)
    if [ -n "$missing" ]; then
        echo "ERROR: $bin dep-info names missing source $missing — rebuild first (ALLOW_STALE_BIN=1 to override)" >&2
        [ "${ALLOW_STALE_BIN:-0}" = 1 ] || exit 2
    elif [ -n "$newest" ]; then
        echo "ERROR: $bin is older than $newest — rebuild first (ALLOW_STALE_BIN=1 to override)" >&2
        [ "${ALLOW_STALE_BIN:-0}" = 1 ] || exit 2
    fi
    rs_fingerprint "$bin" || {
        echo "ERROR: cannot fingerprint Rust binary $bin" >&2
        exit 2
    }
}

# ensure_rs_binary <label> <rs-bin> [repo-root]  (default repo: this checkout)
#   Build the release prover (`tamarin-prover` is the package; its only bin
#   target is `tamarin-rs`) unless TAM_RS_NO_AUTO_BUILD is set, require an
#   executable <rs-bin>, then rs_stale_check it. Exits 2 on any failure,
#   naming <label>.
ensure_rs_binary() {
    local label=$1 bin=$2 repo=${3:-$GATE_COMMON_DIR/..}
    if [ -z "${TAM_RS_NO_AUTO_BUILD:-}" ]; then
        echo "$label: building RS (release)..." >&2
        ( cd "$repo" && cargo build --release -q -p tamarin-prover ) >&2 || {
            echo "$label: cargo build -p tamarin-prover failed" >&2
            exit 2
        }
    fi
    [ -x "$bin" ] || { echo "$label: no RS binary at $bin" >&2; exit 2; }
    rs_stale_check "$bin" "$repo"
}
