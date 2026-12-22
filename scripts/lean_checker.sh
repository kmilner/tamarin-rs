#!/usr/bin/env bash
# Build the pinned Lean checker and verify generated certificates.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
rev="$(cat "$root/scripts/lean_checker.rev")"
repo="https://github.com/cascremers/tamarin-lean"
dir="${TAMARIN_LEAN_DIR:-$root/.lean-checker}"
package="$dir/tests"
targets=(MethodTests TamarinCert TamarinCertCore TamarinShared.DSL.Sources
  TamarinDyLean.Replay.Semantics TamarinDyLean.Cert.NatOrder
  TamarinDyLean.Cert.RuleInvariant TamarinDyLean.Cert.GraphReplay)

die() {
  echo "lean_checker.sh: $*" >&2
  exit 1
}

usage() {
  echo "Usage: $0 setup | check FILE.lean [FILE.lean ...]"
}

prepare() {
  local head="" changes
  # Git would otherwise resolve HEAD in the enclosing tamarin-rs checkout.
  if [ -e "$dir/.git" ]; then
    head="$(git -C "$dir" rev-parse --verify HEAD 2>/dev/null || true)"
  fi
  if [ -n "${TAMARIN_LEAN_DIR:-}" ]; then
    [ -d "$package" ] || die "$dir is not a tamarin-lean checkout"
    [ "$head" = "$rev" ] ||
      echo "warning: using $dir at ${head:-unknown revision}, expected $rev" >&2
  else
    if [ ! -e "$dir/.git" ]; then
      [ "$1" = setup ] || die "run './setup.sh lean' first"
      git init -q "$dir"
    fi
    changes="$(git -C "$dir" status --porcelain --untracked-files=normal)"
    [ -z "$changes" ] || die "$dir has local changes. Set TAMARIN_LEAN_DIR to use a development checkout."
    if [ "$head" != "$rev" ]; then
      [ "$1" = setup ] || die "checker revision changed. Run './setup.sh lean'"
      git -C "$dir" fetch -q --depth 1 "$repo" "$rev"
      git -C "$dir" checkout -q --detach "$rev"
    fi
  fi
  # Lean reads compiled modules. Let Lake update them before each invocation.
  (cd "$package" && lake --quiet --log-level=error build "${targets[@]}")
}

case "${1:-}" in
  -h|--help|help) usage; exit 0 ;;
  setup) [ "$#" = 1 ] || { usage >&2; exit 2; } ;;
  check) [ "$#" -ge 2 ] || { usage >&2; exit 2; } ;;
  *) usage >&2; exit 2 ;;
esac

[[ "$rev" =~ ^[0-9a-f]{40}$ ]] || die "scripts/lean_checker.rev must hold one commit hash"
command -v lake >/dev/null || die "install elan (https://github.com/leanprover/elan)"
if [ "$1" = setup ]; then
  echo "Setting up the Lean checker in $dir. The first build takes several minutes."
  prepare setup
  echo "Lean checker ready in $dir"
  exit 0
fi

shift
for file in "$@"; do
  [ -f "$file" ] || die "no such file: $file"
done
prepare check
result="$(mktemp)"
trap 'rm -f "$result"' EXIT
for file in "$@"; do
  [[ "$file" = /* ]] || file="$PWD/$file"
  # Preserve the original filename for diagnostics and relative includes.
  # Require the audit to finish even if a file ends Lean processing early.
  : > "$result"
  cat "$file" "$root/scripts/audit_certificate.lean" |
    (cd "$package" && TAMARIN_AUDIT_RESULT="$result" lake env lean --error=hasSorry --stdin "$file")
  [ -s "$result" ] || die "audit did not run for $file"
  echo "Lean accepted $file ($(cat "$result") audited)"
done
