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
  cat <<EOF
Usage: $0 setup
       $0 check FILE.lean [FILE.lean ...]
       $0 examine FILE.lean EXTRA.lean
       $0 syntax FILE.lean [FILE.lean ...]

check    accept each certificate module or reject it.
examine  check FILE.lean, then run Lean on EXTRA.lean, which may
         "import Certificate" to state further facts about the checked module.
syntax   list what the syntactic gate would refuse, without running Lean on
         the module. This is no check of a certificate.
EOF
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
  tools
}

# Build both tools independently of the certificate so that its contents
# cannot change how Lean parses the audit. Keep the build cache between runs.
tools() {
  local out="$package/.lake/build/audit" name
  mkdir -p "$out"
  for name in certificate_gate audit_certificate; do
    cmp -s "$root/scripts/$name.lean" "$out/$name.lean" || cp "$root/scripts/$name.lean" "$out/$name.lean"
  done
  cmp -s "$package/lean-toolchain" "$out/lean-toolchain" || cp "$package/lean-toolchain" "$out/lean-toolchain"
  cat > "$out/lakefile.toml.new" <<'EOF'
name = "certificate-audit"

[[lean_exe]]
name = "certificate_gate"
root = "certificate_gate"
# The gate needs the interpreter to run the library’s command elaborators.
supportInterpreter = true

[[lean_exe]]
name = "audit_certificate"
root = "audit_certificate"
EOF
  cmp -s "$out/lakefile.toml.new" "$out/lakefile.toml" || cp "$out/lakefile.toml.new" "$out/lakefile.toml"
  (cd "$out" && lake --quiet --log-level=error build certificate_gate audit_certificate)
  bin="$out/.lake/build/bin"
}

case "${1:-}" in
  -h|--help|help) usage; exit 0 ;;
  setup) [ "$#" = 1 ] || { usage >&2; exit 2; } ;;
  check|syntax) [ "$#" -ge 2 ] || { usage >&2; exit 2; } ;;
  examine) [ "$#" = 3 ] || { usage >&2; exit 2; } ;;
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

mode="$1"
shift
for file in "$@"; do
  [ -f "$file" ] || die "no such file: $file"
done
prepare check
if [ "$mode" = syntax ]; then
  status=0
  for file in "$@"; do
    (cd "$package" && lake env "$bin/certificate_gate" --syntax-only "$(realpath "$file")") || status=1
  done
  exit "$status"
fi
extra=""
if [ "$mode" = examine ]; then
  extra="$(realpath "$2")"
  set -- "$1"
fi
# Pass the compiled module and manifest to the audit in a fresh directory.
work="$(mktemp -d)"
trap 'rm -rf "${work:?}"' EXIT
for file in "$@"; do
  [[ "$file" = /* ]] || file="$PWD/$file"
  rm -f "${work:?}/Certificate.olean" "${work:?}/manifest.json"
  # Keep elaboration diagnostics on stderr. Only the audit writes the
  # verdict report to stdout.
  (cd "$package" && lake env "$bin/certificate_gate" "$file" "$work" >&2) ||
    die "Lean rejected $file"
  # Import the compiled module in a separate process after the gate succeeds.
  (cd "$package" && lake env "$bin/audit_certificate" "$work" "$file") ||
    die "Lean rejected $file"
  if [ -n "$extra" ]; then
    (cd "$package" && lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" exec lean --error=hasSorry "$2"' sh "$work" "$extra") ||
      die "Lean rejected $extra"
  fi
done
