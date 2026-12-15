#!/usr/bin/env bash
# Copy the GUI sources that tamarin-rs builds and embeds into DIR: upstream's
# frontend build inputs and data/, with patches/gui/series applied. The
# submodule is never modified; like the oracle's patches/series, the series is
# applied to a copy.
#
#   scripts/gui_sources.sh DIR [UPSTREAM]
#
# DIR must be empty or absent. UPSTREAM is the tree to copy from (default: the
# submodule); scripts/bump_submodule.sh passes a checkout of the new pin.
# Prints `applied: NAME` or `already upstream: NAME` for each listed patch.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
patches="$root/patches/gui"
series="$patches/series"
[ $# -ge 1 ] && [ $# -le 2 ] || { echo "usage: $0 DIR [UPSTREAM]" >&2; exit 2; }
dir=$1
upstream="${2:-$root/tamarin-prover}"

# An empty series is a file without entries. Cargo watches patches/gui, and a
# watched path that is missing would rebuild the GUI on every build.
[ -f "$series" ] || { echo "ERROR: missing GUI patch series: $series" >&2; exit 1; }
[ -d "$upstream/frontend/src" ] && [ -d "$upstream/data" ] || {
    echo "ERROR: no upstream frontend/ and data/ in $upstream — run ./setup.sh first" >&2
    exit 1
}
mkdir -p "$dir"
[ -z "$(ls -A "$dir")" ] || { echo "ERROR: $dir is not empty" >&2; exit 1; }
dir="$(cd "$dir" && pwd)"

mkdir "$dir/frontend"
cp "$upstream/frontend/"{package.json,package-lock.json,tsconfig.json,vite.config.js} "$dir/frontend/"
cp -R "$upstream/frontend/src" "$dir/frontend/src"
cp -R "$upstream/data" "$dir/data"

names=()
while IFS= read -r name || [ -n "$name" ]; do
    case "$name" in ''|'#'*) continue ;; esac
    [ -f "$patches/$name" ] || {
        echo "ERROR: patch listed in patches/gui/series is missing: $name" >&2; exit 1; }
    names+=("$name")
done < "$series"
[ "${#names[@]}" -gt 0 ] || exit 0

command -v git >/dev/null || {
    echo "ERROR: git is required to apply patches/gui/series" >&2; exit 1; }
# Git must see DIR alone. Cargo's OUT_DIR lies inside this checkout, and a hook
# may export the caller's repository: either would send the patches, or the
# index below, to the wrong tree.
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_PREFIX
git -c init.defaultBranch=main -C "$dir" init -q

# A pin that contains the whole series: later patches edit lines next to
# earlier ones, so only the stack as a whole reverts cleanly. Revert it last
# to first in the index, which leaves the files alone.
git -C "$dir" add -A -f .
stack_upstream=1
for ((i=${#names[@]} - 1; i >= 0; i--)); do
    git -C "$dir" apply --cached --reverse "$patches/${names[$i]}" 2>/dev/null \
        || { stack_upstream=0; break; }
done

for name in "${names[@]}"; do
    patch="$patches/$name"
    if [ "$stack_upstream" = 1 ] \
            || git -C "$dir" apply --reverse --check "$patch" 2>/dev/null; then
        echo "already upstream: $name"
    elif git -C "$dir" apply --check "$patch" 2>/dev/null; then
        git -C "$dir" apply --whitespace=nowarn "$patch"
        echo "applied: $name"
    else
        echo "ERROR: patches/gui/$name does not apply to the GUI sources in $upstream." >&2
        echo "Run scripts/bump_submodule.sh --check for a per-patch report." >&2
        exit 1
    fi
done
rm -rf "$dir/.git"
