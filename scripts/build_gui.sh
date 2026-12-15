#!/usr/bin/env bash
# Build the GUI that tamarin-rs embeds: the pinned upstream frontend/ and data/
# with patches/gui/series applied (scripts/gui_sources.sh), without modifying
# the submodule. Writes OUT/frontend/dist and OUT/data, which
# `tamarin-rs interactive --data-dir OUT/data` serves.
# Cargo passes a directory inside OUT_DIR; standalone use defaults to target/gui.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
for tool in node npm; do
    command -v "$tool" >/dev/null || {
        echo "ERROR: $tool is required to build the GUI (install Node.js 22.12+ or 24+)." >&2
        exit 1
    }
done
gui_dir="${1:-$root/target/gui}"
mkdir -p "$gui_dir"
gui_dir="$(cd "$gui_dir" && pwd)"
build_dir=$(mktemp -d "$gui_dir/.build.XXXXXX")
trap 'rm -rf "$build_dir"' EXIT
bash "$root/scripts/gui_sources.sh" "$build_dir"
(
    cd "$build_dir/frontend"
    npm ci --cache "${npm_config_cache:-$gui_dir/npm-cache}" --include=dev --no-audit --no-fund
    npm run build
)
for asset in intdot-graph.es.js intdot-staticgraph.es.js intdot-dynamicgraph.es.js intdot-style.css; do
    test -s "$build_dir/frontend/dist/$asset" || {
        echo "ERROR: frontend build did not produce $asset" >&2
        exit 1
    }
done
# Keep the previous assets until the build succeeds, and leave them untouched
# when nothing changed, so that Cargo does not recompile their embedding.
mkdir -p "$gui_dir/frontend"
if diff -qr "$build_dir/frontend/dist" "$gui_dir/frontend/dist" >/dev/null 2>&1 \
        && diff -qr "$build_dir/data" "$gui_dir/data" >/dev/null 2>&1; then
    echo "GUI assets already current"
    exit 0
fi
rm -rf "$gui_dir/frontend/dist" "$gui_dir/data"
mv "$build_dir/frontend/dist" "$gui_dir/frontend/dist"
mv "$build_dir/data" "$gui_dir/data"
echo "GUI assets ready in $gui_dir"
