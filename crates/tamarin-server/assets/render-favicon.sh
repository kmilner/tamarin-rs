#!/usr/bin/env bash
# Regenerate the browser icon with librsvg and ImageMagick 7.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Sample the centre of each tile, skipping the fine grid and outer padding.
# The 16x16 artwork then scales to common tab sizes without blending tiles.
rsvg-convert -w 288 img/tamarin-rs-logo-vector.svg -o "$tmp/logo.png"
magick "$tmp/logo.png" -sample '18x18!' -shave 1x1 "$tmp/tiles.png"
for size in 64 48 32 24 16; do
    magick "$tmp/tiles.png" -sample "${size}x${size}" "$tmp/$size.png"
done
magick "$tmp"/{64,48,32,24,16}.png -strip img/favicon.ico
