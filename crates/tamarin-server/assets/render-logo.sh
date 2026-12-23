#!/usr/bin/env bash
# Regenerate the embedded welcome banner and favicon with librsvg,
# ImageMagick 7 and TeX Live (Libertinus and Latin Modern).
set -euo pipefail
cd "$(dirname "$0")"
logo=tamarin-rs-logo-vector.svg
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p img

# The upstream stylesheet repeats a one-pixel strip behind the 124px banner.
magick -size 1x124 gradient:'#fffaf5-#f4e6db' -depth 8 -strip img/tamarin-logo-3-1-0.png
rsvg-convert -w 108 "$logo" -o "$tmp/logo.png"
magick img/tamarin-logo-3-1-0.png -scale '420x124!' \
    "$tmp/logo.png" -geometry +17+8 -composite \
    -font "$(kpsewhich LibertinusSerif-Semibold.otf)" -pointsize 48 \
    -fill '#282322' -annotate +136+65 'Tamarin' \
    -fill '#ab3916' -annotate +310+65 '-rs' \
    -font "$(kpsewhich lmroman10-regular.otf)" -pointsize 17 \
    -fill '#483d38' -annotate +138+93 'Tamarin prover interactive mode' \
    -depth 8 -strip img/tamarin-logo-3-0-0.png

for size in 64 48 32 24 16; do
    rsvg-convert -w "$size" "$logo" -o "$tmp/$size.png"
done
magick "$tmp"/{64,48,32,24,16}.png -strip img/favicon.ico
