#!/usr/bin/env bash
# Exports the declarations beneath the main theorems (run ../check.sh first) and checks them
# with two kernels: Lean's own (leanchecker) and nanoda, an independent kernel written in Rust.
# Both ship with Lean 4.35.0 in the toolchain used here; with another toolchain install
# lean4export and nanoda_lib yourself.
#
# Usage: kernels/run.sh /path/to/erdos-89 /path/to/scratch   (the export is about 1 GB)
set -uo pipefail
E89="$(cd "$1" && pwd)"
OUT="$(cd "$2" && pwd)"
HERE="$(cd "$(dirname "$0")/.." && pwd)"
LP="$(cd "$E89" && lake env printenv LEAN_PATH):$HERE/.build"
echo "EXPORT-START $(date -u +%FT%TZ)"
LEAN_PATH="$LP" leanexport PriceBridge.BridgeP2 -- Erdos89.erdos_89 Erdos89.first_box_finite \
  Erdos89.first_box_theta Erdos89.box_improvement_theta PriceBridge.priceP2 PriceBridge.priceP3 \
  PriceBridge.price_P2_P3 > "$OUT/cone.ndjson"
echo "EXPORT-EXIT=$? $(date -u +%FT%TZ)"
ls -l "$OUT/cone.ndjson" | awk '{print $5, "bytes"}'
sha256sum "$OUT/cone.ndjson" | awk '{print $1}'
echo "LEANCHECKER-START $(date -u +%FT%TZ)"
LEAN_PATH="$LP" leanchecker --from-export "$OUT/cone.ndjson"
echo "LEANCHECKER-EXIT=$? $(date -u +%FT%TZ)"
sed -e "s|@EXPORT@|$OUT/cone.ndjson|" -e "s|@PP@|$OUT/pp.txt|" "$HERE/kernels/nanoda-config.json" > "$OUT/nanoda-config.json"
touch "$OUT/pp.txt"
echo "NANODA-START $(date -u +%FT%TZ)"
nanoda_bin "$OUT/nanoda-config.json"
echo "NANODA-EXIT=$? $(date -u +%FT%TZ)"
cp "$OUT/pp.txt" "$HERE/kernels/pp.txt"
