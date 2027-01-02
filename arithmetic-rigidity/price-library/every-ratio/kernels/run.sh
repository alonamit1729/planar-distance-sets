#!/usr/bin/env bash
# Exports the declarations beneath the main theorems (run ../check.sh first, with the same two
# paths) and checks them with two kernels: Lean's own (leanchecker) and nanoda, an independent
# kernel written in Rust. Both ship with Lean 4.35.0 in the toolchain used here; with another
# toolchain install lean4export and nanoda_lib yourself.
#
# Usage: kernels/run.sh /path/to/erdos-89 /path/to/scratch   (the export is about 1 GB)
set -uo pipefail
E89="$(cd "$1" && pwd)"
WORK="$(cd "$2" && pwd)"
HERE="$(cd "$(dirname "$0")/.." && pwd)"
LP="$WORK/ratio/out:$(cd "$E89" && lake env printenv LEAN_PATH):$HERE/.build"
echo "EXPORT-START $(date -u +%FT%TZ)"
LEAN_PATH="$LP" leanexport Roots -- Erdos89.erdos_89 Erdos89.first_box \
  Erdos89.first_box_all Erdos89.box_improvement_fixed Erdos89.degree_bound_exp \
  PriceKBridge.priceB PriceCBridge.prop45 PriceCBridge.prop45_ten > "$WORK/cone.ndjson"
echo "EXPORT-EXIT=$? $(date -u +%FT%TZ)"
ls -l "$WORK/cone.ndjson" | awk '{print $5, "bytes"}'
sha256sum "$WORK/cone.ndjson" | awk '{print $1}'
echo "LEANCHECKER-START $(date -u +%FT%TZ)"
LEAN_PATH="$LP" leanchecker --from-export "$WORK/cone.ndjson"
echo "LEANCHECKER-EXIT=$? $(date -u +%FT%TZ)"
sed -e "s|@EXPORT@|$WORK/cone.ndjson|" -e "s|@PP@|$WORK/pp.txt|" "$HERE/kernels/nanoda-config.json" > "$WORK/nanoda-config.json"
touch "$WORK/pp.txt"
echo "NANODA-START $(date -u +%FT%TZ)"
nanoda_bin "$WORK/nanoda-config.json"
echo "NANODA-EXIT=$? $(date -u +%FT%TZ)"
cp "$WORK/pp.txt" "$HERE/kernels/pp.txt"
