#!/usr/bin/env bash
# Builds Price's Lean library extended to every ratio bound (the two patches in parts/) next to a
# built checkout of https://github.com/Leeham06972452/erdos-89 at commit 67b7fdf, checks that the
# published theorems of the library still hold, compiles the four files of PriceKBridge/,
# which prove our statement PriceB (9/10), and compiles Goel's definitions and PriceCBridge/BridgeC.lean,
# which prove his Proposition 4.5 for every constant. Each step's output goes to logs/.
#
# Usage: ./check.sh /path/to/erdos-89 /path/to/scratch
# The checkout must be at commit 67b7fdf2b2a0d928684fc9c16f3d07635a594814 and built with
# `lake exe cache get && lake build` (about 30 minutes on 4 cores). The scratch directory must be
# empty; the extended library is built there (about 400 MB). `lean` must be Lean 4.35.0 (with elan,
# the file lean-toolchain of this folder selects it). JOBS (default 4) sets the parallel jobs of
# the rebuild, which takes about 25 minutes with 4 jobs.
set -euo pipefail
REV=67b7fdf2b2a0d928684fc9c16f3d07635a594814
E89="$(cd "$1" && pwd)"
WORK="$(cd "$2" && pwd)"
HERE="$(cd "$(dirname "$0")" && pwd)"
JOBS="${JOBS:-4}"
[ "$(git -C "$E89" rev-parse HEAD)" = "$REV" ] || { echo "erdos-89 is not at commit $REV"; exit 1; }
[ -z "$(ls -A "$WORK")" ] || { echo "$WORK is not empty"; exit 1; }
cd "$HERE"
lean --version | grep -q "version 4.35.0" || { echo "lean is not Lean 4.35.0"; exit 1; }
LP0="$(cd "$E89" && lake env printenv LEAN_PATH)"
mkdir -p logs .build/PriceKBridge .build/PriceCBridge .build/PlanarDistinctDistances/Defs

echo "== 1. A copy of the library with the two patches"
git clone -q "$E89" "$WORK/ratio"
git -C "$WORK/ratio" checkout -q "$REV"
git -C "$WORK/ratio" apply "$HERE/parts/1-c-fixed-ratio.patch"
git -C "$WORK/ratio" apply "$HERE/parts/2-ab-every-ratio.patch"
git -C "$WORK/ratio" diff --stat "$REV" | tail -1

echo "== 2. Rebuild every module that changed or imports a changed one (logs/rebuild.txt)"
cp -a "$E89/.lake/build/lib/lean" "$WORK/ratio/out"
MODS=$(git -C "$WORK/ratio" diff --name-only "$REV" | grep '^Erdos89/' | sed 's/\.lean$//; s#/#.#g')
LEAN_PATH="$LP0" python3 -I "$HERE/rebuild_revdeps.py" "$WORK/ratio" "$JOBS" $MODS
cp "$WORK/ratio/logs/rebuild.log" logs/rebuild.txt
tail -1 logs/rebuild.txt
grep -q "; failed \[\]; blocked \[\]" logs/rebuild.txt || { echo "the rebuild failed"; exit 1; }
LPX="$WORK/ratio/out:$LP0"

echo "== 3. The library's own final files, and the published statements"
for m in Solution Audit; do
  LEAN_PATH="$LPX" lean -R "$WORK/ratio" -o "$WORK/ratio/out/$m.olean" "$WORK/ratio/$m.lean" > "logs/$m.txt" 2>&1 \
    || { cat "logs/$m.txt"; echo "$m.lean failed"; exit 1; }
done
tail -2 logs/Audit.txt
LEAN_PATH="$LP0" lean Statements.lean > logs/statements-original.txt 2>&1
LEAN_PATH="$LPX" lean Statements.lean > logs/statements-extended.txt 2>&1
cmp -s logs/statements-original.txt logs/statements-extended.txt \
  || { echo "a published statement changed"; exit 1; }
echo "The published statements are unchanged."
LEAN_PATH="$LPX" lean Checks.lean 2>&1 | tee logs/Checks.txt

echo "== 4. The bridge to our PriceB (9/10)"
LP="$LPX:$HERE/.build"
for f in Statement Common FirstBoxK BridgeB; do
  echo "-- PriceKBridge/$f.lean"
  LEAN_PATH="$LP" lean -R . -o ".build/PriceKBridge/$f.olean" -i ".build/PriceKBridge/$f.ilean" \
    "PriceKBridge/$f.lean" 2>&1 | tee "logs/$f.txt"
  [ "${PIPESTATUS[0]}" -eq 0 ] || { echo "PriceKBridge/$f.lean failed"; exit 1; }
done

echo "== 5. Goel's definitions, and the bridge to his Proposition 4.5"
for m in PlanarDistinctDistances/Defs/Basic PlanarDistinctDistances/Defs/Structure \
         PlanarDistinctDistances/Defs/PriceBox PlanarDistinctDistances/Defs/Assertions \
         PriceCBridge/BridgeC Roots; do
  echo "-- $m.lean"
  LEAN_PATH="$LP" lean -R . -o ".build/$m.olean" -i ".build/$m.ilean" "$m.lean" 2>&1 \
    | tee "logs/$(basename "$m").txt"
  [ "${PIPESTATUS[0]}" -eq 0 ] || { echo "$m.lean failed"; exit 1; }
done
echo "All steps passed."
