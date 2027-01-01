#!/usr/bin/env bash
# Compiles the five files of PriceBridge/ against a built checkout of Liam Price's repository
# https://github.com/Leeham06972452/erdos-89 at commit 67b7fdf and prints the axioms of the
# main theorems. Each file's output goes to logs/<file>.txt.
#
# Usage: ./check.sh /path/to/erdos-89
# The checkout must be at commit 67b7fdf2b2a0d928684fc9c16f3d07635a594814 and built with
# `lake exe cache get && lake build` (about 30 minutes on 4 cores). `lean` must be Lean 4.35.0
# (with elan, the file lean-toolchain of this folder selects it).
set -euo pipefail
REV=67b7fdf2b2a0d928684fc9c16f3d07635a594814
E89="$(cd "$1" && pwd)"
HERE="$(cd "$(dirname "$0")" && pwd)"
[ "$(git -C "$E89" rev-parse HEAD)" = "$REV" ] || { echo "erdos-89 is not at commit $REV"; exit 1; }
cd "$HERE"
lean --version | grep -q "version 4.35.0" || { echo "lean is not Lean 4.35.0"; exit 1; }
LP="$(cd "$E89" && lake env printenv LEAN_PATH):$HERE/.build"
mkdir -p .build/PriceBridge logs
for f in Statement Theta Bridge FirstBoxTheta BridgeP2; do
  echo "== PriceBridge/$f.lean"
  LEAN_PATH="$LP" lean -R . -o ".build/PriceBridge/$f.olean" -i ".build/PriceBridge/$f.ilean" \
    "PriceBridge/$f.lean" 2>&1 | tee "logs/$f.txt"
  [ "${PIPESTATUS[0]}" -eq 0 ] || { echo "PriceBridge/$f.lean failed"; exit 1; }
done
echo "All five files compile."
