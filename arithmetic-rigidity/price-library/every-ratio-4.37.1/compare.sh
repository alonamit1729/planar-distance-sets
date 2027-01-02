#!/usr/bin/env bash
# Rebuilds the Lean files of this folder from Price's repository
# https://github.com/Leeham06972452/erdos-89 at commit 67b7fdf, the two patches of
# ../every-ratio/parts/ (the library extended to every ratio bound, Lean 4.35.0) and
# port-4.37.1.patch (the port to Lean 4.37.1), and checks that they are identical to the files
# here. It needs git and a network connection, not Lean.
#
# Usage: ./compare.sh [/path/to/erdos-89]
# Without an argument it clones the repository into a temporary directory.
set -euo pipefail
REV=67b7fdf2b2a0d928684fc9c16f3d07635a594814
HERE="$(cd "$(dirname "$0")" && pwd)"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
if [ $# -ge 1 ]; then
  git clone -q "$(cd "$1" && pwd)" "$WORK/tree"
else
  git clone -q https://github.com/Leeham06972452/erdos-89 "$WORK/tree"
fi
git -C "$WORK/tree" checkout -q "$REV"
git -C "$WORK/tree" apply "$HERE/../every-ratio/parts/1-c-fixed-ratio.patch"
git -C "$WORK/tree" apply "$HERE/../every-ratio/parts/2-ab-every-ratio.patch"
git -C "$WORK/tree" apply "$HERE/port-4.37.1.patch"
cd "$WORK/tree"
find Erdos89 Erdos89.lean Solution.lean Audit.lean Challenge.lean -name '*.lean' | sort > "$WORK/theirs.txt"
(cd "$HERE" && find Erdos89 Erdos89.lean Solution.lean Audit.lean Challenge.lean -name '*.lean' | sort) > "$WORK/ours.txt"
cmp -s "$WORK/theirs.txt" "$WORK/ours.txt" || { diff "$WORK/theirs.txt" "$WORK/ours.txt"; echo "The lists of files differ."; exit 1; }
while read -r f; do
  cmp -s "$f" "$HERE/$f" || { echo "$f differs"; exit 1; }
done < "$WORK/theirs.txt"
echo "All $(wc -l < "$WORK/theirs.txt") Lean files are identical to Price's repository with the three patches."
