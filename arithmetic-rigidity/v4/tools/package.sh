#!/bin/sh
# Build the Hexagon package of version 4: flatten the paper (tools/flatten.py), zip the flattened
# source with the two programs in anc/, and compile the ZIP from scratch with three pdfLaTeX passes,
# as Hexagon does. Writes hexagon/arithmetic-rigidity.tex and hexagon/arithmetic-rigidity-v4-hexagon.zip.
set -e
v4=$(cd "$(dirname "$0")/.." && pwd)
zip="$v4/hexagon/arithmetic-rigidity-v4-hexagon.zip"
python3 "$v4/tools/flatten.py"
tmp=$(mktemp -d)
mkdir -p "$tmp/src/anc" "$tmp/build"
cp "$v4/hexagon/arithmetic-rigidity.tex" "$tmp/src/"
cp "$v4/anc/constants.py" "$v4/anc/discs.py" "$tmp/src/anc/"
rm -f "$zip"
(cd "$tmp/src" && zip -X -q "$zip" arithmetic-rigidity.tex anc/constants.py anc/discs.py)
cd "$tmp/build"
unzip -q "$zip"
for i in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error arithmetic-rigidity.tex >/dev/null
done
warnings=$(grep -c -E '^(LaTeX|Package [^ ]*) Warning' arithmetic-rigidity.log || true)
pages=$(sed -n 's/^Output written on arithmetic-rigidity.pdf (\([0-9]*\) pages.*/\1/p' arithmetic-rigidity.log)
echo "ZIP compiled from scratch: $pages pages, $warnings LaTeX warnings ($tmp/build/arithmetic-rigidity.pdf)"
