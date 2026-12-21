#!/bin/sh
# Build Paper 3. The companion papers are compiled first so that their .aux files exist
# (xr-hyper reads their theorem numbers from there).
set -e
here=$(cd "$(dirname "$0")" && pwd)
python3 "$here/../tools/make_bib.py"
(cd "$here/../../../norms-in-number-fields/paper" && latexmk -pdf -interaction=nonstopmode -silent norms-in-number-fields.tex)
(cd "$here/../../../lattice-circles/paper" && latexmk -pdf -interaction=nonstopmode -silent lattice-circles.tex)
cd "$here" && latexmk -pdf -interaction=nonstopmode -silent arithmetic-rigidity.tex
