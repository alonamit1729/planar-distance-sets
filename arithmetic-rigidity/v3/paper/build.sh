#!/bin/sh
# Build Paper 3. The theorem numbers of the companion papers are read (xr-hyper) from the
# frozen labels of their posted versions in companions/.
set -e
here=$(cd "$(dirname "$0")" && pwd)
python3 "$here/../tools/make_bib.py"
cd "$here" && latexmk -pdf -interaction=nonstopmode -silent arithmetic-rigidity.tex
