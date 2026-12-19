#!/bin/sh
# Compile the four source papers in a scratch copy (never in paper/) to get their .aux files.
P="$(cd "$(dirname "$0")/../../paper" && pwd)"
mkdir -p /tmp/merge
for f in dense-subsets dense-subsets-cm dense-subsets-nc quadratic-rigidity; do
  mkdir -p /tmp/merge/$f; cp "$P/$f.tex" /tmp/merge/$f/
  (cd /tmp/merge/$f && latexmk -pdf -interaction=nonstopmode -silent $f.tex >/dev/null 2>&1; echo "$f rc=$?")
done
