#!/bin/sh
# reviewer phase 7: all quadratic runs
for f in "1 0 5" "2 2 3"; do for m in 2 3 4 5 6 7; do python3 quad.py $f $m 1000000 pari; echo; done; done > quad_m20.log 2>&1
for f in "1 1 6" "2 1 3"; do for m in 2 3 4 5 6; do python3 quad.py $f $m 1000000 pari; echo; done; done > quad_m23.log 2>&1
for f in "2 2 3" "2 1 3"; do for m in 2 3 6; do python3 quad.py $f $m 10000000; echo; done; done > quad_nonprincipal_1e7.log 2>&1
