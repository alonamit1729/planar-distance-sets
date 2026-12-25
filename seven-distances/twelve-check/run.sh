#!/bin/bash
# The whole check, about 45 minutes on four cores. Usage: ./run.sh WORKDIR
# PRIMES="2521 3697" ./run.sh WORKDIR   uses two primes only (about 12 minutes).
# Needs g++ (with libquadmath), msolve, Macaulay2, and python3 with mpmath, numpy, python-sat, ortools.
set -e
S=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; W=$(cd "$1" && pwd)
G="g++ -std=gnu++20 -O3 -march=native -pthread"
$G -o $W/patterns $S/patterns.cpp; $G -o $W/rigid $S/rigid.cpp -lquadmath; $G -o $W/families $S/families.cpp
$W/patterns $W 4 | tee $W/patterns.log
python3 $S/solve.py $W $W/sol7.jsonl 4
python3 - $W <<'P'
import json, sys
W = sys.argv[1]; R = sorted(map(json.loads, open(W+"/sol7.jsonl")), key=lambda r: r["i"])
with open(W+"/K7.txt", "w") as f:
    for r in R:
        for s in r["sols"]: print(r["i"], r["pat"], 1, *s, file=f)
with open(W+"/fam.txt", "w") as f: f.writelines("%d %s\n" % (r["i"], r["pat"]) for r in R if r["dim"] == 1)
with open(W+"/three.txt", "w") as f: f.writelines("%d %s\n" % (r["i"], r["pat"]) for r in R if max(r["pat"]) == "2")
P
$W/rigid $W/K7.txt $W/found_rigid.txt 4 | tee $W/rigid.log
python3 $S/curves.py $W/fam.txt $W/comps.txt 4; python3 $S/curves.py $W/three.txt $W/three_comps.txt 4
$W/families $W/comps.txt $W/three_comps.txt $W/found_fam.txt 4 ${PRIMES:-$(cat $S/primes.txt)} | tee $W/families.log
rm -f $W/convex_patterns.txt
python3 $S/convex.py $W 12 | tee $W/convex12.log; python3 $S/convex.py $W 11 | tee $W/convex11.log
python3 $S/lift.py $W $W/found_fam.txt $W/K12fam.txt | tee $W/lift.log; python3 $S/lift.py $W $W/convex_patterns.txt $W/K12convex.txt | tee -a $W/lift.log
cat $W/found_rigid.txt $W/K12fam.txt $W/K12convex.txt > $W/K12.txt
$W/rigid $W/K12.txt $W/final.txt 4 | tee $W/final.log; sort -o $W/final.txt -t" " -k3 $W/final.txt
# ---- only now the published lists
python3 $S/compare_patterns.py $W | tee $W/compare.log
python3 $S/export_six.py $W/six.json; python3 $S/compare.py $W/six.json $W/pub6.txt; python3 $S/compare.py $S/../twelve/result.json $W/pub7.txt
cat $W/pub6.txt $W/pub7.txt > $W/published.txt; cat $W/final.txt $W/published.txt > $W/union.txt
for x in final published union; do echo "== $x"; $W/rigid $W/$x.txt $W/$x.out 4 | grep -E "^inputs|sets with"; done | tee -a $W/compare.log
