#!/bin/bash
# Solve all 579,529 six-point seven-distance patterns on one machine with many cores.
# Ubuntu 24.04:  sudo apt-get update && sudo apt-get install -y msolve singular python3-sympy python3-mpmath gcc
# Then:          bash run_all.sh      (about 28 core-hours; on 64 cores under an hour)
# Result:        six-points-solutions.jsonl.gz (one line per pattern, see solve6.py) and
#                six-points-curves.jsonl.gz (the patterns with curves, see curves6.py)
set -e
cd "$(dirname "$0")"
N=${N:-$(nproc)}
gcc -O3 -o enum enum.c
for i in 0 1 2 3; do ./enum $i 4 pats_$i.txt & done; wait
cat pats_?.txt > patterns.txt; rm pats_?.txt
wc -l patterns.txt                      # 579529
mkdir -p out
for i in $(seq 0 $((N-1))); do TMPDIR=$PWD/out python3 solve6.py $i $N patterns.txt out/part_$i.jsonl 1800 & done; wait
cat out/part_*.jsonl | gzip > six-points-solutions.jsonl.gz
# stage 2: patterns whose solutions include curves or surfaces (about 1%), by generic projection
zcat six-points-solutions.jsonl.gz | python3 -c "import sys,json; [print(r[0]) for r in map(json.loads,sys.stdin) if r[3]=='posdim']" > posdim.txt
wc -l posdim.txt
for i in $(seq 0 $((N-1))); do TMPDIR=$PWD/out python3 curves6.py $i $N 1e9 posdim.txt out/curves_$i.jsonl & done; wait
cat out/curves_*.jsonl | gzip > six-points-curves.jsonl.gz
python3 - <<'P'
import gzip, json, collections
c = collections.Counter(); n = 0
for l in gzip.open('six-points-solutions.jsonl.gz', 'rt'):
    r = json.loads(l); c[r[3]] += 1; n += len(r[5])
print(dict(c), 'rigid configurations:', n)
P
