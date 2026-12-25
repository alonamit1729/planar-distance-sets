#!/bin/bash
# Retry the curve patterns that failed in the first run (166 msolve timeouts at 300 s, 10 msolve crashes, probably out of
# memory). Each msolve call gets CURVES_TIMEOUT seconds and MSOLVE_THREADS threads; workers: one per 8 cores and 16 GB.
# Run from this folder after run_all.sh (needs msolve, singular, python3-sympy, python3-mpmath):
#     bash retry_curves.sh            -> curves-retry.jsonl.gz
set -e
cd "$(dirname "$0")"
MEMGB=$(awk '/MemTotal/ {print int($2/1048576)}' /proc/meminfo); A=$(( $(nproc) / 8 )); B=$(( MEMGB / 16 ))
W=${W:-$(( A < B ? A : B ))}; [ "$W" -ge 1 ] || W=1
export CURVES_TIMEOUT=${CURVES_TIMEOUT:-14400} MSOLVE_THREADS=${MSOLVE_THREADS:-8}
mkdir -p out
for i in $(seq 0 $((W-1))); do TMPDIR=$PWD/out python3 curves6.py $i $W 1e9 curves_retry.txt out/cretry_$i.jsonl 2> out/cretry_$i.log & done; wait
cat out/cretry_*.jsonl | gzip > curves-retry.jsonl.gz
zcat curves-retry.jsonl.gz | python3 -c "import sys,json,collections; print(collections.Counter(json.loads(l)['status'][:20] for l in sys.stdin))"
