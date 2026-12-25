#!/bin/bash
# Retry the patterns that hit solve6.py's time limit in run_all.sh, with a longer limit and fewer workers.
# Run from this folder after run_all.sh:   nohup bash retry_timeouts.sh > retry_timeouts.log 2>&1 &
# Workers: one per 8 GB of memory (override with W=...). Each msolve call gets LIMIT seconds (default 6 h).
# A crashed msolve (e.g. out of memory) is recorded as status "error ..." and the worker moves on; errors also go to
# out/retry_<i>.log.  Result: retry.jsonl.gz.
set -e
cd "$(dirname "$0")"
LIMIT=${LIMIT:-21600}
MEMGB=$(awk '/MemTotal/ {print int($2/1048576)}' /proc/meminfo)
W=${W:-$(( MEMGB / 8 ))}; [ "$W" -ge 1 ] || W=1; [ "$W" -le "$(nproc)" ] || W=$(nproc)
zcat six-points-solutions.jsonl.gz | python3 -c "
import sys, json
for l in sys.stdin:
    r = json.loads(l)
    if r[3] == 'timeout': print(r[0], r[1])" > timeouts.txt
echo "$(wc -l < timeouts.txt) patterns, $W workers, limit $LIMIT s"
mkdir -p out
for i in $(seq 0 $((W-1))); do
  TMPDIR=$PWD/out python3 solve6.py $i $W timeouts.txt out/retry_$i.jsonl $LIMIT 2> out/retry_$i.log &
done
wait
cat out/retry_*.jsonl | gzip > retry.jsonl.gz
zcat retry.jsonl.gz | python3 -c "import sys,json,collections; print(collections.Counter(json.loads(l)[3][:30] for l in sys.stdin))"
