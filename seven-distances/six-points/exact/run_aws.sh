#!/bin/bash
# Independent exact check of the cell (6,7) on one big Ubuntu 24.04 machine (c7i.16xlarge: 32 cores, about 4 to 10 hours).
#   bash run_aws.sh            starts the run in the background and returns; you can log out
#   tail run.log               progress
# Result: six67-check.tar in this folder. Run the same command again after any interruption; it continues where it stopped.
# The machine shuts itself down 4 hours after the run ends, and in any case 24 hours after it started.
set -e
cd "$(dirname "$0")"
command -v python3.12 > /dev/null || { echo "this needs Ubuntu 24.04 (Python 3.12)"; exit 1; }
if [ "$1" != go ]; then
  if [ -f run.pid ] && kill -0 "$(cat run.pid)" 2>/dev/null; then echo "already running; see: tail run.log"; exit 0; fi
  nohup bash run_aws.sh go >> run.log 2>&1 &
  echo $! > run.pid; echo "started; follow it with: tail -f run.log"; exit 0
fi
trap 'echo "STOPPED WITH AN ERROR, see the lines above"' ERR
sudo shutdown -h +1440
sudo apt-get update -qq
sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -qq g++ gcc libgmp-dev python3-venv curl > /dev/null
[ -d venv ] || python3.12 -m venv venv
venv/bin/pip install -q python-flint==0.9.0
gcc -O3 -o enum ../enum.c
g++ -O3 -std=c++17 engine/reduce.cpp -lgmpxx -lgmp -o engine/search
(cd engine && ../venv/bin/python test.py)
[ -f release.gz ] || { curl -fLsS --retry 5 -o release.tmp https://github.com/alonamit1729/planar-distance-sets/releases/download/g7-six-points-v1/rigid6_7.txt.gz && mv release.tmp release.gz; }
J=$(lscpu -p=CORE | grep -v '#' | sort -u | wc -l)     # physical cores
venv/bin/python -u verify_all.py release.gz out -j "$J" ${LIMIT:+--limit "$LIMIT"}
# patterns that hit a time limit get a second pass with long limits
grep -q 'ALL PROVED' out/summary.json || venv/bin/python -u verify_all.py release.gz out -j "$J" --hard ${LIMIT:+--limit "$LIMIT"}
venv/bin/python -u verify_all.py release.gz out -j "$J" --replay 0.02
tar cf six67-check.tar out/chunks out/summary.json out/open.json
ls -l six67-check.tar; cat out/summary.json; echo
echo "FINISHED. Copy six67-check.tar off this machine; it shuts down in 4 hours."
sudo shutdown -c; sudo shutdown -h +240
