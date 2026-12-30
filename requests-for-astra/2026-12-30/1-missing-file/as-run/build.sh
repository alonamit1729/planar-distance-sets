#!/bin/bash
# Cold build of PriceEntropy24 (ChatGPT's Lean project for Price's Assertion A), then the axiom report.
export PATH=/home/user/lean-replay/lean-4.36.0-linux/bin:$PATH
cd /home/user/lean-replay/proj/PriceEntropy24
echo "START $(date -u +%FT%TZ)"
lake build 2>&1
echo "BUILD-EXIT=$? $(date -u +%FT%TZ)"
cat > /home/user/lean-replay/Check.lean <<'LEAN'
import Application.PriceDegree
open PriceEntropy
#check @PriceEntropy.assertion_A
#print axioms PriceEntropy.assertion_A
#print axioms PriceEntropy.box_degree
LEAN
lake env lean /home/user/lean-replay/Check.lean 2>&1
echo "CHECK-EXIT=$? $(date -u +%FT%TZ)"
