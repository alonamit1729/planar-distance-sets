#!/bin/sh
# Investigator C phase 2: all enumeration runs quoted in journal/C-phase2-model-sets.md.  Output: enum_logs/*.log
cd "$(dirname "$0")"; mkdir -p enum_logs
run() { python3 model_enum.py "$1" "$2" "$3" $4 $5 $6 2>&1 | grep -v "PARI stack" > "enum_logs/$7.log"; }
cat > /tmp/C_enum_jobs.txt <<'J'
Q(sqrt-3)|x^2+x+1|1e3,1e4,1e5,1e6|eis
Q(i)|x^2+1|1e3,1e4,1e5,1e6|gauss
Q(sqrt-7)|x^2+x+2|1e3,1e4,1e5,1e6|qm7
Q(sqrt-15)|x^2+x+4|1e3,1e4,1e5,1e6|qm15
Q(sqrt-23)|x^2+x+6|1e3,1e4,1e5,1e6|qm23
Q(zeta12)|polcyclo(12)|1e3,1e4,1e5,1e6,4e6|z12
Q(zeta8)|polcyclo(8)|1e3,1e4,1e5,1e6|z8
Q(zeta5)|polcyclo(5)|1e3,1e4,1e5,1e6,4e6|z5
Q(s-3,s5)|x^4-x^3+2*x^2+x+1|1e3,1e4,1e5,1e6|q225
Q(i,s5)|x^4+3*x^2+1|1e3,1e4,1e5,1e6|q400
Q(s-3,s-7)|x^4-x^3-x^2-2*x+4|1e3,1e4,1e5,1e6|q441
Q(s-3,s13)|x^4-x^3+7*x^2-18*x+12|1e3,1e4,1e5,1e6|q1521
nonCM-x^4-2|x^4-2|1e3,1e4,1e5,1e6|nc2048
nonCM-x^4+2x^2-1|x^4+2*x^2-1|1e3,1e4,1e5,1e6|nc1024
Q(zeta7)|polcyclo(7)|1e3,1e4,1e5|z7
Q(zeta9)|polcyclo(9)|1e3,1e4,1e5|z9
J
cat /tmp/C_enum_jobs.txt | xargs -P 3 -I{} sh -c 'IFS="|"; set -- $1; python3 model_enum.py "$1" "$2" "$3" 2>&1 | grep -v "PARI stack" > "enum_logs/$4.log"' _ {}
x() { python3 model_enum.py "$@" 2>&1 | grep -v "PARI stack"; }
{ x "x^4-2 diamond" "x^4-2" 1e3,3e3,1e4,1e5,1e6 --diamond --brute; x "x^4+2x^2-1 diam" "x^4+2*x^2-1" 1e3,1e4,1e5,1e6 --diamond
  x "x^4+x^2-1 diam" "x^4+x^2-1" 1e3,1e4,1e5,1e6 --diamond; } > enum_logs/extra.log
{ x "zeta12 radii 1:0.5" "polcyclo(12)" 1e4,1e5,1e6 --radii 1,0.5; x "zeta5 brute" "polcyclo(5)" 3e3 --brute
  x "zeta7 brute" "polcyclo(7)" 3e3 --brute; x "Q(sqrt-3) brute" "x^2+x+1" 300,3000 --brute; x "Q(zeta12) brute" "polcyclo(12)" 300,3000 --brute; } > enum_logs/extra2.log
cat enum_logs/*.log > model_enum.log
