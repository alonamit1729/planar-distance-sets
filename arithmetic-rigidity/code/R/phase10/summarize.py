#!/usr/bin/env python3
# R, phase 10: per-signature summary of run?.log (extreme value of each link of the chain)
import sys, glob, collections
rows = []
for f in sorted(glob.glob(sys.argv[1] if len(sys.argv) > 1 else "run?.log")):
    for ln in open(f):
        p = ln.rstrip("\n").split("|")
        if len(p) < 24 or not p[2][0].isdigit(): continue
        d = {"pf": p[0], "q": p[1], "sig": tuple(map(int, p[2].split(","))), "status": p[23][:4].strip(), "cert": p[22]}
        for kv in p[3:22]:
            k, v = kv.split("="); d[k] = float(v)
        rows.append(d)
by = collections.defaultdict(list)
for d in rows: by[d["sig"]].append(d)
print(f"{len(rows)} (F,q) pairs; FAIL: {sum(d['status']!='OK' for d in rows)}; certified: {sum(d['cert']=='cert' for d in rows)}")
print("sig(e,l,s) | n | certified | max|L1.1-1| | min chev | max (2.3)/m2 | min Psi/PsiZ | min PsiZ/PsiB | min Reg1/RegB | min L9.6 lhs/kappa | min m2 | B(e,l,s) | min m2/B")
for sig in sorted(by):
    R = by[sig]; e, l, s = sig
    f = lambda g: [g(d) for d in R]
    reg = min(f(lambda d: d["Reg1"]/d["RegB"])) if l >= 1 else float("nan")
    l96 = min(f(lambda d: d["L9.6min"])) if l >= 1 else float("nan")
    B = R[0]["B"]; m2B = min(f(lambda d: d["m2"]/d["B"])) if l >= 1 and B > 0 else float("nan")
    print(f"{sig} | {len(R)} | {sum(d['cert']=='cert' for d in R)} | {max(f(lambda d: abs(d['L1.1']-1))):.1e} | {min(f(lambda d: d['chev'])):.2f} | {max(f(lambda d: d['(2.3)/m2'])):.4f} | {min(f(lambda d: d['Psi']/d['PsiZ'])):.3f} | {min(f(lambda d: d['PsiZ']/d['PsiB'])):.3f} | {reg:.3f} | {l96:.3f} | {min(f(lambda d: d['m2'])):.4f} | {B:.4f} | {m2B:.2f}")
