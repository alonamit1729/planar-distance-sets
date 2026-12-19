#!/usr/bin/env python3
# R phase 12: read count_*.log (and r0.log), compare with Theorem NC-A: A ~ beta x / (sqrt(d_F) sqrt(log x)).
import re, math, glob, numpy as np
from collections import defaultdict
beta = {"K1": (0.69323303601347455, 13), "K2": (1.0086170947315078, 8), "K3": (0.57685410073229808, 12), "K3p": (0.57685410073229808, 12),
        "K4": (2.2726904685497728, 4729)}
data = defaultdict(dict)   # data[(name,t,sg)][x] = (lattice, norms)
for fn in sorted(glob.glob("count_K*.log")) + ["r0.log"]:
    for line in open(fn):
        m = re.match(r"(K\w+) (?:t=([\d.]+) )?sg=(-?1) x=([\d.]+) lattice=(\d+) .*?norms=(\d+)", line)
        if m:
            name, t, sg, x, lat, nr = m.groups()
            data[(name, round(float(t), 3) if t else 1.0, int(sg))][float(x)] = (int(lat), int(nr))
def c(name, x, nr):
    b, dF = beta[name]; return nr*math.sqrt(math.log(x))*math.sqrt(dF)/(b*x)
names = sorted({k[0] for k in data})
for name in names:
    b, dF = beta[name]
    keys = sorted(k for k in data if k[0] == name)
    xs = sorted(data[keys[0]])
    print(f"\n== {name}: beta={b:.6f}, d_F={dF}.  Entries: A(X,sg)*sqrt(log x)*sqrt(d_F)/(beta x)  (Theorem NC-A: -> 1)")
    print("   x        " + "  ".join(f"t={k[1]:<4} sg={k[2]:+d}" for k in keys) + "   max rel. spread")
    for x in xs:
        if x < 2**13 or (math.log2(x) % 2 and x != xs[-1]): continue
        vals = [c(name, x, data[k][x][1]) for k in keys if x in data[k]]
        print(f"   2^{int(math.log2(x)):<2}     " + "  ".join(f"{v:12.5f}" for v in vals) + f"   {(max(vals)-min(vals))/np.mean(vals):.2e}")
    # lattice sanity at xmax
    x = xs[-1]
    print("   lattice points at x_max / (x/sqrt(d_F)): " + "  ".join(f"{data[k][x][0]/(x/math.sqrt(dF)):.5f}" for k in keys if x in data[k]))
    # sign asymmetry per shape
    for t in sorted({k[1] for k in keys}):
        if (name, t, 1) in data and (name, t, -1) in data:
            s = []
            for x in xs:
                if x >= 2**13 and x in data[(name, t, 1)] and x in data[(name, t, -1)]:
                    p, q = data[(name, t, 1)][x][1], data[(name, t, -1)][x][1]
                    s.append((x, (p-q)/(p+q), (p-q)/math.sqrt(p+q)))
            print(f"   t={t}: (A+ - A-)/(A+ + A-) at x=2^13,2^17,2^21,2^25(or max): " + ", ".join(f"{a:+.2e} ({z:+.1f} sd)" for (x, a, z) in s if int(math.log2(x)) in (13, 17, 21, int(math.log2(xs[-1])))))
    # fits: mean over all (t,sg) of c(x); c = c_inf (1 + a/L) and c_inf + a/L + b/L^2, L = log x
    X = [x for x in xs if x >= 2**14 and all(x in data[k] for k in keys)]
    y = np.array([np.mean([c(name, x, data[k][x][1]) for k in keys]) for x in X]); L = np.log(np.array(X))
    for deg, lab in ((1, "c_inf + a/L"), (2, "c_inf + a/L + b/L^2")):
        A = np.vstack([L**(-j) for j in range(deg+1)]).T
        coef, res, *_ = np.linalg.lstsq(A, y, rcond=None)
        print(f"   fit {lab:22s} on x in [2^14, x_max], {len(X)} points, mean over shapes and signs: c_inf = {coef[0]:.4f}, other coefficients {np.round(coef[1:], 3)}, max residual {np.max(np.abs(A@coef-y)):.1e}")
    print(f"   last value of the mean: {y[-1]:.5f} at x=2^{int(math.log2(X[-1]))}")
