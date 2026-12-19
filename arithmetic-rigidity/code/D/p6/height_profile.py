#!/usr/bin/env python3
"""Phase 6: uniformity in theta of Theorem E.  For every Gaussian fraction theta = a/q (q up to units and conjugation,
N(q) <= QMAX, a mod q coprime to q) compute
   E1(theta)  = mean over norms n <= X of |S_n(theta)|/r(n),
   E1b(theta) = the same over norms with r(n) >= RMIN,
and print, per N(q), the max and the mean over a and q.  The claim of Theorem E is that sup_{N(q) > Q} E1 tends to
the generic (minor-arc) level as Q grows; the right height is the norm of the *Gaussian* denominator.
usage: height_profile.py X QMAX RMIN"""
import sys, math, numpy as np
X = int(float(sys.argv[1])); QMAX = int(sys.argv[2]); RMIN = int(sys.argv[3])
R = math.isqrt(X)
xs, ys = np.meshgrid(np.arange(-R, R+1), np.arange(-R, R+1), indexing='ij')
m = (xs*xs + ys*ys <= X) & ((xs != 0) | (ys != 0))
xs = xs[m]; ys = ys[m]; n = xs*xs + ys*ys
o = np.argsort(n, kind='stable'); xs = xs[o].astype(float); ys = ys[o].astype(float); n = n[o]
starts = np.flatnonzero(np.r_[True, n[1:] != n[:-1]]); r = np.diff(np.r_[starts, len(n)]).astype(float)
big = r >= RMIN
print(f"X={X} norms={len(r)} norms with r>={RMIN}: {big.sum()}")
def E(t1, t2):
    S = np.add.reduceat(np.cos(2*np.pi*(t1*xs + t2*ys)), starts)
    v = np.abs(S)/r
    return v.mean(), v[big].mean()
g = E(math.sqrt(2) % 1, math.sqrt(3) % 1); ax = E((math.sqrt(5)-1)/2, 0)
print(f"generic (sqrt2,sqrt3): E1={g[0]:.4f} E1b={g[1]:.4f};  axis (golden,0): E1={ax[0]:.4f} E1b={ax[1]:.4f}")
from math import gcd
def ggcd(a, b):  # gcd in Z[i] of complex with integer parts
    while b != 0:
        qv = a / b; qv = complex(round(qv.real), round(qv.imag)); a, b = b, a - qv*b
    return a
res = {}
for u in range(1, R):
    if u*u > QMAX: break
    for v in range(0, u+1):            # q = u+iv with 0 <= v <= u: one per unit/conjugation class
        Nq = u*u + v*v
        if Nq > QMAX or Nq < 2: continue
        q = complex(u, v)
        # residues a mod q: a = s + i t reduced via the lattice qZ[i]; enumerate a box and reduce to fundamental domain
        seen = set(); vals = []
        for s in range(0, Nq):
            for t in range(0, Nq):
                # theta = a/q ; canonical representative of a mod q: frac of a/q
                th = complex(s, t)/q
                key = (round((th.real % 1)*Nq) % Nq, round((th.imag % 1)*Nq) % Nq)
                if key in seen: continue
                seen.add(key)
                if abs(ggcd(complex(s, t), q)) > 1.0001: continue
                # symmetry: S_n(theta) invariant under theta -> i theta, conj; skip duplicates cheaply via sorted key
                k2 = min((key[0], key[1]), ((-key[1]) % Nq, key[0]), ((-key[0]) % Nq, (-key[1]) % Nq), (key[1], (-key[0]) % Nq))
                if k2 != key: continue
                vals.append(E(th.real % 1, th.imag % 1))
            if len(seen) >= Nq: break
        if vals:
            a = np.array(vals); d = res.setdefault(Nq, [])
            d.append((a[:,0].max(), a[:,0].mean(), a[:,1].max(), a[:,1].mean(), len(a)))
print(" N(q)  #theta  maxE1  meanE1 | maxE1b meanE1b")
for Nq in sorted(res):
    d = np.array(res[Nq]); cnt = int(d[:,4].sum())
    print(f"{Nq:5d} {cnt:6d}  {d[:,0].max():.4f} {np.average(d[:,1], weights=d[:,4]):.4f} | {d[:,2].max():.4f} {np.average(d[:,3], weights=d[:,4]):.4f}", flush=True)
