#!/usr/bin/env python3
"""(1) Theorem LG_CM(c): empirical distribution of the relative norms of a model set over the classes of O_F/p
    against nu (histogram of N on O/p^2 pushed to level 1 for non-split p, uniform for split p).
(2) Lemma E: proportion of pairs (s,s') of S with no P_j | s-s', against V(1 -+ ...), S in Z[i]."""
import sys, math, itertools, numpy as np
sys.path.insert(0, __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..", "R"))
from r_enum import norm_pair, enum
import pcm_zeta as pz
rng = np.random.default_rng(1)
print("# (1) norms of O cap W_{2R,2r} (R=18, r=12) by class mod p of O_F: total variation distance to nu, and the largest relative deviation over classes with nu > 0")
for m, p in ((12, 2), (12, 3), (12, 5), (12, 11), (12, 13), (5, 5), (5, 2), (5, 11)):
    U = enum(m, 36.0, 24.0); U = U[np.any(U != 0, axis=1)]
    a, b = norm_pair(m, U); key = np.unique(a.astype(np.int64) * (1 << 31) + b.astype(np.int64))
    a = key >> 31; b = key - (a << 31); a = np.where(b >= (1 << 30), a + 1, a); b = key - (a << 31)   # undo the packing (b may be negative)
    emp = np.bincount((a % p) * p + (b % p), minlength=p * p).astype(float); emp /= emp.sum()
    w2, typ = pz.nu_weights(m, p, 2, rng)
    q = p * p; ii = np.arange(q * q); A, B = ii // q, ii % q
    w1 = np.bincount((A % p) * p + (B % p), weights=w2, minlength=p * p)
    tv = 0.5 * np.abs(emp - w1).sum(); pos = w1 > 1e-12
    print(f"  Z[zeta_{m}], p = {p:>2} ({typ}): norms {len(key)}, classes with nu>0: {int(pos.sum())}/{p*p}, "
          f"mass on nu=0 classes {emp[~pos].sum():.5f}, TV = {tv:.4f}, max rel dev = {np.max(np.abs(emp[pos]/w1[pos]-1)):.3f}")
print("# (2) Lemma E in Z[i], disc radius 40: primes P_j = (a+bi), prop = share of pairs with no P_j | s-s'")
R = 40
pts = np.array([(x, y) for x in range(-R, R + 1) for y in range(-R, R + 1) if x * x + y * y <= R * R])
primes = [(2, 1), (3, 2), (4, 1), (5, 2), (6, 1)]        # norms 5, 13, 17, 29, 37
def cls(P, z):   # class of x+iy mod (a+bi): x + y*t mod q, t = -a/b... i = -a*b^-1 mod q
    a, b = P; q = a * a + b * b; t = (-a * pow(b, -1, q)) % q
    return (z[:, 0] + z[:, 1] * t) % q
def prop(S, Ps):
    c = np.stack([cls(P, S) for P in Ps], 1)
    ok = np.ones((len(S), len(S)), dtype=bool)
    for j in range(len(Ps)): ok &= c[:, j][:, None] != c[:, j][None, :]
    return ok.mean()
def bounds(S, Ps):
    qs = [P[0] ** 2 + P[1] ** 2 for P in Ps]; V = np.prod([1 - 1 / q for q in qs]); y = min(qs)
    c = np.zeros(len(S), dtype=np.int64)
    for P, q in zip(Ps, qs): c = c * q + cls(P, S)
    mx = np.bincount(np.unique(c, return_inverse=True)[1]).max()
    dinv = np.prod(qs) * mx / len(S)
    return V * (1 - (dinv - 1) / (y - 1)), V, V * (1 + (dinv - 1) / (y - 1) ** 2), dinv
tests = {"full disc": pts,
         "random density 0.2": pts[rng.random(len(pts)) < 0.2],
         "one class mod (2+i)": pts[cls((2, 1), pts) == 0],
         "two classes mod (2+i)": pts[cls((2, 1), pts) <= 1],
         "3 classes mod (3+2i) and 4 mod (4+i)": pts[(cls((3, 2), pts) <= 2) & (cls((4, 1), pts) <= 3)],
         "x even": pts[pts[:, 0] % 2 == 0]}
for Ps in (primes[:2], primes[1:4], primes[2:5]):
    for name, S in tests.items():
        lo, V, hi, dinv = bounds(S, Ps); pr = prop(S, Ps)
        print(f"  primes {[P[0]**2+P[1]**2 for P in Ps]}  {name:<38} |S|={len(S):>5} 1/delta_d={dinv:7.2f}  lower {lo:8.4f} <= prop {pr:.4f} <= upper {hi:.4f}   (V = {V:.4f})  {'OK' if lo - 1e-9 <= pr <= hi + 1e-9 else 'VIOLATION'}")
