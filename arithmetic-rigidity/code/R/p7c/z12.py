#!/usr/bin/env python3
"""Reviewer, phase 7: independent test of LG_CM (a), (d) for K = Q(zeta_12), F = Q(sqrt 3), a = O_K, m = (p).

usage: z12.py p L R1 R2
 z = a0 + a1 z + a2 z^2 + a3 z^3 (z = zeta_12), |sigma_1 z| <= R1, |sigma_2 z| <= R2 (sigma_2: zeta -> zeta^5).
 N(z) = z * conj(z) = A + B sqrt3 in Z[sqrt 3], computed exactly in integers.
 Global: R(delta) = classes mod p of the z with N(z) = delta.  (All z with N(z) = delta lie in the polydisc
 as soon as delta is in the box, so R(delta) is complete for delta in the box.)
 Local: table of N(z) mod p^L over all z mod p^L -> set of classes mod p; exact for delta of small valuation
 (v_p(N_{F/Q} delta) <= L - 1 is used; see the journal for why this suffices).
"""
import sys, math, collections
import numpy as np
p, L, R1, R2 = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])

def normAB(a0, a1, a2, a3):
    # z*zbar with zbar: zeta -> zeta^-1 = zeta - zeta^3 ; zeta^-2 = 1 - zeta^2 ; zeta^-3 = -zeta^3
    # zbar = a0 + a1(z - z^3) + a2(1 - z^2) - a3 z^3 = (a0+a2) + a1 z - a2 z^2 - (a1+a3) z^3
    b0, b1, b2, b3 = a0 + a2, a1, -a2, -(a1 + a3)
    c = [0] * 7
    A_ = [a0, a1, a2, a3]; B_ = [b0, b1, b2, b3]
    for i in range(4):
        for j in range(4):
            c[i + j] = c[i + j] + A_[i] * B_[j]
    # reduce mod z^4 = z^2 - 1 : z^6 = -1, z^5 = z^3 - z, z^4 = z^2 - 1
    r0 = c[0] - c[4] - c[6]; r1 = c[1] - c[5]; r2 = c[2] + c[4]; r3 = c[3] + c[5]
    # result is real: r0 + r1 z + r2 z^2 + r3 z^3 with sqrt3 = 2z - z^3: so r2 = 0, r1 = -2 r3 ... A = r0, B = -r3
    return r0, r1, r2, r3

# self-test of the algebra
rng = np.random.default_rng(0)
t = rng.integers(-9, 10, size=(1000, 4))
r0, r1, r2, r3 = normAB(t[:, 0], t[:, 1], t[:, 2], t[:, 3])
assert np.all(r2 == 0) and np.all(r1 == -2 * r3)
zeta = np.exp(2j * np.pi / 12)
s1 = np.abs(t @ zeta ** np.arange(4)) ** 2
s2 = np.abs(t @ (zeta ** 5) ** np.arange(4)) ** 2
assert np.allclose(r0 - r3 * math.sqrt(3), s1) or np.allclose(r0 + r3 * math.sqrt(3), s1)
sgn = -1 if np.allclose(r0 - r3 * math.sqrt(3), s1) else 1   # N = r0 + sgn*r3*sqrt3
print(f"K=Q(zeta_12), m=({p}), local level {p}^{L}, polydisc {R1} x {R2};  N(z) = r0 + ({sgn})*r3*sqrt3")

# ---- global enumeration
Bd = int(1.16 * max(R1, R2)) + 2
g = np.arange(-Bd, Bd + 1)
pw1 = zeta ** np.arange(4); pw2 = (zeta ** 5) ** np.arange(4)
keys = []; clss = []
npts = 0
for a0 in g:
    a1, a2, a3 = np.meshgrid(g, g, g, indexing="ij")
    a1 = a1.ravel(); a2 = a2.ravel(); a3 = a3.ravel()
    z1 = a0 + a1 * pw1[1] + a2 * pw1[2] + a3 * pw1[3]
    z2 = a0 + a1 * pw2[1] + a2 * pw2[2] + a3 * pw2[3]
    ok = (np.abs(z1) <= R1 + 1e-9) & (np.abs(z2) <= R2 + 1e-9)
    a1 = a1[ok]; a2 = a2[ok]; a3 = a3[ok]
    a0v = np.full(len(a1), a0)
    r0, _, _, r3 = normAB(a0v, a1, a2, a3)
    keys.append(r0.astype(np.int64) * 100003 + sgn * r3.astype(np.int64))
    clss.append(((a0v % p) * p + a1 % p) * p * p + (a2 % p) * p + a3 % p)
    npts += len(a1)
keys = np.concatenate(keys); clss = np.concatenate(clss)
# check the bound was large enough: max |a_i| used
print(f"points in the polydisc: {npts}")
nz = keys != 0
keys = keys[nz]; clss = clss[nz]
ncl = p ** 4
uk, inv = np.unique(keys, return_inverse=True)
print(f"distinct nonzero relative norms: {len(uk)}")
glob = np.zeros((len(uk), ncl), dtype=bool)
glob[inv, clss] = True
A = np.round(uk / 100003).astype(np.int64); B = uk - A * 100003

# ---- local table
q = p ** L
gq = np.arange(q)
loc = {}   # (A mod q, B mod q) -> boolean vector of classes
tab = np.zeros((q * q, ncl), dtype=bool)
for a0 in range(q):
    a1, a2, a3 = np.meshgrid(gq, gq, gq, indexing="ij")
    a1 = a1.ravel(); a2 = a2.ravel(); a3 = a3.ravel()
    a0v = np.full(len(a1), a0)
    r0, _, _, r3 = normAB(a0v, a1, a2, a3)
    k = (r0 % q) * q + (sgn * r3) % q
    c = ((a0v % p) * p + a1 % p) * p * p + (a2 % p) * p + a3 % p
    tab[k, c] = True
# valuation filter: N_{F/Q}(delta) = A^2 - 3B^2
NF = A * A - 3 * B * B
def vp(n):
    n = abs(int(n)); e = 0
    if n == 0: return 99
    while n % p == 0: n //= p; e += 1
    return e
val = np.array([vp(n) for n in NF])
keep = val <= L - 1
lk = (A % q) * q + (B % q)
locm = tab[lk]
viol = np.count_nonzero((glob & ~locm).any(axis=1) & keep)
eq = np.count_nonzero((glob == locm).all(axis=1) & keep)
print(f"kept (v_p(N_F/Q delta) <= {L-1}): {np.count_nonzero(keep)} of {len(uk)}")
print(f"(a) inclusion violations: {viol};  equality R = R_loc: {eq} = {eq/np.count_nonzero(keep):.4f}")
# valuation distribution against d_e
cnt = collections.Counter(val.tolist())
print("(c) distribution of v_p(N_{F/Q} delta) among the norms: " + " ".join(f"{e}:{cnt[e]/len(uk):.4f}" for e in sorted(cnt) if e < 6))
# ---- (d) and nu: nu-weight of residue classes mod p^L = push-forward if nonsplit, Haar if split (independent check: both printed)
push = np.zeros(q * q)
# push-forward of Haar on O/p^L under N: recompute counts
for a0 in range(q):
    a1, a2, a3 = np.meshgrid(gq, gq, gq, indexing="ij")
    a1 = a1.ravel(); a2 = a2.ravel(); a3 = a3.ravel()
    r0, _, _, r3 = normAB(np.full(len(a1), a0), a1, a2, a3)
    push += np.bincount((r0 % q) * q + (sgn * r3) % q, minlength=q * q)
push /= push.sum()
isnorm = tab.any(axis=1)
haar = isnorm / isnorm.sum()          # Haar restricted to the residue classes that contain local norms, normalised
print(f"residue classes mod p^L containing norms: {isnorm.sum()} of {q*q};  TV(push-forward, normalised Haar on norm classes) = {0.5*np.abs(push-haar).sum():.4f}")
emp = np.bincount(lk, minlength=q * q) / len(uk)
print(f"empirical distribution of global norms mod p^L: TV to normalised Haar {0.5*np.abs(emp-haar).sum():.4f}, TV to push-forward {0.5*np.abs(emp-push).sum():.4f}")
def idx(v): return ((v[0] % p) * p + v[1] % p) * p * p + (v[2] % p) * p + v[3] % p
def diffset(Aset):
    out = set()
    for x in Aset:
        for y in Aset:
            out.add(idx([x[i] - y[i] for i in range(4)]))
    return sorted(out)
tests = {"{0}": [(0, 0, 0, 0)], "{0,1}": [(0, 0, 0, 0), (1, 0, 0, 0)], "{0,1,zeta}": [(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0)],
         "O_F+pO": [((a_ ) % p, (2 * b_) % p, 0, (-b_) % p) for a_ in range(p) for b_ in range(p)]}
print("(d) A | kappa | act (share of norms with R meeting A-A) | pred (R_loc) | mu via normalised Haar | mu via push-forward")
for nm, Aset in tests.items():
    Bs = diffset(set(Aset))
    act = glob[:, Bs].any(axis=1).mean()
    prd = locm[:, Bs].any(axis=1).mean()
    hit = tab[:, Bs].any(axis=1)
    print(f"   {nm:10s} {len(set(Aset))/ncl:.5f}  {act:.4f}  {prd:.4f}  {haar[hit].sum():.4f}  {push[hit].sum():.4f}")
