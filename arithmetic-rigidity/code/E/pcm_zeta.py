#!/usr/bin/env python3
"""Investigator E, Task 1(b): Theorem P_CM on model sets of Q(zeta_12) (and Q(zeta_5), ramified type).

M = {z in Z[zeta] : |z| <= R, |sigma z| <= r};  S = {z in M : z mod p in A},  A a set of classes of O/pO = (Z/p)^4.
Box count  D_box(S) = #{N(d) : d in O, 0 < |d| <= 2R, |sigma d| <= 2r, d mod p in A - A}   (N = relative norm to F)
(this is D(S) up to the boundary deficit of C-phase4 section 4.1; exact D(S) is computed for small sets as a check).
Reference: D_box of the full model set with the same number of points: radii scaled by kappa^(1/4), kappa = |A|/p^4.
Prediction (Theorem P_CM): D_box(S)/D_box(reference) -> mu_p(A - A)/kappa >= 1, mu = nu(N(preimage of A - A)).
mu is computed at level p^L by lifting: classes of N(d + p x) mod p^L, weighted by nu (see nu_weights; a class
= 0 mod p^L at a prime is treated as one atom, which is exact for the sets T(d) that contain it entirely)).

Usage: python3 pcm_zeta.py m p R r [seed]       (m = 12 or 5)
"""
import sys, math, random, itertools
import numpy as np
sys.path.insert(0, __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..", "R"))
from r_enum import setup, norm_pair, enum, exact_D

def mulmat(m, g):
    """matrix of multiplication by g (coordinates in basis 1, z, z^2, z^3)."""
    def red(v):   # reduce polynomial of degree <= 6 modulo the cyclotomic polynomial
        v = list(v) + [0] * (7 - len(v))
        for k in range(6, 3, -1):
            c = v[k]
            if c:
                v[k] = 0
                if m == 12:   # z^4 = z^2 - 1
                    v[k - 2] += c; v[k - 4] -= c
                else:         # z^4 = -1 - z - z^2 - z^3
                    for j in range(1, 5): v[k - j] -= c
        return v[:4]
    cols = []
    for k in range(4):
        v = [0] * 7
        for j in range(4): v[j + k] += g[j]
        cols.append(red(v))
    return np.array(cols, dtype=np.int64).T

def conj_vec(m, v):
    # zeta -> zeta^-1.  m=12: z^-1 = z - z^3, z^-2 = 1 - z^2, z^-3 = -z^3.  m=5: z^-1 = z^4 = -1-z-z^2-z^3, z^-2 = z^3, z^-3 = z^2
    a, b, c, d = v
    if m == 12: return np.array([a + c, b, -c, -b - d])
    return np.array([a - b, -b, d - b, c - b])

def idx(V, p):
    V = np.asarray(V) % p
    return ((V[..., 0] * p + V[..., 1]) * p + V[..., 2]) * p + V[..., 3]

def unidx(i, p):
    out = []
    for _ in range(4): out.append(i % p); i //= p
    return tuple(out[::-1])

def all_classes(p):
    g = np.arange(p)
    return np.stack(np.meshgrid(g, g, g, g, indexing="ij"), -1).reshape(-1, 4)

def norm_classes(m, V, q):
    a, b = norm_pair(m, V)
    return (a % q) * q + (b % q)

def lifts(p, L, rng, cap=3_000_000):
    q = p ** (L - 1)
    if q ** 4 <= cap:
        g = np.arange(q)
        return np.stack(np.meshgrid(g, g, g, g, indexing="ij"), -1).reshape(-1, 4)
    return rng.integers(0, q, size=(cap, 4))

def nu_weights(m, p, L, rng, cap=300_000_000):
    """nu on the classes of O_F/p^L (index a*q+b).  If complex conjugation lies in the decomposition group of p
    (every prime of F above p is inert or ramified in K) then N_*(Haar) = nu (D-phase5 Lemma 1.1): histogram of N(x),
    x in O/p^L (exact enumeration if p^(4L) <= cap, else 4e7 random x).  Otherwise every prime above p splits in K/F
    (K/Q is abelian) and nu = Haar: uniform on all classes."""
    q = p ** L
    nonsplit = (m % p == 0) or any(pow(p, k, m) == m - 1 for k in range(1, m))
    if not nonsplit:
        return np.full(q * q, 1.0 / (q * q)), "split"
    w = np.zeros(q * q)
    g = np.arange(q)
    if q ** 4 <= cap:
        blk = np.stack(np.meshgrid(g, g, g, indexing="ij"), -1).reshape(-1, 3)
        for a in range(q):
            V = np.concatenate([np.full((len(blk), 1), a), blk], axis=1)
            w += np.bincount(norm_classes(m, V, q), minlength=q * q)
    else:
        for _ in range(20):
            V = rng.integers(0, q, size=(2_000_000, 4))
            w += np.bincount(norm_classes(m, V, q), minlength=q * q)
    return w / w.sum(), "nonsplit"

def main():
    m, p = int(sys.argv[1]), int(sys.argv[2]); R, r = float(sys.argv[3]), float(sys.argv[4])
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    rng = np.random.default_rng(seed); random.seed(seed)
    L = 2
    while p ** (4 * L) <= 3_000_000: L += 1          # lifting level (exact enumeration of x mod p^(L-1))
    q = p ** L
    phys, intl = setup(m)
    U = enum(m, 2 * R, 2 * r)
    U = U[np.any(U != 0, axis=1)]
    a, b = norm_pair(m, U); key = a.astype(np.int64) * (1 << 31) + b.astype(np.int64)
    zp = np.abs(U @ phys); zi = np.abs(U @ intl)
    ucl = idx(U, p)
    Mfull = enum(m, R, r); n_full = len(Mfull)
    D_full = len(np.unique(key))
    print(f"# Z[zeta_{m}], modulus p = {p}, window R = {R}, r = {r}: |M| = {n_full}, |O cap 2W| = {len(U)}, D_box(M) = {D_full}, "
          f"D_box sqrt(log n)/n = {D_full*math.sqrt(math.log(n_full))/n_full:.4f}; lifting level p^{L}", flush=True)
    wnu, typ = nu_weights(m, p, L, rng)
    print(f"# type of p in K/F: {typ}", flush=True)
    X = lifts(p, L, rng)
    def T_of(d):
        acc = np.zeros(q * q, dtype=bool)
        V = np.asarray(d)[None, :] + p * X
        acc[norm_classes(m, V, q)] = True
        return acc
    cache = {}
    def mu_of(B):
        acc = np.zeros(q * q, dtype=bool)
        for d in B:
            if d not in cache: cache[d] = np.flatnonzero(T_of(d))
            acc[cache[d]] = True
        return float(wnu[acc].sum())
    def Dbox(B, scale=1.0, k=key):
        look = np.zeros(p ** 4, dtype=bool); look[[idx(np.array(d), p) for d in B]] = True
        sel = look[ucl]
        return len(np.unique(k[sel]))
    def Dref(kappa):
        s = kappa ** 0.25
        sel = (zp <= 2 * R * s + 1e-9) & (zi <= 2 * r * s + 1e-9)
        return len(np.unique(key[sel])), int(round(kappa * n_full))
    def diffset(A):
        A = [np.array(x) for x in A]
        return {tuple(int(t) for t in (x - y) % p) for x in A for y in A}
    cls = all_classes(p)
    tests = []
    tests.append(("one class (ideal pO)", [(0, 0, 0, 0)]))
    tests.append(("{0,1}", [(0, 0, 0, 0), (1, 0, 0, 0)]))
    tests.append(("{0,1,zeta}", [(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0)]))
    # prime ideals of O above p: (p, g(zeta)) for the irreducible factors g of the cyclotomic polynomial mod p
    import sympy
    x = sympy.symbols("x")
    cyc = sympy.cyclotomic_poly(m, x)
    facs = [f for f, e in sympy.factor_list(cyc, x, modulus=p)[1]]
    ideals = []
    for f in facs:
        co = [int(c) % p for c in sympy.Poly(f, x).all_coeffs()[::-1]]
        co = co + [0] * (5 - len(co))
        if len(co) > 4 and co[4] % p: continue       # p inert: the only prime is pO
        Mg = mulmat(m, co[:4]) % p
        A = {tuple(int(t) for t in (Mg @ v) % p) for v in cls}
        ideals.append((str(f), A))
    for nm, A in ideals[:2]:
        tests.append((f"prime ideal (p, {nm}) [{len(A)} classes]", sorted(A)))
    if len(ideals) >= 2:
        # union of an ideal and its complex conjugate, and of two different ideals
        A0 = ideals[0][1]; A0c = {tuple(int(t) % p for t in conj_vec(m, np.array(v))) for v in A0}
        tests.append(("P union conj(P)" if A0c != A0 else "P (= conj P)", sorted(A0 | A0c)))
        tests.append(("P1 union P2", sorted(ideals[0][1] | ideals[1][1])))
        if len(ideals) >= 4:
            P12 = ideals[0][1] & ideals[1][1]
            tests.append((f"P1 cap P2 [{len(P12)}]", sorted(P12)))
    # subring O_F + pO (real subfield): classes of a + b(zeta + zeta^-1)
    t1 = np.array([0, 2, 0, -1]) if m == 12 else np.array([-1, 0, -1, -1])
    tests.append(("O_F + pO (subfield lattice)", sorted({tuple(int(t) for t in (a_ * np.array([1, 0, 0, 0]) + b_ * t1) % p)
                                                        for a_ in range(p) for b_ in range(p)})))
    for k in (2, 3, 5):
        tests.append((f"random {k} classes", [tuple(int(t) for t in rng.integers(0, p, 4)) for _ in range(k)]))
    print("# set A | |A| | kappa | mu(A-A) | limit mu/kappa | n_S | D_box(S) | D_ref | ratio D_box(S)/D_ref | D_box(S) sqrt(log n_S)/n_S | exact D(S) if small")
    for name, A in tests:
        A = list(dict.fromkeys(A)); B = diffset(A)
        kappa = len(A) / p ** 4
        if len(B) > 30000: mu = float("nan")
        else: mu = mu_of(B)
        DS = Dbox(B); Dr, nS = Dref(kappa)
        look = np.zeros(p ** 4, dtype=bool); look[[idx(np.array(d), p) for d in A]] = True
        SV = Mfull[look[idx(Mfull, p)]]
        De = exact_D(m, SV) if 2 <= len(SV) <= 6000 else -1
        nS2 = len(SV)
        print(f"  {name:<40} | {len(A):>5} | {kappa:.5f} | {mu:.5f} | {mu/kappa:8.3f} | {nS2:>7} | {DS:>7} | {Dr:>7} | "
              f"{DS/max(Dr,1):7.3f} | {DS*math.sqrt(math.log(max(nS2,2)))/max(nS2,1):7.3f} | {De if De>=0 else '-'}", flush=True)

if __name__ == "__main__":
    main()
