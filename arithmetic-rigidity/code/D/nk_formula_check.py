#!/usr/bin/env python3
"""Check of the local-global formula (Theorem LG) by direct enumeration.
O = Z[i] or Z[omega], m an integer.  For a set B of classes mod m:
   act(B; X)  = #{n <= X : n = N(z) for some z with z mod m in B}                  (direct enumeration)
   pred(B; X) = #{n <= X a norm : B meets prod_p R_p(n)},  R_p(n) = {d mod p^k : n in N(d + p^k O_p)}  (local data only)
   mu(B)      = nu_m(types met by B)                                              (the limit of both / #norms)
Always act <= pred.  Theorem LG: (pred - act)/#norms -> 0 (like a negative power of log X), pred/#norms -> mu(B).
Usage: python3 nk_formula_check.py
"""
import sys, math, random
import numpy as np
from fractions import Fraction as Fr
from nk_local import Local, Glob
random.seed(11)

def factor(m):
    f = {}; d = 2
    while m > 1:
        while m % d == 0: f[d] = f.get(d, 0) + 1; m //= d
        d += 1
    return f

def run(ring, m, Xs, nB=6):
    fac = factor(m)
    locs = [Local(ring, p, k) for p, k in fac.items()]
    G = Glob(locs)
    form = (lambda a, b: a*a + b*b) if ring == 'Zi' else (lambda a, b: a*a + a*b + b*b)
    Xmax = max(Xs)
    r = int(math.isqrt(Xmax)) * (1 if ring == 'Zi' else 2) + 2
    a = np.arange(-r, r+1, dtype=np.int64)
    Aa, Bb = np.meshgrid(a, a, indexing='ij')
    Nn = form(Aa, Bb)
    ok = (Nn > 0) & (Nn <= Xmax)
    Aa, Bb, Nn = Aa[ok], Bb[ok], Nn[ok]
    # global class index of (a,b) in G.elts ordering
    gidx = np.zeros(len(Nn), dtype=np.int64)
    for L in locs:
        q = L.p**L.k
        gidx = gidx * L.n + ((Aa % q) * q + (Bb % q))      # L.elts index = a*q + b
    isnorm = np.zeros(Xmax+1, dtype=bool); isnorm[Nn] = True
    norms = np.nonzero(isnorm)[0]
    # atom index of each norm at each prime -> global atom index
    gatom = np.zeros(len(norms), dtype=np.int64)
    for L in locs:
        tab = np.full(L.p**L.K, -1, dtype=np.int64)
        for c, t in L.atom_of_class.items(): tab[c] = t
        at = tab[norms % (L.p**L.K)]
        at[norms % (L.p**(2*L.k)) == 0] = L.Zatom
        assert (at >= 0).all(), "a norm outside the local norm set?"
        gatom = gatom * L.natoms + at
    tm = G.tmask
    print(f"## {ring}, m = {m}: |O/m| = {G.n}, local factors {[(L.kind, L.p, L.k) for L in locs]}, product atoms {G.natoms}")
    # sets B
    n = G.n
    zero = G.index[tuple(L.index[(0, 0)] for L in locs)]
    Bs = []
    for j in range(nB):
        k = random.choice([1, 2, 3, max(1, n//8), max(1, n//3)])
        A = random.sample(range(n), k)
        Bs.append(("A-A, |A|=%d" % k, sorted({G.subtab[x][y] for x in A for y in A})))
    Bs.append(("B = {0}", [zero]))
    Bs.append(("B = one random class", [random.randrange(n)]))
    for name, B in Bs:
        inB = np.zeros(n, dtype=bool); inB[B] = True
        T = 0
        for d in B: T |= tm[d]
        mu = Fr(G.meas(T), G.den)
        Tarr = np.array([T >> t & 1 for t in range(G.natoms)], dtype=bool)
        predn = Tarr[gatom]                       # per norm: predicted representable by B
        rep = np.zeros(Xmax+1, dtype=bool); rep[Nn[inB[gidx]]] = True
        actn = rep[norms]
        assert not (actn & ~predn).any(), "a represented norm that the local data forbid: BUG"
        out = []
        for X in Xs:
            sel = norms <= X
            tot = int(sel.sum()); act = int(actn[sel].sum()); pred = int(predn[sel].sum())
            out.append(f"X=1e{round(math.log10(X))}: act/norms {act/tot:.4f} pred/norms {pred/tot:.4f} exc {(pred-act)/tot:.4f}")
        print(f"   {name:22s} mu = {str(mu):>10s} = {float(mu):.4f} | " + " | ".join(out))
    sys.stdout.flush()

if __name__ == '__main__':
    Xs = [10**4, 10**5, 10**6, 10**7]
    for ring, m in [('Zi', 5), ('Zi', 4), ('Zi', 3), ('Zi', 10), ('Zi', 25), ('Zi', 65), ('Zw', 7), ('Zw', 3), ('Zw', 2), ('Zw', 21), ('Zw', 91)]:
        run(ring, m, Xs if m < 60 else [10**4, 10**5, 10**6, 10**7])
