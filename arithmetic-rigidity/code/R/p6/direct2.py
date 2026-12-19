"""Reviewer: LG mechanism test, any m (multi-word bitmasks).
usage: direct2.py d m X
C(n)  = exact set of classes mod m containing an element of norm n  (enumeration)
P(n)  = local prediction prod_p R_p(n)                               (mu.py atoms)
F(n)  = [fixed: only u_q, not its inverse, is available from the base point; first version wrongly added inverses] 'n has a split prime factor q (not dividing m) in every needed class', i.e.
        { eps * conj(pi_q)/pi_q mod m : q | n, eps in {conj(e)/e : e unit} } contains
        G0 = { conj(c)/c : c in (O/m)^* }.
Claims tested: C(n) subset P(n) always; C(n) = P(n) whenever F(n); share of non-F norms decays.
Also: a weaker sufficient condition F'(n): the u_q generate G0 as a group (reported for information).
"""
import sys
import numpy as np
from mu import Mu

d, m, X = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
M = Mu(d, m)
W = (m * m + 63) // 64
C = np.zeros((X + 1, W), dtype=np.uint64)
R = int(1.2 * X ** .5) + 2
bs = np.arange(-R, R + 1, dtype=np.int64)
rep = np.zeros((X + 1, 2), dtype=np.int64)
for a in range(-R, R + 1):
    n = a * a + bs * bs if d == 1 else a * a - a * bs + bs * bs
    ok = n <= X
    nn = n[ok]
    cls = (a % m) * m + (bs[ok] % m)
    np.bitwise_or.at(C, (nn, cls // 64), np.uint64(1) << (cls % 64).astype(np.uint64))
    rep[nn, 0] = a
    rep[nn, 1] = bs[ok]
isnorm = C.any(axis=1)
isnorm[0] = False
norms = np.nonzero(isnorm)[0]
sizes = [len(L.atoms) for L in M.loc]
pred = np.zeros((M.natoms, W), dtype=np.uint64)
for c in M.classes:
    mk = M.mask[c]
    ci = c[0] * m + c[1]
    for j in range(M.natoms):
        if mk >> j & 1:
            pred[j, ci // 64] |= np.uint64(1 << (ci % 64))
atom = np.zeros(len(norms), dtype=np.int64)
for L, s in zip(M.loc, sizes):
    p, e, pu = L.p, L.e, L.p ** L.e1
    k = np.zeros(len(norms), dtype=np.int64)
    u = norms.copy()
    for _ in range(2 * e):
        div = (u % p == 0) & (k == _)
        u = np.where(div, u // p, u)
        k = k + div
    idx = np.full(len(norms), L.idx['tail'], dtype=np.int64)
    lut = np.full((2 * e, pu), -1, dtype=np.int64)
    for a_, i in L.idx.items():
        if a_ != 'tail':
            lut[a_[0], a_[1]] = i
    nt = k < 2 * e
    idx[nt] = lut[k[nt], u[nt] % pu]
    assert (idx >= 0).all()
    atom = atom * s + idx
P = pred[atom]
Cn = C[norms]
assert not (Cn & ~P).any(), 'actual class set not inside local prediction!'
mism = (Cn != P).any(axis=1)

# arithmetic in O/m
def mul(x, y):
    if d == 1:
        return ((x[0] * y[0] - x[1] * y[1]) % m, (x[0] * y[1] + x[1] * y[0]) % m)
    # theta^2 = -1 - theta
    return ((x[0] * y[0] - x[1] * y[1]) % m, (x[0] * y[1] + x[1] * y[0] - x[1] * y[1]) % m)
def conj(x):
    return (x[0] % m, (-x[1]) % m) if d == 1 else ((x[0] - x[1]) % m, (-x[1]) % m)
def nrm(x):
    return (x[0] * x[0] + x[1] * x[1]) % m if d == 1 else (x[0] * x[0] - x[0] * x[1] + x[1] * x[1]) % m
from math import gcd
units_m = [c for c in M.classes if gcd(nrm(c), m) == 1]
inv = {}
for c in units_m:
    for c2 in units_m:
        if mul(c, c2) == (1, 0):
            inv[c] = c2
G0 = sorted({mul(conj(c), inv[c]) for c in units_m})
gunits = [(1, 0), (m - 1, 0), (0, 1), (0, m - 1)] if d == 1 else [(1, 0), (m - 1, 0), (0, 1), (0, m - 1), (1, 1), (m - 1, m - 1)]
eps = sorted({mul(conj(e), inv[e]) for e in gunits})
g0i = {g: i for i, g in enumerate(G0)}
assert len(G0) <= 64
print(f'd={d} m={m} X={X}: {len(norms)} norms; |(O/m)^*|={len(units_m)} |G0|={len(G0)} global units give {len(eps)} of them')
U = np.zeros(X + 1, dtype=np.uint64)
sieve = np.ones(X + 1, dtype=bool)
for q in range(2, X + 1):
    if sieve[q]:
        sieve[2 * q::q] = False
        split = (q % 4 == 1) if d == 1 else (q % 3 == 1)
        if split and m % q:
            pi = (int(rep[q, 0]) % m, int(rep[q, 1]) % m)
            u = mul(conj(pi), inv[pi])
            bits = 0
            for e_ in eps:
                bits |= 1 << g0i[mul(e_, u)]
            U[q::q] |= np.uint64(bits)
Un = U[norms]
full = np.uint64((1 << len(G0)) - 1)
F = Un == full
print('mismatches among norms satisfying F (must be 0):', int((mism & F).sum()), 'of', int(F.sum()))
cps = [10 ** k for k in range(3, 9) if 10 ** k <= X]
if X not in cps: cps.append(X)
for Y in cps:
    sel = norms <= Y
    print(f'  Y={Y:>9}: share with C!=P {mism[sel].mean():.4f}; share failing F {1 - F[sel].mean():.4f}')
