"""Reviewer: direct enumeration test of LG and of mu_m = density of represented norms.
usage: direct.py d m X seed
For every n <= X computes the exact set C(n) of classes mod m containing an element of norm n
(bitmask, m^2 <= 64), compares with the local prediction P(n) = {c : atom(n) in T(c)}.
Then for several B = A - A compares
   direct(X)  = #{n<=X norm: C(n) meets B} / #{norms <= X}
   local(X)   = #{n<=X norm: P(n) meets B} / #{norms <= X}
   mu_m(B)    (exact rational)
"""
import sys, random
import numpy as np
from mu import Mu, norm, vp

d, m, X, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
M = Mu(d, m)
assert m * m <= 64
C = np.zeros(X + 1, dtype=np.uint64)
R = int(1.2 * X ** .5) + 2
bs = np.arange(-R, R + 1, dtype=np.int64)
for a in range(-R, R + 1):
    n = a * a + bs * bs if d == 1 else a * a - a * bs + bs * bs
    ok = n <= X
    nn = n[ok]
    cls = (a % m) * m + (bs[ok] % m)
    np.bitwise_or.at(C, nn, np.uint64(1) << cls.astype(np.uint64))
isnorm = C != 0
isnorm[0] = False
C[0] = 0
norms = np.nonzero(isnorm)[0]
print(f'd={d} m={m} X={X}: {len(norms)} norms')

# predicted class set per product-atom
sizes = [len(L.atoms) for L in M.loc]
pred_of_atom = np.zeros(M.natoms, dtype=np.uint64)
for ci, c in enumerate(M.classes):
    mk = M.mask[c]
    for j in range(M.natoms):
        if mk >> j & 1:
            pred_of_atom[j] |= np.uint64(1 << (c[0] * m + c[1]))
# atom index of each norm
atom = np.zeros(len(norms), dtype=np.int64)
for L, s in zip(M.loc, sizes):
    p, e, pu = L.p, L.e, L.p ** L.e1
    k = np.zeros(len(norms), dtype=np.int64)
    u = norms.copy()
    for _ in range(2 * e):
        div = (u % p == 0) & (k == _)
        u = np.where(div, u // p, u)
        k = k + div
    tail = k >= 2 * e
    idx = np.full(len(norms), L.idx['tail'], dtype=np.int64)
    lut = np.full((2 * e, pu), -1, dtype=np.int64)
    for a_, i in L.idx.items():
        if a_ != 'tail':
            lut[a_[0], a_[1]] = i
    nt = ~tail
    idx[nt] = lut[k[nt], u[nt] % pu]
    assert (idx >= 0).all(), 'a norm fell in an inadmissible atom'
    atom = atom * s + idx
P = pred_of_atom[atom]
Cn = C[norms]
assert ((Cn & ~P) == 0).all(), 'actual class set not inside local prediction!'
mism = Cn != P
# number of distinct split primes not dividing m dividing n
om = np.zeros(X + 1, dtype=np.int16)
sieve = np.ones(X + 1, dtype=bool)
for q in range(2, X + 1):
    if sieve[q]:
        sieve[2 * q::q] = False
        split = (q % 4 == 1) if d == 1 else (q % 3 == 1)
        if split and m % q:
            om[q::q] += 1
omn = om[norms]
cps = [10 ** k for k in range(3, 9) if 10 ** k <= X]
if X not in cps:
    cps.append(X)
print('LG: fraction of norms n<=Y with C(n) != prod_p R_p(n)   [always C(n) subset of prediction: verified]')
for Y in cps:
    sel = norms <= Y
    print(f'  Y={Y:>9}: all {mism[sel].mean():.4f}', end='')
    for t in (2, 4, 6, 8):
        s2 = sel & (omn >= t)
        if s2.sum():
            print(f' | omega_split>={t}: {mism[s2].mean():.4f} (share {s2.sum()/sel.sum():.3f})', end='')
    print()
# atom frequencies vs weights
print('atom frequencies among norms<=X vs nu weights (max abs diff):', end=' ')
freq = np.bincount(atom, minlength=M.natoms) / len(norms)
print(max(abs(freq[j] - float(M.w[j])) for j in range(M.natoms)))

rng = random.Random(seed)
n2 = m * m
tests = []
tests.append(('{0}', [(0, 0)]))
tests.append(('Z x mZ', [(x, 0) for x in range(m)]))
tests.append(('{0,1}', [(0, 0), (1, 0)]))
tests.append(('{0,1,theta}', [(0, 0), (1, 0), (0, 1)]))
for k in (2, 3, 4, 6, max(2, n2 // 3)):
    tests.append((f'random|A|={k}', rng.sample(M.classes, k)))
for name, A in tests:
    B = M.diff(A)
    bm = np.uint64(sum(1 << (c[0] * m + c[1]) for c in B))
    hitC = (Cn & bm) != 0
    hitP = (P & bm) != 0
    muB = M.mu(B)
    print(f'A={name} {sorted(A) if len(A) <= 6 else ""} |A|/N={len(A)/n2:.4f} |A-A|={len(B)} mu(A-A)={float(muB):.5f} ({muB})')
    for Y in cps:
        sel = norms <= Y
        print(f'     Y={Y:>9}: direct {hitC[sel].mean():.5f}  local-pred {hitP[sel].mean():.5f}')
