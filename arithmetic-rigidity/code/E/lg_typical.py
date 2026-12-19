#!/usr/bin/env python3
"""Theorem LG_CM(a), mechanism: share of norms n with R(n) = Rloc(n), by the number J of distinct split primes
q (q not dividing m*disc) dividing n.  Usage: python3 lg_typical.py b c m X"""
import sys, numpy as np
import lg_quadratic as lq
b, c, m, X = (int(v) for v in sys.argv[1:5])
disc = b*b - 4*c
fm = lq.factor(m)
mask = lq.global_masks(b, c, m, X)
Lp = {}
for p in fm:
    L = fm[p]
    while p ** (L + 1) <= 1100: L += 1
    Lp[p] = L
n = np.arange(X + 1, dtype=np.int64)
pred = np.full(X + 1, np.uint64((1 << (m*m)) - 1), dtype=np.uint64)
deep = np.zeros(X + 1, dtype=bool); deep[0] = True
for p in fm:
    pk = p ** fm[p]; tab = lq.local_table(b, c, p, fm[p], Lp[p])
    e = []
    for d in range(pk*pk):
        dx, dy = divmod(d, pk); bits = 0
        for xx in range(dx, m, pk):
            for yy in range(dy, m, pk): bits |= 1 << (xx*m + yy)
        e.append(bits)
    out = np.zeros(len(tab), dtype=np.uint64)
    for i, v in enumerate(tab):
        v = int(v); bits = 0; d = 0
        while v:
            if v & 1: bits |= e[d]
            v >>= 1; d += 1
        out[i] = bits
    pred &= out[n % (p ** Lp[p])]
    deep |= (n % (p ** (Lp[p] - 2 - (2 if p == 2 else 0)))) == 0
# J(n) = number of distinct split primes q, q coprime to m*disc
sieve = np.ones(X + 1, dtype=bool); J = np.zeros(X + 1, dtype=np.int8)
for q in range(2, X + 1):
    if sieve[q]:
        sieve[q*q::q] = False
        if (m * disc) % q == 0: continue
        if q == 2: split = (disc % 8 == 1)
        else: split = pow(disc % q, (q - 1)//2, q) == 1
        if split: J[q::q] += 1
good = (mask != 0) & ~deep
eq = good & (mask == pred)
print(f"# form x^2+{b}xy+{c}y^2, m = {m}, X = {X}: J = number of distinct split primes of n prime to m*disc")
print("# J  norms  share complete")
for j in range(0, 9):
    g = good & (J == j)
    if g.sum(): print(f"  {j}  {int(g.sum()):>8}  {eq[g].mean():.4f}")
