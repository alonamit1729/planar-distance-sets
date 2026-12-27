#!/usr/bin/env python3
"""Finite check for the proposition on split primes at level q (Section 5.4 of the note).

For a split prime q and 2 <= m <= q - 2, a set Y of classes modulo q whose
differences meet an axis and exactly m of the q - 1 hyperbolas ab = c has
    |Y| <= min( A / (1 - B),  2 q^2 sqrt(q) / (q - 1 + 2 sqrt(q)) ),
    A = q - 1 + 2 m sqrt(q),   B = (q + m (q - 1 - 2 sqrt(q))) / q^2
(pair count with the Weil bound, and Hoffman's bound).  The proposition needs
this to be below theta * q * (1 + m).  The note proves it for q >= 83 and
theta >= 0.7; this program checks it for the split primes 19 <= q < QMAX
(default 20000) and prints the primes where it fails.

Usage: python3 split_level_q.py [THETA] [QMAX]
"""
import math, sys

def failures(q, theta):
    s = math.sqrt(q)
    hoff = 2 * q * q * s / (q - 1 + 2 * s)
    out = []
    for m in range(2, q - 1):
        A = q - 1 + 2 * m * s
        B = (q + m * (q - 1 - 2 * s)) / q ** 2
        if min(A / (1 - B), hoff) >= theta * q * (1 + m):
            out.append(m)
    return out

theta = float(sys.argv[1]) if len(sys.argv) > 1 else 0.7
qmax = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
primes = [p for p in range(19, qmax) if p % 3 == 1 and all(p % k for k in range(2, int(p ** .5) + 1))]
bad = {q: failures(q, theta) for q in primes}
print(f"theta = {theta}: split primes 19 <= q < {qmax}: {len(primes)}; "
      f"the bound fails for q in {[q for q in primes if bad[q]]}")
for q in primes[:8]:
    s = math.sqrt(q)
    worst = max((min((q - 1 + 2 * m * s) / (1 - (q + m * (q - 1 - 2 * s)) / q ** 2),
                     2 * q * q * s / (q - 1 + 2 * s)) / (q * (1 + m)), m) for m in range(2, q - 1))
    print(f"q = {q}: largest value of bound / (q (1 + m)) is {worst[0]:.4f} at m = {worst[1]}")
