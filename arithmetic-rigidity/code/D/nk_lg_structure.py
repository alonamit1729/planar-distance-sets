#!/usr/bin/env python3
"""Direct check of the local-global statement behind Theorem LG, in the 'typical' regime.
O = Z[i] or Z[omega], m an integer.  For n = n_m * q_1 ... q_J (q_j the first J split primes not dividing m, n_m a
norm supported on the primes of m) compute
   R_act(n)  = {z mod m : z in O, N(z) = n}           (all elements of norm n, from the factorisation)
   R_pred(n) = prod_{p | m} {d mod p^k : n in N(d + p^k O_p)}   (local data, brute-force lifting)
Theorem LG says R_act(n) = R_pred(n) as soon as the classes of qbar_j/q_j generate enough; we print the
least J for which equality holds (and check R_act is always inside R_pred).
"""
import sys, itertools, math
from nk_local import Local, Glob

def factor(m):
    f = {}; d = 2
    while m > 1:
        while m % d == 0: f[d] = f.get(d, 0) + 1; m //= d
        d += 1
    return f
def isprime(n):
    return n > 1 and all(n % d for d in range(2, int(n**0.5)+1))

class Ring:
    def __init__(s, name):
        s.name = name
        s.units = [(1, 0), (0, 1), (-1, 0), (0, -1)] if name == 'Zi' else [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    def N(s, z):
        a, b = z
        return a*a + b*b if s.name == 'Zi' else a*a + a*b + b*b
    def mul(s, z, w, m):
        a, b = z; c, d = w
        if s.name == 'Zi': return ((a*c - b*d) % m, (a*d + b*c) % m)
        return ((a*c - b*d) % m, (a*d + b*c + b*d) % m)        # w^2 = -1 + w ... using omega = e^{i pi/3}: omega^2 = omega - 1
    def conj(s, z):
        a, b = z
        return (a, -b) if s.name == 'Zi' else (a + b, -b)
    def elts_of_norm(s, n):
        r = int(math.isqrt(n)) * 2 + 2
        return [(a, b) for a in range(-r, r+1) for b in range(-r, r+1) if s.N((a, b)) == n]

def run(ringname, m, nm_list, Jmax=40):
    R = Ring(ringname)
    assert R.N((1, 1)) == (2 if ringname == 'Zi' else 3)
    fac = factor(m)
    locs = [Local(ringname, p, k) for p, k in fac.items()]
    # split primes not dividing m, with one prime element each
    qs = []
    p = 2
    while len(qs) < Jmax:
        p += 1
        if not isprime(p) or m % p == 0: continue
        if (ringname == 'Zi' and p % 4 == 1) or (ringname == 'Zw' and p % 3 == 1):
            qs.append((p, R.elts_of_norm(p)[0]))
    for nm in nm_list:
        base = R.elts_of_norm(nm)
        if not base: continue
        cur = {(a % m, b % m) for (a, b) in base}
        n = nm
        okJ = None
        for J, (q, pi) in enumerate(qs, 1):
            n *= q
            pib = R.conj(pi)
            cur = {R.mul(z, pi, m) for z in cur} | {R.mul(z, pib, m) for z in cur}
            # predicted
            pred_sets = []
            for L in locs:
                at = L.atom(n)
                qq = L.p**L.k
                pred_sets.append({L.elts[i] for i in range(L.n) if L.mask[i] >> at & 1})
            # compare by CRT: z mod m is in R_pred iff each reduction is in the local set
            npred = 1
            for sset in pred_sets: npred *= len(sset)
            inside = all(all((a % (L.p**L.k), b % (L.p**L.k)) in sset for L, sset in zip(locs, pred_sets)) for (a, b) in cur)
            assert inside, "R_act not inside R_pred: BUG"
            if len(cur) == npred:
                okJ = J; break
        print(f"  {ringname} m={m:3d} n_m={nm:4d}: |R_pred| = {npred:5d}; R_act = R_pred from J = {okJ} split prime factors on"
              + ("" if okJ else f" (not reached with J <= {Jmax}: |R_act| = {len(cur)})"))

if __name__ == '__main__':
    run('Zi', 5, [1, 5, 25, 125]); run('Zi', 4, [1, 2, 4, 8, 16, 32]); run('Zi', 10, [1, 2, 5, 10, 50, 100])
    run('Zi', 25, [1, 5, 25, 125, 625]); run('Zi', 65, [1, 5, 13, 65, 325, 4225]); run('Zi', 9, [1, 9, 81]); run('Zi', 8, [1, 2, 4, 8, 16, 64])
    run('Zw', 7, [1, 7, 49]); run('Zw', 3, [1, 3, 9, 27]); run('Zw', 9, [1, 3, 9, 27, 81]); run('Zw', 21, [1, 3, 7, 21, 147]); run('Zw', 91, [1, 7, 13, 91]); run('Zw', 4, [1, 4, 16])
