"""Reviewer's independent implementation of the 'norm type' measure mu_m.

Field: d=1 -> Z[i] (N = a^2+b^2), d=2 -> Z[sqrt(-2)] (N = a^2+2b^2), d=3 -> Z[omega] (N = a^2-ab+b^2).
Elements of O are pairs (a,b) = a + b*theta.

Local model at p^e || m.  Atoms of N(O_p):
    (k,u): v_p(n)=k < 2e and n/p^k = u mod p^e'   (e' = e, or e+2 if p=2)
    tail : v_p(n) >= 2e
T(x) = N(x + p^e O_p) is computed by enumerating t mod p^(e+e') (this gives
N(x+p^e t) mod p^(2e+e') exactly, so the list of atoms MET by T(x) is exact).
That T(x) is a UNION of atoms (saturation) is a hand claim, checked
separately in check_saturation() at one more digit of precision.
nu_p(atom) = Haar(atom)/Haar(N(O_p)).
"""
from fractions import Fraction
from itertools import product
import sys


def norm(d, a, b):
    if d == 1:
        return a * a + b * b
    if d == 2:
        return a * a + 2 * b * b   # Z[sqrt(-2)]
    return a * a - a * b + b * b


def factor(m):
    f = {}
    p = 2
    while p * p <= m:
        while m % p == 0:
            f[p] = f.get(p, 0) + 1
            m //= p
        p += 1
    if m > 1:
        f[m] = f.get(m, 0) + 1
    return f


def vp(n, p, cap):
    k = 0
    while k < cap and n % p == 0:
        n //= p
        k += 1
    return k


class Local:
    def __init__(self, d, p, e, extra=0):
        self.d, self.p, self.e = d, p, e
        self.e1 = e + (2 if p == 2 else 0) + extra
        q = p ** e
        P = p ** (e + self.e1)
        M = p ** (2 * e + self.e1)
        pu = p ** self.e1
        import numpy as np
        T = {}
        ar = np.arange(P, dtype=np.int64)
        for x in product(range(q), repeat=2):
            a = (x[0] + q * ar)[:, None]
            b = (x[1] + q * ar)[None, :]
            n = norm(d, a, b)
            vals = np.unique(n % M)
            s = set()
            for n in vals.tolist():
                k = vp(n, p, 2 * e) if n else 2 * e
                if k >= 2 * e:
                    s.add('tail')
                else:
                    s.add((k, (n // p ** k) % pu))
            T[x] = s
        self.T = T
        atoms = sorted(a for a in set().union(*T.values()) if a != 'tail')
        self.atoms = atoms + ['tail']
        phi = pu - pu // p
        haar = {a: Fraction(1, p ** a[0]) * Fraction(p - 1, p) / phi for a in atoms}
        tot = sum(haar.values()) / (1 - Fraction(1, p ** (2 * e)))  # Haar(N(O_p))
        self.haarN = tot
        self.w = {a: haar[a] / tot for a in atoms}
        self.w['tail'] = Fraction(1, p ** (2 * e))
        assert sum(self.w.values()) == 1
        self.idx = {a: i for i, a in enumerate(self.atoms)}


class Mu:
    def __init__(self, d, m):
        self.d, self.m = d, m
        self.f = factor(m)
        self.loc = [Local(d, p, e) for p, e in sorted(self.f.items())]
        sizes = [len(L.atoms) for L in self.loc]
        self.natoms = 1
        for s in sizes:
            self.natoms *= s
        # product atom weights
        self.w = []
        for tup in product(*[range(s) for s in sizes]):
            w = Fraction(1)
            for L, i in zip(self.loc, tup):
                w *= L.w[L.atoms[i]]
            self.w.append(w)
        self.classes = list(product(range(m), repeat=2))
        self.cidx = {c: i for i, c in enumerate(self.classes)}
        self.mask = {}
        for c in self.classes:
            sets = []
            for L in self.loc:
                q = L.p ** L.e
                sets.append([L.idx[a] for a in L.T[(c[0] % q, c[1] % q)]])
            mk = 0
            for tup in product(*sets):
                j = 0
                for s, i in zip(sizes, tup):
                    j = j * s + i
                mk |= 1 << j
            self.mask[c] = mk
        self._cache = {}

    def meas_mask(self, mk):
        r = self._cache.get(mk)
        if r is None:
            r = sum(self.w[j] for j in range(self.natoms) if mk >> j & 1)
            self._cache[mk] = r
        return r

    def mu(self, B):
        mk = 0
        for c in B:
            mk |= self.mask[c]
        return self.meas_mask(mk)

    def diff(self, A, Bset=None):
        m = self.m
        Bset = A if Bset is None else Bset
        return {((a[0] - b[0]) % m, (a[1] - b[1]) % m) for a in A for b in Bset}


def check_saturation(d, p, e):
    """T(x) computed with atoms one digit finer must be unions of coarse atoms
    (all-or-nothing), using the admissible fine atoms as universe."""
    L0 = Local(d, p, e)
    L1 = Local(d, p, e, extra=1)
    pu = p ** L0.e1
    fine_by_coarse = {}
    for a in L1.atoms:
        c = a if a == 'tail' else (a[0], a[1] % pu)
        fine_by_coarse.setdefault(c, set()).add(a)
    ok = True
    for x, s in L1.T.items():
        coarse = {a if a == 'tail' else (a[0], a[1] % pu) for a in s}
        assert coarse == L0.T[x]
        for c in coarse:
            if not fine_by_coarse[c] <= s:
                ok = False
                print('NOT saturated', d, p, e, x, c)
    return ok


if __name__ == '__main__':
    for d in (1, 3):
        for p, e in ((2, 1), (3, 1), (5, 1), (7, 1), (2, 2), (3, 2), (13, 1) if False else (2, 3)):
            if p == 2 and e == 3:
                continue
            L = Local(d, p, e)
            print('d', d, 'p^e', p, e, 'atoms', len(L.atoms), 'Haar(N(O_p))', L.haarN,
                  'weights', {str(a): str(w) for a, w in L.w.items()})
            if (p, e) in ((2, 1), (3, 1), (5, 1), (2, 2)):
                print('   saturation ok:', check_saturation(d, p, e))
            sys.stdout.flush()
