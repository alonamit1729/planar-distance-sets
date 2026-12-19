"""Finite models of products of local norm maps (referee check of the Astra note, phase 17).

A factor at level p^k is a finite ring L = Lambda/p^k Lambda together with, for each class d,
the exact image N(d + p^k Lambda) described as a set of 'atoms' of the target with weights:
  split  : Lambda = Z_p^2, N(x,y) = xy.  N((a,b)+p^k) is a union of residues mod p^(2k)
           (it is a ball of radius >= p^-2k); atom = residue mod p^(2k), weight p^(-2k).
  nonsplit: Lambda = Z_p[theta], theta^2 = tr*theta - nm.  nu = pushforward of Haar, and
           N^-1 N(c + p^k Lambda) = U1 c + p^k Lambda (U1 = units of norm 1), so
           atom = orbit of the image of U1 on Lambda/p^k, weight = orbit size / p^(2k).
           Image of U1 mod p^k = { u/conj(u) } x <pi/conj(pi)> (Hilbert 90).
Everything is exact integer arithmetic.
"""
import itertools, random
from math import gcd

class Split:
    def __init__(self, p, k):
        self.p, self.k, self.q = p, k, p**k
        q = self.q
        self.elems = [(a, b) for a in range(q) for b in range(q)]
        self.idx = {e: i for i, e in enumerate(self.elems)}
        Q = q*q
        self.natoms = Q
        self.aw = [1]*Q            # weights, denominator Q
        self.den = Q
        self.img = []
        for (a, b) in self.elems:
            s = set()
            for u in range(q):
                for v in range(q):
                    s.add(((a+q*u)*(b+q*v)) % Q)
            self.img.append(frozenset(s))
        self.name = "split(%d^%d)" % (p, k)
        self.kind = "split"
    def sub(self, x, y):
        q = self.q
        return ((x[0]-y[0]) % q, (x[1]-y[1]) % q)
    def mul(self, x, y):
        q = self.q
        return ((x[0]*y[0]) % q, (x[1]*y[1]) % q)

class Quad:
    """Z[theta]/(p^k), theta^2 = tr*theta - nm; pi_ratio = pi/conj(pi) as a pair, or None (inert)."""
    def __init__(self, p, k, tr, nm, pi_ratio=None, name=None):
        self.p, self.k, self.q, self.tr, self.nm = p, k, p**k, tr, nm
        q = self.q
        self.elems = [(a, b) for a in range(q) for b in range(q)]
        self.idx = {e: i for i, e in enumerate(self.elems)}
        units = [e for e in self.elems if self.norm(e) % p != 0]
        inv = {}
        for u in units:
            # inverse = conj(u)/N(u)
            n = self.norm(u) % q
            ninv = pow(n, -1, q)
            c = self.conj(u)
            inv[u] = ((c[0]*ninv) % q, (c[1]*ninv) % q)
            assert self.mul(u, inv[u]) == (1, 0)
        U1 = set(self.mul(u, inv[self.conj(u)]) for u in units)
        if pi_ratio is not None:
            g = tuple(x % q for x in pi_ratio)
            # close under multiplication by g
            cur = set(U1)
            while True:
                new = set(self.mul(g, x) for x in cur) | cur
                if new == cur: break
                cur = new
            U1 = cur
        # sanity: group, and all have norm 1 mod q
        for x in U1:
            assert self.norm(x) % q == 1 % q
        self.U1 = sorted(U1)
        # orbits
        orb = {}
        self.orbits = []
        for e in self.elems:
            if e in orb: continue
            o = frozenset(self.mul(u, e) for u in self.U1)
            for x in o: orb[x] = len(self.orbits)
            self.orbits.append(o)
        self.natoms = len(self.orbits)
        self.aw = [len(o) for o in self.orbits]
        self.den = q*q
        self.img = [frozenset([orb[e]]) for e in self.elems]
        self.name = name or "quad(p=%d,k=%d,tr=%d,nm=%d)" % (p, k, tr, nm)
        self.kind = "nonsplit"
    def norm(self, x):
        a, b = x
        return a*a + self.tr*a*b + self.nm*b*b
    def conj(self, x):
        a, b = x
        q = self.q
        return ((a + self.tr*b) % q, (-b) % q)
    def sub(self, x, y):
        q = self.q
        return ((x[0]-y[0]) % q, (x[1]-y[1]) % q)
    def mul(self, x, y):
        q = self.q
        a, b = x; c, d = y
        # (a+b t)(c+d t) = ac + (ad+bc) t + bd t^2,  t^2 = tr t - nm
        return ((a*c - self.nm*b*d) % q, (a*d + b*c + self.tr*b*d) % q)

def gauss(p, k):
    if p == 2: return Quad(2, k, 0, 1, pi_ratio=(0, 1), name="Z2[i]/2^%d" % k)
    assert p % 4 == 3
    return Quad(p, k, 0, 1, name="Z%d[i]/%d^%d(inert)" % (p, p, k))
def eis(p, k):
    # theta = omega, omega^2 = -omega - 1
    if p == 3: return Quad(3, k, -1, 1, pi_ratio=(-1, 0), name="Z3[w]/3^%d" % k)
    assert p % 3 == 2
    return Quad(p, k, -1, 1, name="Z%d[w]/%d^%d(inert)" % (p, p, k))
def sqrtd2(d, k):
    """Z_2[sqrt d]/2^k, d even (v_2(d)=1) or d = 3 mod 4."""
    if d % 2 == 0:
        return Quad(2, k, 0, -d, pi_ratio=(-1, 0), name="Z2[sqrt(%d)]/2^%d" % (d, k))
    assert d % 4 == 3
    q = 2**k
    den = ((1-d)//2) % q
    di = pow(den, -1, q)
    return Quad(2, k, 0, -d, pi_ratio=((((1+d)//2)*di) % q, di % q), name="Z2[sqrt(%d)]/2^%d" % (d, k))

class Prod:
    def __init__(self, factors):
        self.f = factors
        self.elems = list(itertools.product(*[F.elems for F in factors]))
        self.n = len(self.elems)
        self.idx = {e: i for i, e in enumerate(self.elems)}
        # atoms of the product target
        atom_lists = [range(F.natoms) for F in factors]
        self.atoms = list(itertools.product(*atom_lists))
        aidx = {a: i for i, a in enumerate(self.atoms)}
        self.wt = []
        for a in self.atoms:
            w = 1
            for F, ai in zip(factors, a): w *= F.aw[ai]
            self.wt.append(w)
        self.den = 1
        for F in factors: self.den *= F.den
        assert sum(self.wt) == self.den
        # image mask of each class
        self.imask = []
        for e in self.elems:
            m = 0
            for a in itertools.product(*[F.img[F.idx[x]] for F, x in zip(factors, e)]):
                m |= 1 << aidx[a]
            self.imask.append(m)
        # subtraction table
        self.subt = [[self.idx[tuple(F.sub(x, y) for F, x, y in zip(factors, a, b))]
                      for b in self.elems] for a in self.elems]
        self._mcache = {}
        self.name = " x ".join(F.name for F in factors)
    def measure_mask(self, m):
        # sum of weights of atoms in mask (numerator over self.den)
        s = 0
        wt = self.wt
        while m:
            low = m & -m
            s += wt[low.bit_length()-1]
            m ^= low
        return s
    def M(self, X, Y):
        """numerator of nu(N(X-Y)) over self.den; X, Y lists of element indices."""
        m = 0
        im = self.imask
        for x in X:
            row = self.subt[x]
            for y in Y:
                m |= im[row[y]]
        return self.measure_mask(m)
    def check_pair(self, X, Y):
        """returns (M^2 * n^2 - |X||Y| * den^2) sign info: M/den >= sqrt(|X||Y|)/n"""
        Mn = self.M(X, Y)
        lhs = Mn*Mn*self.n*self.n
        rhs = len(X)*len(Y)*self.den*self.den
        return Mn, lhs - rhs
    def min_ok(self, X, Y, Mn=None):
        if Mn is None: Mn = self.M(X, Y)
        return Mn*self.n >= min(len(X), len(Y))*self.den

def subsets_from_mask(n, mask):
    return [i for i in range(n) if mask >> i & 1]
