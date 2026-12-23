"""One-parameter families K(s): all parameter values at which K(s) can lie in a larger set with the given budget."""
from core import *
from flint import fmpz_poly
import sympy as sp
PP = 4611686018427388039                       # prime; reductions only ever discard gcds that are 1


class RF:
    """Element of Q(s), numerator and denominator coprime integer polynomials."""
    __slots__ = ('n', 'd', 'h')
    def __init__(self, n, d=None, red=True):
        d = fmpz_poly([1]) if d is None else d
        if red:
            if not n: n, d = fmpz_poly([0]), fmpz_poly([1])
            else:
                g = n.gcd(d)
                if g != 1: n, d = n // g, d // g
                if d.leading_coefficient() < 0 if hasattr(d, 'leading_coefficient') else d[d.degree()] < 0: n, d = -n, -d
        self.n, self.d, self.h = n, d, None
    @staticmethod
    def of(x):
        if isinstance(x, RF): return x
        x = Fraction(x); return RF(fmpz_poly([x.numerator]), fmpz_poly([x.denominator]), False)
    def __add__(s, o): o = RF.of(o); return RF(s.n * o.d + o.n * s.d, s.d * o.d) if s.d != o.d else RF(s.n + o.n, s.d)
    __radd__ = __add__
    def __neg__(s): return RF(-s.n, s.d, False)
    def __sub__(s, o): return s + (-RF.of(o))
    def __rsub__(s, o): return RF.of(o) - s
    def __mul__(s, o): o = RF.of(o); return RF(s.n * o.n, s.d * o.d)
    __rmul__ = __mul__
    def __truediv__(s, o): o = RF.of(o); return RF(s.n * o.d, s.d * o.n)
    def __rtruediv__(s, o): return RF.of(o) / s
    def __pow__(s, k): return s * s if k == 2 else s * s**(k - 1) if k > 1 else s
    def __eq__(s, o): o = RF.of(o); return s.n == o.n and s.d == o.d
    def __bool__(s): return bool(s.n)
    def __hash__(s):
        if s.h is None: s.h = hash((tuple(map(int, s.n.coeffs())), tuple(map(int, s.d.coeffs()))))
        return s.h
    def __repr__(s): return f'({s.n})/({s.d})'
    def sqrt(s):
        """r with r^2 = s in Q(s), or None."""
        def f(p):
            c, L = p.factor(); 
            if any(e % 2 for _, e in L): return None
            q = fmpz_poly([1])
            for a, e in L: q *= a**(e // 2)
            return int(c), q
        a, b = f(s.n), f(s.d)
        if a is None or b is None: return None
        c = fo.rat_sqrt(Fraction(a[0], b[0]))
        return None if c is None else RF(a[1], b[1]) * c


class QBackend:
    """Condition polynomials over Q."""
    def __init__(self): self.fac = set(); self.ncond = 0
    def num(self, x): return x.n
    def modp(self, f): return nmod_poly([int(c) % PP for c in f.coeffs()], PP)
    def add(self, f):
        if f and f.degree() > 0:
            for g, _ in f.factor()[1]: self.fac.add(tuple(map(int, g.coeffs())))
    def cond(self, groups):
        """groups: lists of non-zero polynomials; adds every irreducible polynomial dividing a member of each group."""
        self.ncond += 1; g = None; groups = list(groups)
        for G in groups:
            q = nmod_poly([1], PP)
            for f in G: q *= self.modp(f)
            g = q if g is None else g.gcd(q)
            if g.degree() == 0: return
        g = None
        for G in groups:
            q = fmpz_poly([1])
            for f in G: q *= f
            g = q if g is None else g.gcd(q)
            if g.degree() == 0: return
        self.add(g)


def conditions(be, new, vals, b):
    """Parameter values at which at most b of the values `new` (pairwise different, not old) remain new."""
    new = list(new); D = {}
    def d(x, y):
        k = (id(x), id(y))
        if k not in D: D[k] = be.num(x - y)
        return D[k]
    def groups():
        for g in combinations(new, b + 1):
            yield [d(x, y) for x, y in combinations(g, 2)] + [d(x, v) for x in g for v in vals]
    be.cond(groups())


def special_values(K, need, be, log=lambda *a: None, total=TOTAL):
    P, n = K.points, len(K.points); old = K.distances(); vals = sorted(old, key=str); b = total - len(old)
    col = lambda T: be.num((P[T[1]][0] - P[T[0]][0]) * (P[T[2]][1] - P[T[0]][1]) - (P[T[1]][1] - P[T[0]][1]) * (P[T[2]][0] - P[T[0]][0]))
    be.add(be.num(K.A * K.B - K.C * K.C))
    for T in combinations(range(n), 3): be.add(col(T))
    ys, irr, dets = set(), set(), set(); B = lambda q: ff._bisector(K, P[q[0]], P[q[1]])
    for d in constructions(K, b, len(vals), lambda *a: None):
        if d[0] in 'mb':
            k = d[:3]
            if k not in dets:
                dets.add(k); x = B(d[1]); y = B(d[2]) if d[0] == 'm' else fo.line_row(K, P[d[2][0]], P[d[2][1]], vals[0], vals[0])
                be.add(be.num(x[0] * y[1] - x[1] * y[0]))
        y = make(K, vals, d)
        if len(y) == 3:
            f, nv, c = y
            if c == 0: ys.add(f); continue
            be.add(be.num(c)); r = c.sqrt()
            if r is None: irr.add(y)
            else: ys |= {(f[0] + r * nv[0], f[1] + r * nv[1]), (f[0] - r * nv[0], f[1] - r * nv[1])}
        elif d[0] == 'o':
            e = K.d2(y, P[d[1][0]]) - vals[d[2][0]]
            if e == 0: ys.add(y)
            else: be.add(be.num(e))
        else: ys.add(y)
    ys -= set(P); log('points', len(ys), 'irrational', len(irr))
    gen = []
    for y in ys:
        new = {K.d2(y, q) for q in P} - old
        if len(new) <= b: gen.append(y)
        else: conditions(be, new, vals, b)
    igen = []
    for f, nv, c in irr:
        new = set(); nn = c * K.dot(nv, nv)
        for q in P:
            w = (f[0] - q[0], f[1] - q[1]); v = (K.dot(w, w) + nn, K.dot(nv, w) * 2)
            if not (v[1] == 0 and v[0] in old): new.add(v)
        if len(new) <= b: igen.append((f, nv, c)); continue
        N = lambda x, y: be.num((x[0] - y[0])**2 - c * (x[1] - y[1])**2)
        ov = [(v, v - v) for v in vals]; new = list(new)
        be.cond([N(x, y) for x, y in combinations(g, 2)] + [N(x, o) for x in g for o in ov] for g in combinations(new, b + 1))
    log('generic', len(gen), 'irrational generic', len(igen), 'factors', len(getattr(be, 'fac', ())))
    # sets of candidates valid for every s: every generically incompatible prefix gives a condition
    flexible = []
    def go(ch, start, v):
        if len(ch) == need: flexible.append(ch); return
        for j in range(start, len(gen)):
            w = v | {K.d2(gen[j], q) for q in P + [gen[i] for i in ch]} - old
            if len(w) <= b: go(ch + [j], j + 1, w)
            elif len(ch) + 1 + len(gen) - j - 1 >= need: conditions(be, w, vals, b)
    go([], 0, frozenset())
    assert not igen, 'an irrational candidate valid for every s: not implemented (does not occur)'
    return dict(generic=len(gen), igeneric=len(igen), ys=len(ys), irr=len(irr), flexible=len(flexible))
