"""The two cases that the diameter-graph count leaves open (README, "The reduction").

Claim.  Take n points in strictly convex position with at most seven distances, such that every seven of them determine seven
distances.
    n = 11  The diameter graph is not an 11-cycle.
    n = 12  If every point is on a diameter, the set is the regular 14-gon minus two opposite vertices or the regular 15-gon
            minus the vertices of an equilateral triangle.

The points are p_0,...,p_{n-1} in convex order.  Unknowns: the rank 1..7 of the distance of every pair (7 = the diameter),
as a propositional formula with variables g(e,r) = "rank(e) >= r" and le(e,f) = "rank(e) <= rank(f)".  Clauses:
 (A) x, w1, w2, y in convex order: |x w2| <= |y w2| implies |x w1| < |y w1|.   (The bisector of xy crosses the arc from x to y
     once, and what comes before the crossing is closer to x.)
 (B) a, b, c, d in convex order: |ac|+|bd| > |ab|+|cd| and |ac|+|bd| > |bc|+|ad|, so the two diagonals are not dominated
     by two opposite sides in either order.
 (C) five or six points with at most six distances have one of the patterns of L5, L6 (certified in ../certificates).
 (D) the condition on the diameters, and every seven points see all seven ranks.
(C) is added lazily: whenever a model has a sub-pattern outside the lists, that sub-pattern is forbidden on every five or six
points, in all its rotations and reflections.  A model with no such sub-pattern is recorded and it and its rotations and
reflections are excluded.  The run ends when the formula is unsatisfiable; the final formula is then given to a second solver.
The recorded rank patterns (two for n = 12) are solved with Singular in realise().

python3 convex.py        both cases; writes nothing
python3 convex.py test   checks (A)-(C) on point sets"""
import sys, os, time, math, random, subprocess
import sympy as sp
from itertools import combinations
from functools import lru_cache
from pysat.solvers import Solver
HERE = os.path.dirname(os.path.abspath(__file__)); R = os.path.dirname(HERE); sys.path.insert(0, R)
import fewdist as fd
L = {k: {tuple(fd.canonical(c)) for c in fd.load_patterns(f'{R}/certificates/L{k}.json')} for k in (5, 6)}
TOP = 7


def norm(c):
    m = {}
    return tuple(m.setdefault(x, len(m)) for x in c)


@lru_cache(None)
def allowed(c, k):
    return max(c) + 1 > 6 or tuple(fd.canonical(c)) in L[k]


class Formula:
    def __init__(self, n, solver='cadical153'):
        self.n, self.clauses, self.nv, self.S = n, [], 0, Solver(name=solver)
        self.E = list(combinations(range(n), 2)); self.ix = ix = {}
        for k, (a, b) in enumerate(self.E): ix[a, b] = ix[b, a] = k
        m = len(self.E); T = self.new(); self.add([T]); self.eqv = {}
        self.g = g = [[None, T] + [self.new() for _ in range(2, TOP + 1)] + [-T] for _ in range(m)]
        for e in range(m):
            for r in range(2, TOP): self.add([-g[e][r + 1], g[e][r]])
        self.le = le = {}
        for e in range(m):
            for f in range(m):
                if e == f: continue
                v = le[e, f] = self.new()
                for r in range(1, TOP + 1):
                    self.add([-v, -g[e][r], g[f][r]])                              # e <= f and e >= r give f >= r
                    self.add([v, -g[f][r], g[f][r + 1], g[e][r + 1]])              # f = r and e <= r give e <= f
        for x in range(n):                                                         # (A)
            for l in range(3, n):
                y = (x + l) % n
                for i, j in combinations(range(1, l), 2):
                    w1, w2 = (x + i) % n, (x + j) % n
                    self.add([-le[ix[x, w2], ix[y, w2]], -le[ix[y, w1], ix[x, w1]]])
        for a, b, c, d in combinations(range(n), 4):                               # (B)
            p, q = ix[a, c], ix[b, d]
            for s, t in ((ix[a, b], ix[c, d]), (ix[b, c], ix[a, d])):
                self.add([-le[p, s], -le[q, t]]); self.add([-le[p, t], -le[q, s]])

    def new(self): self.nv += 1; return self.nv
    def add(self, c): self.clauses.append(c); self.S.add_clause(c)

    def case(self):                                                                # (D)
        n, g, ix = self.n, self.g, self.ix; D = [g[e][TOP] for e in range(len(self.E))]
        if n == 12:
            for x in range(n): self.add([D[ix[x, y]] for y in range(n) if y != x])
        else:                       # in an 11-cycle of pairwise crossing segments p_y is joined to p_(y+5) and p_(y+6)
            for x, y in self.E: self.add([D[ix[x, y]] if (y - x) % n in (5, 6) else -D[ix[x, y]]])
        is_ = {}
        for e in range(len(self.E)):
            for r in range(1, TOP + 1):
                q = is_[e, r] = self.new(); self.add([-q, g[e][r]]); self.add([-q, -g[e][r + 1]])
        for T in combinations(range(n), 7):
            for r in range(1, TOP + 1): self.add([is_[ix[p], r] for p in combinations(T, 2)])

    def eq(self, e, f):
        if (e, f) not in self.eqv:
            v = self.eqv[e, f] = self.eqv[f, e] = self.new(); self.add([-v, self.le[e, f]]); self.add([-v, self.le[f, e]])
        return self.eqv[e, f]

    def forbid(self, k, c):
        """No k points in convex order have pattern c, or a rotation or reflection of it."""
        P = list(combinations(range(k), 2)); at = {p: i for i, p in enumerate(P)}; pats = set()
        for s in (1, -1):
            for t in range(k):
                im = [(s * i + t) % k for i in range(k)]; pats.add(norm([c[at[tuple(sorted((im[a], im[b])))]] for a, b in P]))
        for q in pats:
            first = {}; same = []
            for i, x in enumerate(q):
                if x in first: same.append((first[x], i))
                else: first[x] = i
            for T in combinations(range(self.n), k):
                e = [self.ix[T[a], T[b]] for a, b in P]
                different = [self.eq(e[i], e[j]) for i, j in combinations(first.values(), 2)]
                self.add([x for i, j in same for x in (-self.le[e[i], e[j]], -self.le[e[j], e[i]])] + different)

    def exclude(self, c):
        """Not the rank pattern c, nor a rotation or reflection of it."""
        n = self.n
        for s in (1, -1):
            for t in range(n):
                w = [c[self.ix[(s * a + t) % n, (s * b + t) % n]] for a, b in self.E]
                self.add([-self.g[e][r] for e, r in enumerate(w) if r > 1] + [self.g[e][r + 1] for e, r in enumerate(w) if r < TOP])

    def ranks(self, model):
        val = lambda v: (model[abs(v) - 1] > 0) == (v > 0)
        return [max(r for r in range(1, TOP + 1) if val(self.g[e][r])) for e in range(len(self.E))]

    def violations(self, c):
        for k in (5, 6):
            bad = {q for q in {norm([c[self.ix[p]] for p in combinations(T, 2)]) for T in combinations(range(self.n), k)} if not allowed(q, k)}
            if bad: return k, bad
        return None


def run(n):
    t = time.time(); F = Formula(n); F.case(); added = {5: 0, 6: 0}; models = 0; left = []
    while F.S.solve():
        models += 1; c = F.ranks(F.S.get_model()); v = F.violations(c)
        if v is None: left.append(c); F.exclude(c); continue
        for q in v[1]: F.forbid(v[0], q); added[v[0]] += 1
    print(f'n = {n}: unsatisfiable; {models} models, {len(left)} patterns left, sub-patterns forbidden {added}, {len(F.clauses)} clauses, {time.time() - t:.0f} s', flush=True)
    G = Solver(name='glucose4', bootstrap_with=F.clauses); r = G.solve(); print(f'n = {n}: second solver:', 'satisfiable' if r else 'unsatisfiable', f'{time.time() - t:.0f} s', flush=True)
    assert not r
    return left


def arc_rule(n, c):
    """The rank of every pair is the smaller of the two sums of side ranks along the boundary arcs between its points.  With side ranks 1 and 2
    this puts the points on a circle (paper on eight distances, proof of Proposition 7), without the computation in realise()."""
    M = dict(zip(combinations(range(n), 2), c)); s = [M[tuple(sorted((i, (i + 1) % n)))] for i in range(n)]
    return set(s) == {1, 2} and all(r == min(sum(s[a:b]), sum(s) - sum(s[a:b])) for (a, b), r in M.items())


def realise(n, c):
    """All planar realisations of a rank pattern: 3x3 Gram minors saturated by the nondegeneracy factors, minimal primes
    (Singular), then every tuple of real roots with the right order of lengths."""
    p = norm(c); xs, eqs = fd.planarity_equations(p); st = lambda e: str(sp.fraction(sp.together(e))[0].expand()).replace('**', '^')
    v = ','.join(map(str, xs))
    s = f'LIB "primdec.lib"; LIB "elim.lib"; option(redSB); ring r=0,({v}),dp; short=0; ideal I={(","+chr(10)).join(sorted(set(map(st, eqs))))}; I=std(I);\n'
    for f in fd._nondegeneracy_factors(p): s += f'I=sat(I,ideal({st(f)}));\n'
    s += f'list l=minAssGTZ(I); int j; for(j=1;j<=size(l);j++){{ideal q=std(l[j]); print("D "+string(dim(q))); ring s=0,({v}),lp; short=0; ideal q=std(imap(r,q)); print("B "+string(q)); setring r; kill s; kill q;}} quit;\n'
    o = subprocess.run(['Singular', '-q'], input=s, capture_output=True, text=True).stdout.replace(',\n', ',').splitlines(); assert not any('?' in l for l in o), o
    loc = {str(x): x for x in xs}; _, vals = fd.length_symbols(p); order = [c[p.index(k)] for k in range(max(p) + 1)]; found = []
    for d, b in zip([l for l in o if l.startswith('D ')], [l for l in o if l.startswith('B ')]):
        assert d == 'D 0', 'not finite'
        G = sp.groebner([sp.sympify(q.replace('^', '**'), locals=loc) for q in b[2:].split(',')], *xs, order='lex')
        for f, co in fd._solve_zero_dimensional(list(G.exprs), xs):
            for z in f.real_roots():
                m = {x: sp.N(P.as_expr().subs(P.gen, z), 30) for x, P in zip(xs, co)}; V = [sp.Integer(1) if w == 1 else m[w] for w in vals]
                if min(V) > 0 and sorted(range(len(V)), key=lambda k: V[k]) == sorted(range(len(V)), key=lambda k: order[k]): found.append((f.as_expr(), [float(w / min(V)) for w in sorted(V)]))
    return found


def test():
    """Real convex point sets must satisfy (A), (B), (C): regular polygons minus vertices, and random polygons made of few radii."""
    def holds(P):
        n = len(P); F = forms.setdefault(n, None) or Formula(n); forms[n] = F
        d = [round(math.dist(P[a], P[b]), 9) for a, b in F.E]; v = sorted(set(d)); c = [TOP + 1 - len(v) + v.index(x) for x in d]
        return F.S.solve(assumptions=[F.g[e][r] if c[e] >= r else -F.g[e][r] for e in range(len(F.E)) for r in range(2, TOP + 1)]), F.violations(c), len(v)
    forms = {}; k = 0
    for N in (11, 12, 13, 14, 15):
        for drop in combinations(range(N), N - 12 if N > 12 else 0):
            if drop and drop[0]: continue
            P = [(math.cos(2 * math.pi * i / N), math.sin(2 * math.pi * i / N)) for i in range(N) if i not in drop]
            s, v, _ = holds(P); assert s and v is None, (N, drop); k += 1
    lat = [(a + b / 2, b * math.sqrt(3) / 2) for a in range(-4, 5) for b in range(-4, 5)]; sq = [(a, b) for a in range(5) for b in range(5)]
    random.seed(1); j = 0; cr = lambda o, a, b: (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    while j < 3000:
        P = random.sample(random.choice((lat, sq)), random.choice((5, 6, 7))); m = [sum(x) / len(P) for x in zip(*P)]
        P.sort(key=lambda p: math.atan2(p[1] - m[1], p[0] - m[0])); n = len(P)
        if any(cr(P[i], P[(i + 1) % n], P[(i + 2) % n]) < 1e-9 for i in range(n)): continue
        if len({round(math.dist(p, q), 9) for p, q in combinations(P, 2)}) > TOP: continue
        s, v, _ = holds(P); assert s and v is None, P; j += 1
    print(k, 'polygons and', j, 'random convex lattice sets satisfy all conditions')


if __name__ == '__main__':
    if len(sys.argv) > 1: test(); sys.exit()
    assert run(11) == []
    for c in run(12):
        assert arc_rule(12, c)
        print('sides', [c[k] for k in [list(combinations(range(12), 2)).index(tuple(sorted((i, (i + 1) % 12)))) for i in range(12)]], 'realisations:')
        for f, V in realise(12, c): print('  ', f, [round(x, 6) for x in V])
    for N in (14, 15): print('regular', N, [round((math.sin(math.pi * j / N) / math.sin(math.pi / N))**2, 6) for j in range(1, 8)])
