"""Exact extension of a seven-point set by six points, at most seven distances in all.

Everything is first done modulo a 62-bit prime p at which the number field has a root.  Reduction mod p is a ring
homomorphism, so distances that agree exactly agree mod p: a candidate (or a choice of six) with too many distinct
distances mod p has too many distinct distances.  What survives is recomputed and checked exactly."""
import os, sys, math
from collections import Counter
AUDIT_STATS = Counter()
from itertools import combinations, product
from certified_extensions import certified_choices, rational_shape, diagnostic_hit
HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.dirname(HERE)
sys.path[:0] = [R, R + '/fifteen', R + '/fourteen']
import fewdist as fd, fifteen as ff, fourteen as fo, mpmath
from fractions import Fraction
from flint import nmod, nmod_poly, fmpz
from cypari2 import Pari
pari = Pari(); pari.allocatemem(256 * 10**6, silent=True)
TOTAL = 7


class BadPrime(Exception):
    pass


# ---- reduction mod p ------------------------------------------------------------------------
def primes_with_root(field):
    p = 2**62
    while True:
        p = int(pari.nextprime(p + 1))
        if not pari.isprime(p): continue
        if field is None:
            yield p, None; continue
        den = math.lcm(*[c.denominator for c in field.f])
        if den % p == 0: continue
        g = pari.Pol([int(c * den) for c in reversed(field.f)])
        r = pari.polrootsmod(g, p)
        for a in r:
            a = int(pari.lift(a))
            # A simple root gives a p-adic embedding; avoid bad order primes.
            if sum(i * int(c * den) * pow(a, i - 1, p) for i, c in enumerate(field.f) if i) % p:
                yield p, a
                break


def reducer(p, root):
    def red(x):
        if isinstance(x, fd.Alg):
            v = 0
            for c in reversed(x.c):
                if c.denominator % p == 0: raise BadPrime
                v = (v * root + c.numerator * pow(c.denominator, -1, p)) % p
            return nmod(v, p)
        x = Fraction(x)
        if x.denominator % p == 0: raise BadPrime
        return nmod(x.numerator * pow(x.denominator, -1, p) % p, p)
    return red


# ---- constructions --------------------------------------------------------------------------
def det_with(conf, L, u, v):
    a, b, _ = fo.line_row(conf, u, v, 0 * u[0], 0 * u[0])
    return L[0] * b - L[1] * a


def key_line(L):
    l = L[0] if L[0] != 0 else L[1]
    return tuple(x / l for x in L)


def constructions(conf, b, nv, zero_is_zero):
    """All constructions (paper, Section 9, cases (i)-(iii), and the case of one old distance) as descriptors.  conf may
    be the reduction mod p; every vanishing quantity is passed to zero_is_zero(kind, data), which checks it exactly."""
    P, n = conf.points, len(conf.points)
    noncol = []
    for T in combinations(range(n), 3):
        if conf.collinear(*(P[t] for t in T)): zero_is_zero('col', T)
        else: noncol.append(T)
    for T in noncol: yield ('c', T)
    k = n - 2 * b
    for T in fo.anchors(conf, k):
        for r in product(range(nv), repeat=3): yield ('o', T, r)
    lines = {frozenset(i for i in range(n) if i in T or tuple(sorted((*T, i))) not in set(noncol)) for T in combinations(range(n), 2)}
    if max(map(len, lines)) < k: return
    prs = list(combinations(range(n), 2)); bis = {q: ff._bisector(conf, P[q[0]], P[q[1]]) for q in prs}
    for p1, p2 in combinations(prs, 2):
        if len(set(p1 + p2)) == 4:
            if bis[p1][0] * bis[p2][1] != bis[p1][1] * bis[p2][0]: yield ('m', p1, p2)
            else: zero_is_zero('par', (p1, p2))
    for ab in prs:
        for uv in prs:
            if set(ab) & set(uv): continue
            if det_with(conf, bis[ab], P[uv[0]], P[uv[1]]) != 0:
                for r in product(range(nv), repeat=2): yield ('b', ab, uv, r)
            else:
                zero_is_zero('perp', (ab, uv))
                for r in range(nv): yield ('ib', ab, uv, r)
    for M in lines:
        if len(M) >= n - b:
            i, j = sorted(M)[:2]
            for r in product(range(nv), repeat=2): yield ('ij', (i, j), r)
    if k <= 1:
        G = {}
        for q in prs: G.setdefault(tuple(str(x) for x in key_line(bis[q])), []).append(q)
        for g in G.values():
            for i in range(n):
                if sum(i not in q for q in g) >= 6 - b:
                    for q in g[1:]: zero_is_zero('same', (g[0], q))
                    for r in range(nv): yield ('ik', g[0], i, r)


def exact_zero(conf):
    P = conf.points
    def f(kind, d):
        if kind == 'col': ok = conf.collinear(*(P[t] for t in d))
        elif kind == 'par':
            x, y = (ff._bisector(conf, P[q[0]], P[q[1]]) for q in d); ok = x[0] * y[1] == x[1] * y[0]
        elif kind == 'same': ok = key_line(ff._bisector(conf, *(P[i] for i in d[0]))) == key_line(ff._bisector(conf, *(P[i] for i in d[1])))
        else: ok = det_with(conf, ff._bisector(conf, *(P[i] for i in d[0])), *(P[i] for i in d[1])) == 0
        if not ok: raise BadPrime
    return f


def make(conf, vals, d):
    """The point of a construction, or (f, nv, c) standing for f +- sqrt(c) nv."""
    P, k = conf.points, d[0]
    z = 0 * conf.A
    if k == 'c': return fd._locate(conf, d[1], z, z, z)
    if k == 'o': return fd._locate(conf, d[1], *(vals[i] for i in d[2]))
    B = lambda q: ff._bisector(conf, P[q[0]], P[q[1]])
    if k == 'm': return ff._meet(B(d[1]), B(d[2]))
    if k == 'b': return ff._meet(B(d[1]), fo.line_row(conf, P[d[2][0]], P[d[2][1]], vals[d[3][0]], vals[d[3][1]]))
    if k == 'ib':
        u, v = P[d[2][0]], P[d[2][1]]; e = (v[0] - u[0], v[1] - u[1]); a0, b0, c0 = B(d[1])
        t = (c0 - a0 * u[0] - b0 * u[1]) / (a0 * e[0] + b0 * e[1]); rho = vals[d[3]]
    elif k == 'ij':
        u, v = P[d[1][0]], P[d[1][1]]; e = (v[0] - u[0], v[1] - u[1]); rho, sig = (vals[i] for i in d[2])
        t = (rho - sig + conf.d2(v, (0, 0)) - conf.d2(u, (0, 0)) - 2 * conf.dot(u, e)) / (2 * conf.dot(e, e))
    elif k == 'ik':
        u = P[d[2]]; p, q = (P[i] for i in d[1]); e = (q[0] - p[0], q[1] - p[1]); rho = vals[d[3]]
        t = (B(d[1])[2] / 2 - conf.dot(u, e)) / conf.dot(e, e)
    f = (u[0] + t * e[0], u[1] + t * e[1]); nv = fo.normal(conf, e)
    return f, nv, (rho - conf.d2(f, u)) / conf.dot(nv, nv)


# ---- candidates and completions -------------------------------------------------------------
def count_new(conf, old, b, y):
    new = set()
    for p in conf.points:
        d = conf.d2(y, p); 
        if isinstance(d, nmod): d = int(d)
        if d not in old:
            new.add(d)
            if len(new) > b: return None
    return new


def irr_new(conf, old, b, it, mod):
    f, nv, c = it; h = int if mod else (lambda x: x)
    nn = c * conf.dot(nv, nv); new = set()
    for p in conf.points:
        w = (f[0] - p[0], f[1] - p[1]); a, e = conf.dot(w, w) + nn, 2 * conf.dot(nv, w)
        if not (e == 0 and h(a) in old): new.add((h(a), h(e)))
    return len(new) <= b


def candidates(K, b, field):
    vals = sorted(K.distances(), key=repr); old = set(vals)
    for p, root in primes_with_root(field):
        red = reducer(p, root)
        try:
            Kp = fd.Configuration([(red(x), red(y)) for x, y in K.points], red(K.A), red(K.B), red(K.C))
            vp = [red(v) for v in vals]; op = {int(v) for v in vp}
            if len(op) < len(vals) or Kp.A * Kp.B == Kp.C * Kp.C: raise BadPrime
            pts = {(int(x), int(y)) for x, y in Kp.points}
            if 0 in op or len(pts) != len(K.points): raise BadPrime
            # Every linear construction uses equal distances or equality of
            # differences of old distances (including zero at a core point).
            # On this finite set, injectivity certifies all base-residue skips.
            # If it fails, check each such candidate exactly instead.
            differences = {a-z for a in [0]+vals for z in [0]+vals}
            injective = len({int(red(v)) for v in differences}) == len(differences)
            AUDIT_STATS["prime_checks"] += 1
            if not injective: AUDIT_STATS["difference_collisions"] += 1
            ok, bad, irr = {}, set(), {}
            for d in constructions(Kp, b, len(vals), exact_zero(K)):
                y = make(Kp, vp, d)
                if len(y) == 2:
                    if d[0] == 'o' and Kp.d2(y, Kp.points[d[1][0]]) != vp[d[2][0]]: continue
                    k = (int(y[0]), int(y[1]))
                    if k in pts:
                        AUDIT_STATS["base_residue_matches"] += 1
                        if injective or make(K, vals, d) in K.points: continue
                        AUDIT_STATS["distinct_base_residue_matches"] += 1
                    if k in bad: continue
                    if k not in ok:
                        if count_new(Kp, op, b, y) is None: bad.add(k); continue
                        ok[k] = []
                    ok[k].append(d)
                else:
                    f, nv, c = y; k = tuple(int(x) for x in (*f, *nv, c))
                    if k in irr: irr[k].append(d); continue
                    r = pari.sqrt(pari.Mod(int(c), p)) if int(c) == 0 or pari.kronecker(int(c), p) == 1 else None
                    if r is None: good = irr_new(Kp, op, b, y, True)
                    else:
                        r = nmod(int(pari.lift(r)), p)
                        good = any(count_new(Kp, op, b, (f[0] + s * nv[0], f[1] + s * nv[1])) is not None for s in (r, -r))
                    if good: irr[k] = [d]
            break
        except (BadPrime, ZeroDivisionError):
            AUDIT_STATS["bad_primes"] += 1
            continue
    good, out, seen = {}, set(), set(K.points)
    def consider(y):
        if y in seen: return
        seen.add(y); new = count_new(K, old, b, y)
        if new is not None: good[y] = frozenset(new)
    for ds in ok.values():
        for d in ds: consider(make(K, vals, d))
    for ds in irr.values():
        for it in {make(K, vals, d) for d in ds}:
            f, nv, c = it
            if c == 0: consider(f); continue
            if not isinstance(c, fd.Alg) and c < 0: continue
            r = fo.sqrt_in_field(c, field)
            if r is None:
                if irr_new(K, old, b, it, False): out.add(it)
            else:
                consider((f[0] + r * nv[0], f[1] + r * nv[1])); consider((f[0] - r * nv[0], f[1] - r * nv[1]))
    return good, out, red


def completions(K, b, good, red, need):
    """All choices of `need` exact candidates within the budget: search mod p, then exact check."""
    c = list(good); vals = list(K.distances()); op = {int(red(v)) for v in vals}
    A, B, C = red(K.A), red(K.B), red(K.C); q = [(red(x), red(y)) for x, y in c]
    n = len(c); new = [frozenset(int(red(v)) for v in good[y]) for y in c]; tab = {}
    def pd(i, j):
        if (i, j) not in tab:
            x, y = q[i][0] - q[j][0], q[i][1] - q[j][1]; v = int(A * x * x + 2 * C * x * y + B * y * y)
            tab[i, j] = None if v in op else v
        return tab[i, j]
    found = []
    def go(ch, cand, v):
        if len(ch) == need: found.append(tuple(ch)); return
        for a, j in enumerate(cand):
            if len(cand) - a < need - len(ch): return
            w = v | new[j]
            if len(w) > b: continue
            w = set(w)
            for i in ch:
                e = pd(i, j)
                if e is not None: w.add(e)
            if len(w) <= b: go(ch + [j], cand[a + 1:], w)
    go([], list(range(n)), frozenset())
    out = []
    for s in found:
        X = K.with_points(c[j] for j in s)
        if len(X.distances()) <= TOTAL: out.append(X)
    return out


def interval_hits(K, b, field, root, good, irr, need):
    """Certified completions. Rational-core results are exact; nonrational survivors
    are unresolved and must not be ignored. Floats are only diagnostic output."""
    choices = certified_choices(K, b, field, root, good, irr, need)
    if field is not None and choices:
        raise ArithmeticError("unresolved certified interval completions")
    return [diagnostic_hit(K, ch) for ch in choices]

def extend(sol, need=6):
    """(shapes, hits, number of realisations) for a LengthSolution."""
    roots = sol.embeddings
    if not roots: return set(), [], 0
    K = fd.place(sol.pattern, sol.lengths); b = TOTAL - len(K.distances()); F = sol.field
    good, irr, red = candidates(K, b, F)
    try:
        xs = completions(K, b, good, red, need)
    except BadPrime:
        # An in-field square root can have a nonunit power-basis denominator.
        xs = [K.with_points(ch) for ch in combinations(good, need)
              if len(K.with_points(ch).distances()) <= TOTAL]
    shapes = {ff.shape_key(X, r, F) for X in xs for r in roots}
    hits = []
    for r in roots:
        if not irr: continue
        choices = certified_choices(K, b, F, r, good, irr, need)
        if F is not None and choices:
            raise ArithmeticError("unresolved certified interval completions; cannot claim completeness")
        for ch in choices:
            shapes.add(rational_shape(K, ch, fd, ff))
            hits.append(diagnostic_hit(K, ch))
    return shapes, hits, len(roots)
