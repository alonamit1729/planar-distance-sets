"""The three one-parameter families of ten points among the patterns for m = 10 (fifteen_points.py): two concentric regular pentagons
    A = {v_k} and B = {w_k}, w_k = w turned by 72 k degrees.
  circle    |w| = |v_0|                     seven distances      (../../seven-distances/eleven/pentagons.py)
  mirror    w = -s v_0                      seven distances
  diagonal  |w - v_0| = |v_2 - v_0|         eight distances
Over Q(sqrt 5)(s), all points y are constructed that can be added for some s so that at most eight distances occur, and polynomials in s are
collected such that five points can be added only at their roots (special_values in ../../seven-distances/thirteen/sym.py; the proof
is in the README there).  Then five points are added at each root, by exact search.   python3 families.py circle|mirror|diagonal"""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); T13 = os.path.join(HERE, '..', '..', 'seven-distances', 'thirteen'); sys.path.insert(0, T13)
import core
core.TOTAL = 8
from nf import *
T = 'y^2-5'; NF_.T = T; M = pari(f'Mod(1,{T})')
q = lambda a: NF_(pari(a) * M)
s, c, one, zero = q('x'), q('(y-1)/4'), q('1'), q('0')                                # c = cos 72


def pentagon(u, v):                                                                    # v_(k+1) = 2c v_k - v_(k-1)
    P = [u, v]
    while len(P) < 5: P.append(tuple(2 * c * P[-1][k] - P[-2][k] for k in (0, 1)))
    return P


def turn(w): return (zero - w[1], w[0] + 2 * c * w[1])                                 # v0 -> v1, v1 -> 2c v1 - v0
def dot(u, v): return u[0] * v[0] + u[1] * v[1] + c * (u[0] * v[1] + u[1] * v[0])


def on_circle(centre, start):
    """The points of the circle about `centre` through `start`: second intersection with the line start + t (1, s)."""
    u = tuple(start[k] - centre[k] for k in (0, 1)); e = (one, s); t = zero - 2 * dot(u, e) / dot(e, e)
    return tuple(start[k] + t * e[k] for k in (0, 1))


def family(name):
    v = pentagon((one, zero), (zero, one)); o = (zero, zero)
    w = {'circle': lambda: on_circle(o, v[0]), 'mirror': lambda: (zero - s, zero), 'diagonal': lambda: on_circle(v[0], v[2])}[name]()
    P = v + pentagon(w, turn(w)); K = fd.Configuration(P, one, one, c); vals, pat = [], []
    for a, b in combinations(P, 2):
        d = K.d2(a, b)
        if d not in vals: vals.append(d)
        pat.append(vals.index(d))
    return K, vals, tuple(pat)


if __name__ == '__main__':
    name = sys.argv[1]; t0 = time.time(); K, vals, pat = family(name); L = [v / vals[0] for v in vals]
    print(name, 'distances', len(vals), 'ranks', pat, flush=True); assert len(vals) == (8 if name == 'diagonal' else 7)
    be = NBackend(T); r = special_values(fd.place(pat, L), 5, be, lambda *a: print('  ', *a, round(time.time() - t0), 's', flush=True), total=8)
    print(name, r, 'special values', len(be.fac), 'degrees', sorted(Counter(int(pari.poldegree(pari(f), 'x')) for f in be.fac).items()), flush=True); assert not r['flexible']
    sh, H, n = set(), [], 0
    for f in sorted(be.fac, key=lambda f: int(pari.poldegree(pari(f), 'x'))):
        so = member(T, L, f, pat)
        if so is None: continue
        a, h, k = core.extend(so, 5); n += k; sh |= a; H += h
        if a or h: print('  ', f, 'shapes', len(a), 'undecided', len(h), flush=True)
    print(name, 'realisations', n, 'fifteen-point sets', len(sh), 'undecided', len(H), round(time.time() - t0), 's')
    from fifteen_points import known
    if sh: N = known(); print('  ', sorted(N.get(repr(x), 'NEW') for x in sh)); assert all(repr(x) in N for x in sh)
