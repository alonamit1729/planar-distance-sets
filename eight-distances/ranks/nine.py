"""Fifteen points with m = 9 points on diameters: the patterns that are not pieces of a regular polygon (fifteen_points.py treats m = 10).

The Gram ideals are decomposed with Singular.  Isolated solutions are extended by six points with ../../seven-distances/thirteen/core.py.
Two ideals are curves of genus 0, each for two orders of the distances.  They are parametrised (the plane curves by Singular's paraPlaneCurve, the other
unknowns by elements of the ideal that are linear in them), the parametrisation is checked against the ideal, and the curves are checked to
be smooth, so that only the point s = infinity can be missed.  Then as in ../../seven-distances/thirteen/families.py: polynomials in s are found
such that six points can be added only at their roots, and six points are added at each root.
The regular 9-gon is treated by nonagon().      python3 nine.py [processes]"""
import json, os, subprocess, sys, time
from collections import Counter
from itertools import combinations
from multiprocessing import get_context
HERE = os.path.dirname(os.path.abspath(__file__)); SEVEN = os.path.join(HERE, '..', '..', 'seven-distances')
PARA = {'16*x5^4-32*x5^3*x6-40*x5^3+24*x5^2*x6^2+36*x5^2*x6+33*x5^2-8*x5*x6^3-6*x5*x6^2-12*x5*x6-10*x5+x6^4-x6^3-x6+1':
            ('3*s**2-21*s+39', 's**4-14*s**3+69*s**2-140*s+100', 's**4-8*s**3+18*s**2-8*s+1'),
        'x5^4-x5^3*x6-10*x5^3-12*x5^2*x6+33*x5^2-x5*x6^3-6*x5*x6^2+36*x5*x6-40*x5+x6^4-8*x6^3+24*x6^2-32*x6+16':
            ('s**4-4*s**3+8*s+4', '9*s**2', 's**4-s**3-s+1')}


def nonagon():
    """X contains R_9 with D on its diameters, and six more points q, none at distance D from R_9.  Let q be not the centre.  Each distance occurs at
    most twice from q to R_9.  X has at most eight distances, so q sees at most seven, and two pairs of vertices are equidistant from q.  Their
    bisectors meet in the centre, so they coincide, and q is on an axis.  There q sees five values (a vertex and four pairs), at most four
    of them new, so one is an old distance: finitely many q.  Distances that differ by more than 1e-7 in floating point are different, so counting
    those bounds the number of distances from below.  Returns the largest number of points that can be added within that bound."""
    import numpy as np
    V = np.exp(2j * np.pi * np.arange(9) / 9); old = [abs(V[0] - V[k]) for k in (1, 2, 3, 4)]; C = [0j]
    for k in range(9):
        for j in range(5):
            for d in old[:3]:                                                    # |t V_k - V_(k+j)| = d
                co = np.cos(2 * np.pi * j / 9); disc = co * co - 1 + d * d
                if disc > -1e-9: C += [(co + e * np.sqrt(max(disc, 0))) * V[k] for e in (1, -1)]
    gaps = np.concatenate([abs(np.subtract.outer(C, C)).ravel(), abs(np.subtract.outer(C, V)).ravel(), abs(abs(np.subtract.outer(C, V)).max(1) - old[3])])
    assert not ((gaps > 1e-12) & (gaps < 1e-2)).any()                               # so the comparisons below are not affected by rounding
    P = []
    for q in C:
        if min(abs(q - V)) > 1e-7 and all(abs(q - p) > 1e-7 for p in P) and max(abs(q - V)) < old[3] - 1e-7: P.append(q)
    def new(vals, have):
        have = list(have)
        for v in vals:
            if all(abs(v - u) > 1e-7 for u in old + have): have.append(v)
        return have
    best = 0; own = [new(abs(q - V), []) for q in P]; ok = [i for i in range(len(P)) if len(own[i]) <= 4]
    def go(ch, have, pool):
        nonlocal best; best = max(best, len(ch))
        for a, i in enumerate(pool):
            if len(ch) + len(pool) - a <= best: return
            h = new(own[i] + [abs(P[i] - P[j]) for j in ch], have)
            if len(h) <= 4: go(ch + [i], h, pool[a + 1:])
    go([], [], ok); return len(P), len(ok), best


def setup():
    sys.path[:0] = [os.path.join(SEVEN, 'eleven')]; sys.path.append(os.path.join(SEVEN, 'thirteen'))
    global core, params, V, sp
    import convex as V, core, params, sympy as sp
    core.TOTAL = 8


def member(p, L, c):
    """The member of the family at a root of the polynomial with coefficients c (constant term first)."""
    fd, Fr = core.fd, core.Fraction
    if len(c) == 2: s0, one = Fr(-c[0], c[1]), Fr(1)
    else: F = fd.NumberField([Fr(x, c[-1]) for x in c]); s0, one = F.t, F.one
    def ev(q):
        v = 0 * one
        for x in reversed([int(a) for a in q.coeffs()]): v = v * s0 + one * x
        return v
    W = []
    for x in L:
        d = ev(x.d)
        if d == 0: return None
        W.append(ev(x.n) / d)
    return None if any(x == 0 for x in W) or len(set(W)) < len(W) else fd.LengthSolution(p, W)


def smooth(B):
    v = sorted({str(x) for b in B for x in sp.sympify(b.replace('^', '**')).free_symbols})
    s = f'LIB "sing.lib"; ring r=0,({",".join(v)}),dp; ideal I={",".join(B)}; ideal J=std(slocus(I)); print("S "+string(dim(J))); quit;'
    return 'S -1' in subprocess.run(['Singular', '-q'], input=s, capture_output=True, text=True).stdout


def extend(s): return core.extend(s, 6)


def pattern(a):
    p, order = a; t = time.time(); setup(); primes = V.primes(p, 'principal'); fd = core.fd
    if any(d for d, _ in primes): primes = V.primes(p, 'all')
    out = [f'ranks {len(set(p))}, primes of dimension {[d for d, _ in primes]}']; shapes = set(); und = 0
    for d, B in primes:
        assert d <= 1
        if d == 0: continue
        assert smooth(B); x, y, z = (sp.sympify(u) for u in PARA[B[0]]); loc = {str(u): u for u in params.sp.symbols('x1:8')}
        E = [sp.sympify(b.replace('^', '**'), locals=loc) for b in B]; val = params.rest(E, {loc['x5']: sp.cancel(x / z), loc['x6']: sp.cancel(y / z)})
        assert all(sp.cancel(e.subs(val)) == 0 for e in E)
        L = params.lengths(p, val); be = params.QBackend(); r = params.special_values(fd.place(p, L), 6, be, total=8); assert not r['flexible']
        inf = params.at_infinity(p, val); S = [fd.LengthSolution(p, inf)] if inf else []; n = 0
        S += [s for s in (member(p, L, f) for f in sorted(be.fac)) if s]
        for s in S: a_, h, k = extend(s); shapes |= a_; und += len(h); n += k
        out.append(f'curve: {r}, special values {len(be.fac)}, infinity {inf}, realisations {n}')
    n = 0
    for s in V.r.r13.sols(p, [q for q in primes if q[0] == 0]):
        if s.embeddings: a_, h, k = extend(s); shapes |= a_; und += len(h); n += k
    return out + [f'isolated realisations {n}, fifteen-point sets {len(shapes)}, undecided {und}, {time.time() - t:.0f} s'] + [str(x) for x in shapes]


if __name__ == '__main__':
    from fifteen_points import canon, compress, one_circle, pieces, records
    found = Counter(canon(9, compress(tuple(map(int, p)))) for r in records(9) for p in r['patterns']); K = pieces(9)
    P = [p for p in found if p in K and one_circle(9, p)]; print('m = 9: patterns', len(found), 'pieces of polygons', [K[p] for p in P], flush=True)
    assert [K[p] for p in P] == [(9, tuple(range(9)))]
    print('regular 9-gon: (candidates, with at most four new distances, largest number that can be added):', nonagon(), flush=True)
    norm = {}
    for p in found:
        if p not in P: d = list(dict.fromkeys(p)); norm.setdefault(tuple(d.index(x) for x in p), []).append(p)
    with get_context('spawn').Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 4, maxtasksperchild=1) as pool:
        for r in pool.imap(pattern, list(norm.items()), 1): print('\n    '.join(r), flush=True)
