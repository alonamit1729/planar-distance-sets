"""Checks on the 61 curves of seven-point sets with six distances, used for 11, 12 and 13 points.

1. Smooth: each prime ideal of families7.json together with the maximal minors of its Jacobian matrix is the unit ideal.
2. Birational: each parametrisation has generic degree 1.  For the lines and conics over Q the parameter is a coordinate or the
   slope of a line through a point of the conic.  For the four curves of degree 4 and 5 the common zeros of x(s) - x(t) are s = t.
   For the patterns 417 and 715 the parameter is +-2 (x3 - x5) - 1 and x4 - x5.
   By 1 and 2 every real point of a curve is the image of a real parameter or of s = infinity, which params.at_infinity adds.
3. Modular shortcuts: QBackend.cond and NBackend.cond reject when a gcd modulo a prime is constant.  This is sound if no
   polynomial loses its degree modulo the prime.  Repeats the symbolic stage for 11, 12 and 13 points and checks every reduction.

python3 curves_check.py [processes]          (1 to 2 minutes; writes no files)"""
import sys, os, runpy, multiprocessing as mp
PROCS = int(sys.argv[1]) if len(sys.argv) > 1 else 4
import nf, families as fam
from params import *
D, L7 = fam.D, fam.L7
X = sp.symbols('x1:6')


def smooth(k):
    B = [sp.sympify(b.replace('^', '**'), locals=loc) for b in D[k[0]][k[1]][1]]
    found = True
    while found:                                   # an unknown that is a polynomial in the others can be eliminated: isomorphic curve
        found = False
        for g in B:
            for v in sorted(g.free_symbols, key=str):
                p = sp.Poly(g, v)
                if p.degree() == 1 and p.LC().is_number:
                    e = sp.expand(-p.nth(0) / p.LC()); B = [h for h in (sp.expand(h.subs(v, e)) for h in B if h is not g) if h != 0]
                    found = True; break
            if found: break
    if not B: return k, 1, True                    # a line
    V = sorted({v for g in B for v in g.free_symbols}, key=str); r = len(V) - 1
    J = sp.Matrix([[sp.diff(g, v) for v in V] for g in B])
    M = [J.extract(list(a), list(b)).det() for a in combinations(range(len(B)), r) for b in combinations(range(len(V)), r)]
    G = sp.groebner(B + [m for m in M if m != 0], *V, order='grevlex')
    return k, max(sp.Poly(g, *V).total_degree() for g in B), G.exprs == [1]


def degree_one(k):
    t = sp.Symbol('t'); g = 0
    for v in curve(*k, D[k[0]]).values():
        n, d = sp.fraction(sp.cancel(v)); g = sp.gcd(g, sp.expand(n * d.subs(s_, t) - n.subs(s_, t) * d))
    return sp.cancel(g / (s_ - t)).is_number


def counted(mine, bad):
    if bad: raise ArithmeticError('degree drops modulo the prime')
    mine[0] += 1


def symbolic(a):
    """The symbolic stage for one rational curve and `need` points to add, with every reduction checked."""
    need, k = a; mine = [0]; be = QBackend(); plain = be.modp
    def modp(f): g = plain(f); counted(mine, g.degree() != f.degree()); return g
    be.modp = modp; p = L7[int(k[0])]; v = curve(*k, D[k[0]])
    r = special_values(fd.place(p, lengths(p, v)), need, be)
    real = [f for f in be.fac if len(f) == 2 or int(pari.polsturm(pari.Pol(list(reversed(f))))) > 0]
    return need, len(real), at_infinity(p, v) is not None, r['flexible'], mine[0]


class Done(Exception): pass
def number_field(a):
    """The symbolic stage of number_field_families.py for one curve."""
    folder, which = a; mine = [0]; plain = nf.NBackend.modp
    def modp(b, f):
        new = str(f) not in b.cache; g = plain(b, f)
        if new: counted(mine, g.degree() != len(b.coeffs(f)) - 1)
        return g
    def stop(TT, L, f, p): raise Done
    nf.NBackend.modp = modp; nf.member = stop; sys.argv = ['', which]
    out, sys.stdout = sys.stdout, open(os.devnull, 'w')
    try: runpy.run_path(os.path.join(HERE, '..', folder, 'number_field_families.py'))
    except Done: pass
    finally: sys.stdout = out; nf.NBackend.modp = plain
    return folder, which, mine[0]


def hexagon(folder):
    """The symbolic stage of hexagon_slide.py: the regular hexagon with its centre and a sliding point."""
    mine = [0]; plain, at = QBackend.modp, fam.at
    def modp(b, f): g = plain(b, f); counted(mine, g.degree() != f.degree()); return g
    def stop(*a): raise Done
    QBackend.modp = modp; fam.at = stop
    try: runpy.run_path(os.path.join(HERE, '..', folder, 'hexagon_slide.py'))
    except Done: pass
    finally: QBackend.modp = plain; fam.at = at
    return folder, 'hexagon', mine[0]


def inverse_parameter():
    """417 and 715: the inverse of the parametrisation, over the number field."""
    from nf import NF_
    ok = []
    for TT, x4, x5, y in (('y^2-y-1', 'x+(y+2)*(x-1)^2/(4*(y+2))', '(x-1)^2/(4*(y+2))', None), ('y^3+y^2-2*y-1', 'x-(x^2+(y-1)*x+y^2-y)/(y-2)', '-(x^2+(y-1)*x+y^2-y)/(y-2)', 1)):
        m = pari(f'Mod(1,{TT})'); a, b = pari(x4) * m, pari(x5) * m
        if y: ok.append(bool(a - b == pari('x') * m))
        else:                                      # x3^2 - 2 x3 x5 - x4 + x5^2 = 0 is in the ideal: x3 - x5 is a square root of x4
            assert 'x3^2-2*x3*x5-x4+x5^2' in D['417'][0][1]
            ok.append(bool(a == ((pari('x') + 1) / 2) ** 2 * m))
    return ok


if __name__ == '__main__':
    K = [(i, j) for i in D for j in range(len(D[i]))]; Q = [k for k in K if k[0] not in ('417', '715')]
    with mp.get_context('fork').Pool(PROCS) as P:
        S = list(P.imap_unordered(smooth, K)); print('curves', len(S), 'smooth', sum(s[2] for s in S), flush=True); assert all(s[2] for s in S) and len(S) == 61
        W = P.map(degree_one, list(PLANE)); print('degree one, curves of degree 4 and 5 over Q:', W, ' patterns 417, 715:', inverse_parameter(), flush=True); assert all(W) and all(inverse_parameter())
        R = P.map(symbolic, [(n, k) for n in (4, 5, 6) for k in Q], chunksize=1)
        for n in (4, 5, 6):
            T = [r for r in R if r[0] == n]
            print(f'{7 + n} points: {len(T)} curves over Q, special values {sum(r[1] for r in T)} + {sum(r[2] for r in T)} at infinity, flexible {sum(r[3] for r in T)}, reductions {sum(r[4] for r in T)}, none loses its degree', flush=True)
        F = ('eleven', 'twelve', 'thirteen')
        for r in P.map(hexagon, F) + P.map(number_field, [(f, w) for f in F for w in ('417', '715', 'r7')], chunksize=1):
            print(*r[:2], 'reductions', r[2], 'none loses its degree', flush=True); assert r[2] > 0
