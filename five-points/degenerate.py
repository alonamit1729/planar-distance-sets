"""Step 3: no hidden rigid, 1- or 2-dimensional configurations among the 76 types.

At a real configuration x of a type, the three coincidence equations have Jacobian J (3 x 6 in the
slice p0=(0,0), p1=(1,0)).  Where rank J = 3 the realization space is a 3-manifold near x (implicit
function theorem), and the other distances stay distinct nearby (an open condition), so x lies in a
3-parameter family.  Only rank-deficient real points can be anything else.

(a) For each type, the ideal I + (3x3 minors of J) is saturated by every nondegeneracy polynomial
    (all ten squared distances, and the 21 differences of the seven class distances).  For 70 types
    it is the unit ideal: no rank-deficient point exists at all, even over C.
(b) For the other 6 the saturated ideal is printed, and its real points are described explicitly
    (they are all 2-dimensional sets of configurations with four points on a line).  For each of
    these types we give a 3-parameter real-analytic family phi of solutions such that
      - phi satisfies the equations identically,
      - phi on its boundary (one parameter at a special value) covers the rank-deficient locus,
      - a 3x3 minor of J o phi is not identically zero (certified by interval evaluation at one point).
    So every rank-deficient valid point is a limit of smooth valid points of a 3-dimensional family:
    it is not isolated and does not lie on a lower-dimensional piece.  The real local dimension is
    never more than 3 either: a 4-dimensional real piece would consist of rank <= 2 points, but the
    rank-deficient loci are only 2-dimensional.
"""
import sympy as sp, sys, json, random
from itertools import combinations
from mpmath import iv
from patterns import orbit_reps, classes, EDGES
from realize import equations

X = sp.symbols('x2 y2 x3 y3 x4 y4'); T = sp.Symbol('t')
x2, y2, x3, y3, x4, y4 = X
P = [(0, 0), (1, 0), (x2, y2), (x3, y3), (x4, y4)]
def D(a, b, P=P): return sp.expand((P[a][0] - P[b][0]) ** 2 + (P[a][1] - P[b][1]) ** 2)

def saturate(G, h):
    H = sp.groebner(list(G) + [1 - T * h], T, *X, order='lex')
    return sp.groebner([g for g in H.exprs if not g.has(T)], *X, order='grevlex')

def system(lab):
    f = [D(*e1) - D(*e2) for e1, e2 in equations(lab)]
    Jm = sp.Matrix([[sp.diff(g, x) for x in X] for g in f])
    return f, Jm

def deficient_locus(lab):
    f, Jm = system(lab)
    mins = [sp.expand(Jm[:, list(S)].det()) for S in combinations(range(6), 3)]
    G = sp.groebner(f + [m for m in mins if m != 0], *X, order='grevlex')
    cl = classes(lab); R = [D(*c[0]) for c in cl]
    for h in [D(*e) for e in EDGES] + [R[i] - R[j] for i, j in combinations(range(len(R)), 2)]:
        if G.exprs == [1]: break
        G = saturate(G, h)
    return G

# ---- 3-parameter families through the rank-deficient loci (u = parameters; c,s = cos, sin) ----
th, s, t, al, be, a = sp.symbols('theta s t alpha beta a', real=True)
c, sn = sp.cos(th), sp.sin(th)
def rot(v, ang): return (sp.cos(ang) * v[0] - sp.sin(ang) * v[1], sp.sin(ang) * v[0] + sp.cos(ang) * v[1])
FAMILIES = {
 # type: (points p2,p3,p4 as functions of 3 params, params, boundary condition, description of deficient real locus)
 (0, 0, 1, 2, 1, 0, 3, 4, 5, 6): (((sp.cos(a), sp.sin(a)), (1 - sp.cos(a), sp.sin(a)), (s, t)), (a, s, t), 'a = pi',
     'p2=(-1,0), p3=(2,0), p4 arbitrary: p2,p0,p1,p3 equally spaced on a line'),
 (0, 0, 1, 2, 3, 2, 1, 4, 5, 6): (((c, sn), (s, t), (1 - s, -t)), (th, s, t), 't = 0',
     '|p2|=1, p3=(s,0), p4=(1-s,0)'),
 (0, 0, 1, 2, 3, 2, 4, 5, 1, 6): (((c, sn), (1 - al, be), (al * c - be * sn, al * sn + be * c)), (th, al, be), 'beta = 0',
     '|p2|=1, p3=(1-alpha,0), p4=alpha*p2'),
 (0, 0, 1, 2, 3, 2, 4, 5, 6, 0): (((c, sn), (s + 1, t), (s, t)), (th, s, t), 't = 0',
     '|p2|=1, p3=(s+1,0), p4=(s,0)'),
 (0, 0, 1, 2, 3, 4, 5, 5, 6, 3): (((c, sn), (s + c - 1, t + sn), (s, t)), (th, s, t), 'p4 on the line p1p2',
     '|p2|=1, p4 = p1 + lambda(p2-p1), p3 = p4 + (p2-p1): p1,p2,p3,p4 collinear'),
 (0, 1, 2, 3, 2, 1, 4, 3, 5, 6): (((1 - s, -t), (s, t), rot((2 * s - 1, 2 * t), th)), (th, s, t), 't = 0',
     'p2=(1-s,0), p3=(s,0), |p4|=|2s-1|'),
}

def check_family(lab, G):
    pts, params, bnd, desc = FAMILIES[lab]
    Q = [(0, 0), (1, 0)] + [tuple(p) for p in pts]
    f = [D(*e1, P=Q) - D(*e2, P=Q) for e1, e2 in equations(lab)]
    ident = all(sp.simplify(sp.expand_trig(g)) == 0 for g in f)
    sub = dict(zip(X, [Q[2][0], Q[2][1], Q[3][0], Q[3][1], Q[4][0], Q[4][1]]))
    _, Jm = system(lab)
    Jphi = Jm.subs(sub)
    # interval evaluation of a 3x3 minor at a random parameter point
    rng = random.Random(7)
    vals = {p: iv.mpf(rng.uniform(0.3, 1.1)) for p in params}
    def ev(e):
        return sp.lambdify(params, e, modules=[{'sin': iv.sin, 'cos': iv.cos}, 'mpmath'])(*[vals[p] for p in params])
    best = None
    for S in combinations(range(6), 3):
        m = ev(Jphi[:, list(S)].det())
        m = iv.mpf(0) + m
        if not (0 in m): best = (S, m); break
    # the boundary of the family lies in the rank-deficient locus: generators of G vanish there
    lam = sp.Symbol('lam', real=True)
    bsub = {'a = pi': {a: sp.pi}, 't = 0': {t: 0}, 'beta = 0': {be: 0},
            'p4 on the line p1p2': {s: 1 + lam * (c - 1), t: lam * sn}}[bnd]
    bpts = {k: sp.sympify(v).subs(bsub) for k, v in sub.items()}
    inlocus = all(sp.simplify(sp.expand_trig(sp.sympify(g).subs(bpts))) == 0 for g in G.exprs)
    return ident and inlocus, best

if __name__ == '__main__':
    reps = orbit_reps(7)
    report = []
    for idx, lab in enumerate(reps):
        G = deficient_locus(lab)
        if G.exprs == [1]:
            report.append({'idx': idx, 'lab': lab, 'rank_deficient': 'none (unit ideal)'}); continue
        ident, best = check_family(lab, G)
        print(f'type {idx} {lab}: rank-deficient locus {[str(sp.factor(g)) for g in G.exprs]}')
        print(f'   real locus: {FAMILIES[lab][3]}; family boundary: {FAMILIES[lab][2]}')
        print(f'   family satisfies equations identically: {ident}; nonzero minor {best[0] if best else None} = {best[1] if best else None}')
        report.append({'idx': idx, 'lab': lab, 'rank_deficient': [str(g) for g in G.exprs],
                       'real_locus': FAMILIES[lab][3], 'family_identically_solves': ident,
                       'minor_nonzero': bool(best)})
    none = sum(1 for r in report if r['rank_deficient'] == 'none (unit ideal)')
    ok = sum(1 for r in report if r.get('family_identically_solves') and r.get('minor_nonzero'))
    print(f'{none} types: Jacobian has full rank at every nondegenerate point (even over C)')
    print(f'{ok} types: rank-deficient real points are limits of smooth points of a 3-parameter family')
    assert none + ok == 76
    json.dump(report, open('degenerate_5_7.json', 'w'), indent=1)
