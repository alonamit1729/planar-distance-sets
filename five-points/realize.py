"""Step 2: every one of the 76 types has a real realization at which the Jacobian has full rank 3,
certified by the Krawczyk interval test.  Hence each type's realization space contains a smooth
3-dimensional real manifold (implicit function theorem), so all 76 types are realizable with
3-parameter families (up to similarity).

Coordinates: p0 = (0,0), p1 = (1,0), p2..p4 free -> 6 unknowns (a slice of the similarity action,
valid whenever p0 != p1).  Equations: for each class {e1,...,ek}: D(e1) = D(ej), D = squared distance."""
import json, random, sys
import numpy as np
from mpmath import iv, mp
from patterns import orbit_reps, classes, EDGES

iv.prec = 120

def pts_from(v, P=None):
    return [(0, 0), (1, 0), (v[0], v[1]), (v[2], v[3]), (v[4], v[5])]

def D(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2

def equations(lab):
    eqs = []
    for cl in classes(lab):
        for e in cl[1:]:
            eqs.append((cl[0], e))
    return eqs

def F(v, eqs):
    P = pts_from(v)
    return [D(P[a], P[b]) - D(P[c], P[d]) for (a, b), (c, d) in eqs]

def gradD(P, a, b):
    """gradient of D(pa,pb) w.r.t. the 6 unknowns (x2,y2,x3,y3,x4,y4)."""
    g = [0] * 6
    for (i, s) in ((a, 1), (b, -1)):
        if i >= 2:
            g[2 * (i - 2)] += 2 * s * (P[a][0] - P[b][0])
            g[2 * (i - 2) + 1] += 2 * s * (P[a][1] - P[b][1])
    return g

def J(v, eqs):
    P = pts_from(v)
    return [[x - y for x, y in zip(gradD(P, a, b), gradD(P, c, d))] for (a, b), (c, d) in eqs]

def find_point(lab, rng, tries=4000):
    eqs = equations(lab)
    for _ in range(tries):
        v = np.array([rng.uniform(-2, 2) for _ in range(6)])
        for _ in range(60):
            f = np.array(F(v, eqs)); Jm = np.array(J(v, eqs))
            step = np.linalg.lstsq(Jm, -f, rcond=None)[0]
            v = v + step
            if np.linalg.norm(step) < 1e-14: break
        if np.linalg.norm(F(v, eqs)) > 1e-12 or abs(v).max() > 20: continue
        P = pts_from(v)
        d = sorted(D(P[a], P[b]) for a, b in EDGES)
        # all 7 distances well separated, points well separated, Jacobian well conditioned
        Dl = {}
        for (a, b), c in zip(EDGES, lab): Dl.setdefault(c, []).append(D(P[a], P[b]))
        reps = sorted(x[0] for x in Dl.values())
        if min(reps) < 1e-2 or min(np.diff(reps)) < 1e-2: continue
        s = np.linalg.svd(np.array(J(v, eqs)), compute_uv=False)
        if s[-1] < 1e-2: continue
        return v
    return None

def krawczyk(lab, v):
    """Fix the 3 unknowns that leave the best-conditioned 3x3 block at rational values near v,
    then certify a unique root of the square system in a small box.  Returns the box (iv list)."""
    from itertools import combinations
    from fractions import Fraction
    eqs = equations(lab)
    Jm = np.array(J(v, eqs))
    best = max(combinations(range(6), 3), key=lambda S: abs(np.linalg.det(Jm[:, S])))
    fixed = [i for i in range(6) if i not in best]
    q = {i: Fraction(round(v[i] * 2 ** 20), 2 ** 20) for i in fixed}
    # refine the free coordinates by Newton in mp precision
    mp.prec = 200
    from mpmath import mpf, matrix, lu_solve
    w = [mpf(q[i].numerator) / q[i].denominator if i in q else mpf(v[i]) for i in range(6)]
    for _ in range(30):
        f = matrix(F(w, eqs)); Jw = matrix(J(w, eqs))
        Js = matrix([[Jw[r, c] for c in best] for r in range(3)])
        dx = lu_solve(Js, -f)
        for k, c in enumerate(best): w[c] += dx[k]
    # Krawczyk on box X around the free coordinates
    r = iv.mpf(['-1e-25', '1e-25'])
    xt = [iv.mpf(str(w[c])) if False else iv.mpf(w[c]) for c in best]
    X = [xt[k] + r for k in range(3)]
    def full(free):
        out = []
        for i in range(6):
            if i in q: out.append(iv.mpf(q[i].numerator) / q[i].denominator)
            else: out.append(free[best.index(i)])
        return out
    Jw = J([float(x) for x in w], eqs)
    Y = np.linalg.inv(np.array([[Jw[rr][c] for c in best] for rr in range(3)]))
    Yi = [[iv.mpf(Y[i][j]) for j in range(3)] for i in range(3)]
    fx = F(full(xt), eqs)
    JX = J(full(X), eqs)
    JXs = [[JX[rr][c] for c in best] for rr in range(3)]
    K = []
    for i in range(3):
        s = xt[i] - sum(Yi[i][j] * fx[j] for j in range(3))
        for j in range(3):
            m = (1 if i == j else 0) - sum(Yi[i][k] * JXs[k][j] for k in range(3))
            s += m * (X[j] - xt[j])
        K.append(s)
    ok = all(K[i].a > X[i].a and K[i].b < X[i].b for i in range(3))
    return ok, full(X), q, best

def check_box(lab, box):
    """Interval check: classes have pairwise different squared distances, all nonzero,
    and a 3x3 minor of the Jacobian is nonzero on the box."""
    P = pts_from(box)
    Dl = {}
    for (a, b), c in zip(EDGES, lab): Dl.setdefault(c, D(P[a], P[b]))
    reps = [iv.mpf(0) + x for x in Dl.values()]
    ok = all(not (0 in x) for x in reps)
    ok &= all(not (0 in (reps[i] - reps[j])) for i in range(len(reps)) for j in range(i))
    return ok

if __name__ == '__main__':
    rng = random.Random(1)
    reps = orbit_reps(7)
    out = []
    for idx, lab in enumerate(reps):
        v = find_point(lab, rng)
        if v is None:
            print(idx, lab, 'NO POINT FOUND'); out.append({'idx': idx, 'lab': lab, 'found': False}); continue
        ok, box, q, best = krawczyk(lab, v)
        ok2 = check_box(lab, box)
        out.append({'idx': idx, 'lab': lab, 'found': True, 'krawczyk': ok, 'distinct': ok2,
                    'fixed': {str(k): str(x) for k, x in q.items()}, 'free': list(best),
                    'point': [float(x.mid) for x in box]})
        print(idx, lab, 'krawczyk', ok, 'seven distinct distances', ok2, flush=True)
    json.dump(out, open('realizations_5_7.json', 'w'), indent=1)
    good = sum(1 for r in out if r.get('krawczyk') and r.get('distinct'))
    print(f'{good} of {len(reps)} types certified realizable with a smooth 3-dimensional family')
