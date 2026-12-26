"""Fourteen points, m = 7, and the points on diameters form the regular heptagon R (radius 1, three distances d1 < d2 < D).   python3 seven.py

Let Q be the other seven points; together they have at most five new distances, and D is not a distance of any of them (all diameters are in R).
All bisectors of two vertices pass through the centre.  So a point q that is on no axis of R has seven different distances to R.
(A) If Q has such a point q, its distances are d1, d2 and five new ones: q is in a finite list, and no further new distance can occur.
(B) Otherwise at least six points of Q are on axes and not the centre.  At signed distance t from the centre (positive towards the vertex) such a point has the
    four squared distances V(t) = {1 + t^2 - 2 t c_i}, c_i = cos(2 pi i / 7), i = 0..3.
  (i)   One of them is old: finitely many t.
  (ii)  All are new for every such point, and two of the points have t != t'.  Then V(t) and V(t') have at least three common values, since there are at most
        five: t^2 - 2 t c_i = t'^2 - 2 t' c_j for three pairs (i, j).  Subtracting two of them gives t' = rho t with rho = (c_i - c_k)/(c_j - c_l), and
        t = 2 (c_i - rho c_j)/(1 - rho^2).  Here rho^2 != 1, because t' != t and no two of the c_i have sum zero (for rho = -1 the equation reads c_i = -c_j).
  (iii) All have the same t.  They are six or seven vertices of a regular heptagon of radius |t|, which have the distances |t| d1, |t| d2, |t| D; at most
        one of them is not in V(t) and not old, so |t| d1 or |t| d2 is: finitely many t.
In (A) and (B) the remaining points are found with curves.fill, for R and q together."""
import math, sys
import numpy as np
import curves as C
c = [math.cos(2 * math.pi * i / 7) for i in range(4)]; R = np.array([[math.cos(2 * math.pi * i / 7), math.sin(2 * math.pi * i / 7)] for i in range(7)])
d = [math.sqrt(2 - 2 * c[i]) for i in (1, 2, 3)]


def quadratic(a, b, e):
    """Real roots of a t^2 + b t + e."""
    if abs(a) < 1e-9: return [-e / b] if abs(b) > 1e-9 else []
    D = b * b - 4 * a * e; assert abs(D) > 1e-9 or D == 0
    return [(-b + s * math.sqrt(D)) / (2 * a) for s in (1, -1)] if D >= 0 else []


def main():
    T = [t for i in range(4) for x in d[:2] for t in quadratic(1, -2 * c[i], 1 - x * x)]; n1 = len(T)                                  # (i)
    for i in range(4):
        for k in range(4):
            for j in range(4):
                for l in range(4):
                    if i != k and j != l:
                        rho = (c[i] - c[k]) / (c[j] - c[l])
                        if abs(rho * rho - 1) > 1e-9: T.append(2 * (c[i] - rho * c[j]) / (1 - rho * rho))
                        else: assert abs(c[i] - rho * c[j]) > 1e-9 or rho > 0
    n2 = len(T)
    for x in d[:2]:
        for i in range(4): T += quadratic(1 - x * x, -2 * c[i], 1)                                                                       # t^2 x^2 in V(t)
        T += [s * y / x for y in d[:2] for s in (1, -1)]                                                                                 # |t| x old
    T = [t for t in T if abs(t) > 1e-9]; W = []
    for t in T: W.append(np.array([t, 0.0]))
    F = []
    for j in range(1, 7):                                                                                                               # |q v_0| = d1, |q v_j| = d2
        u = R[j] - R[0]; e = np.hypot(*u); u = u / e; n = np.array([-u[1], u[0]]); x = (d[0] ** 2 - d[1] ** 2 + e * e) / (2 * e); h = d[0] ** 2 - x * x
        assert abs(h) > 1e-9
        if h > 0: F += [R[0] + x * u + s * math.sqrt(h) * n for s in (1, -1)]
    W += F; total = best = tried = 0; hits = []
    for q in W:
        r = np.hypot(*(R - q).T)
        if r.max() > d[2] + C.TOL or r.min() < C.TOL: continue
        P = np.vstack([R, q]); old = sorted(d); w = C.spread(r, old); k = len(w)
        if k > 8: continue
        # curves.candidates takes the last entry of `old` as the diameter; pairs among 2b + 2 of the 8 points
        old = sorted(w); assert abs(old[-1] - d[2]) < 1e-9 and 2 * (8 - k) + 2 <= 8
        tried += 1; cand, b, h = C.fill(P, old, 8 - k, 6); best = max(best, b); total = max(total, cand); hits += h
    print('positions of the first point', len(T), '+', len(F), 'admissible', tried, 'candidates at most', total, 'largest number added', best, 'sets', len(hits))


if __name__ == '__main__': main()
