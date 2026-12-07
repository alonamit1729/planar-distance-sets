"""Numerical test of REAL realizability of a pattern (edge colouring of K_n).

Unknowns: points p_2..p_{n-1} in R^2, with p_0 = (0,0), p_1 = (1,0) (so the colour of the pair (0,1)
has squared length 1).  Equations: within each colour class all squared lengths are equal to the
first one of the class.  Levenberg-Marquardt from random starts; a start succeeds if the residual is
below 1e-11, every squared length is above 1e-6 and the class values differ pairwise by more than
1e-6 (relative).  Success = a real configuration with this pattern was found (up to rounding).
Failure after all starts = none found (not a proof that none exists).
"""
import itertools, numpy as np
from scipy.optimize import least_squares

def _setup(n, col):
    E = list(itertools.combinations(range(n), 2))
    k = max(col) + 1
    cls = [[] for _ in range(k)]
    for e, c in zip(E, col):
        cls[c].append(e)
    eqs = []
    for c in range(k):
        r = cls[c][0]
        for e in cls[c][1:]:
            eqs.append((e, r))
    if col[0] != 0 or True:
        pass
    return E, cls, eqs

def realize(n, col, starts=30, rng=None, return_points=False):
    rng = rng or np.random.default_rng()
    E, cls, eqs = _setup(n, col)
    m = 2 * (n - 2)
    I = np.array([[a, b, c, d] for (a, b), (c, d) in eqs], dtype=int).reshape(-1, 4)
    def pts(x):
        P = np.zeros((n, 2)); P[1, 0] = 1.0; P[2:] = x.reshape(-1, 2); return P
    def F(x):
        P = pts(x)
        if len(I) == 0: return np.zeros(1)
        d1 = ((P[I[:, 0]] - P[I[:, 1]]) ** 2).sum(1); d2 = ((P[I[:, 2]] - P[I[:, 3]]) ** 2).sum(1)
        return d1 - d2
    for s in range(starts):
        x0 = rng.normal(size=m) * (1.0 + s % 3)
        try:
            r = least_squares(F, x0, method='lm' if len(I) >= m else 'trf', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=2000)
        except Exception:
            continue
        x = r.x
        if np.abs(F(x)).max() > 1e-11: continue
        P = pts(x); scale = np.abs(P).max()
        P = P / scale
        vals = np.array([((P[c[0][0]] - P[c[0][1]]) ** 2).sum() for c in cls])
        allv = [((P[a] - P[b]) ** 2).sum() for a, b in E]
        if min(allv) < 1e-6: continue
        sv = np.sort(vals)
        if len(sv) > 1 and (np.diff(sv) / sv[1:]).min() < 1e-6: continue
        return (True, P) if return_points else True
    return (False, None) if return_points else False
