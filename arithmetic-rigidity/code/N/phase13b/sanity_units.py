# N phase 13b sanity check of the certified S_+ bounds against actual t = u + 1/u:
# monic integer polynomials of degree g=e+l with e roots in (-2,2) and l roots > 2; minimise sum_j arcosh(t_j/2).
import numpy as np, itertools, sys
def scan(g, e, ranges):
    best = []
    grids = np.meshgrid(*[np.arange(a, b + 1) for a, b in ranges], indexing="ij")
    C = np.stack([x.ravel() for x in grids], axis=1).astype(float); n = len(C)
    for s in range(0, n, 400000):
        c = C[s:s + 400000]; m = len(c)
        M = np.zeros((m, g, g)); 
        for i in range(1, g): M[:, i, i - 1] = 1
        for i in range(g): M[:, i, g - 1] = -c[:, g - 1 - i]
        r = np.linalg.eigvals(M)
        ok = np.max(np.abs(r.imag), axis=1) < 1e-7
        r = np.sort(r.real, axis=1)
        ins = np.sum(np.abs(r) < 2, axis=1); outs = np.sum(r > 2, axis=1)
        ok &= (ins == e) & (outs == g - e)
        S = np.sum(np.where(r > 2, np.arccosh(np.maximum(r, 2) / 2), 0), axis=1)
        for i in np.nonzero(ok)[0]:
            best.append((S[i], [1] + [int(v) for v in c[i]]))
    best.sort()
    import sympy; x=sympy.symbols('x'); out=[]
    for S,c in best:
        if sympy.Poly(c,x).is_irreducible: out.append((round(float(S),4),c))
        if len(out)==3: break
    return out
print("(e,l)=(2,1), certified S_+ = 0.3067:", scan(3, 2, [(-8, 2), (-12, 12), (-12, 12)]))
print("(e,l)=(1,2), certified S_+ (l=2):", scan(3, 1, [(-10, -2), (-5, 30), (-30, 20)]))
print("(e,l)=(2,2), certified S_+ = 1.0602:", scan(4, 2, [(-9, -1), (-12, 25), (-30, 40), (-40, 40)]))
print("(e,l)=(1,3), certified S_+ = 2.4810:", scan(4, 1, [(-12, -4), (0, 50), (-100, 20), (-60, 60)]))
