"""Persistent direct motions of the example flexes, and whether they turn (Theorem 6 of the note).
For a set P(t1) list every direct isometry g(z) = u z + s with at least 3 matches g(p_i) = p_k; keep the match set
S = {(i,k)} as index pairs, recompute u from S at a second time t2 and report the largest S whose u changes.
Run: python3 turning.py   (about 30 s)."""
import itertools, random, cmath
from collections import defaultdict
from families import *
def motions(P, tol=8):
    seg = defaultdict(list)
    for i, j in itertools.permutations(range(len(P)), 2):
        seg[round(abs(P[i]-P[j])**2, tol)].append((i, j))
    M = defaultdict(set)
    for L in seg.values():
        for (i, j), (k, l) in itertools.product(L, L):
            u = (P[l]-P[k])/(P[j]-P[i]); s = P[k]-u*P[i]
            key = (round(u.real, tol), round(u.imag, tol), round(s.real, tol), round(s.imag, tol))
            M[key].add((i, k)); M[key].add((j, l))
    return [S for S in M.values() if len(S) >= 3]
def report(name, F):
    random.seed(2); t1, t2 = random.uniform(.2, .9), random.uniform(.2, .9)
    P1, P2 = F(t1), F(t2)
    best_turn, best_fixed, nturn = 0, 0, 0
    for S in motions(P1):
        (i, k), (j, l) = list(S)[:2]
        u1 = (P1[l]-P1[k])/(P1[j]-P1[i]); u2 = (P2[l]-P2[k])/(P2[j]-P2[i])
        ok = all(abs(P2[b] - (u2*(P2[a]-P2[i]) + P2[k])) < 1e-7 for a, b in S)   # S persists at t2
        assert ok, 'match set not persistent'
        if abs(u1-u2) > 1e-9: best_turn = max(best_turn, len(S)); nturn += 1
        else: best_fixed = max(best_fixed, len(S))
    print(f'{name}: n={len(P1)}, motions with >=3 matches: largest non-turning {best_fixed}, turning ones {nturn}, largest turning {best_turn}')
report('two 9-gons', polygons(9))
report('two 12-gons', polygons(12))
report('T + t iT', nine)
report('three discs, R^2=7', three_discs(7))
report('disc + point, R^2=12', disc_and_point(12))
report('disc + point, R^2=21', disc_and_point(21))
