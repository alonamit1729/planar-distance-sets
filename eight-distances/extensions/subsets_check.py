"""The n-point subsets of H2 (n = 11, 12) with at most seven distances, up to similarity, are exactly the listed sets that extend
to nineteen points.  Tests the lists and extend.py against each other.   python3 subsets_check.py n"""
import json, os, sys
from itertools import combinations
import extend as E
from fractions import Fraction as F
n = int(sys.argv[1])
H2 = sorted((a, b) for a in range(-2, 3) for b in range(-2, 3) if abs(a + b) <= 2)
at = {p: i for i, p in enumerate(H2)}
norm = lambda p, q: (p[0] - q[0]) ** 2 + (p[0] - q[0]) * (p[1] - q[1]) + (p[1] - q[1]) ** 2
D = [[1 << norm(p, q) for q in H2] for p in H2]
group, rot = [], lambda p: (-p[1], p[0] + p[1])
for f in (lambda p: p, lambda p: (p[1], p[0])):
    q = {p: f(p) for p in H2}
    for _ in range(6):
        group.append([at[q[p]] for p in H2]); q = {p: rot(v) for p, v in q.items()}
seen, mine = set(), set()
for S in combinations(range(19), n):
    m = 0
    for i, j in combinations(S, 2):
        m |= D[i][j]
    if m.bit_count() > 7 or S in seen:
        continue
    seen.update(tuple(sorted(g[i] for i in S)) for g in group)
    mine.add(E.exact_shape(E.fd.Configuration([(F(H2[i][0]), F(H2[i][1])) for i in S], F(1), F(1), F(1, 2))))
res = json.load(open(os.path.join(E.HERE, f'extend-{n}-19.json')))['sets']
C = E.cores(n)
assert [r['set'] for r in res] == [name for name, _ in C]            # same order; names of lattice sets repeat, so go by position
assert all(r['distances'] == len(c.distances()) for r, (_, c) in zip(res, C))
theirs = {E.exact_shape(c) for r, (_, c) in zip(res, C) if r['largest'] == 19}
print(f'subsets of H2, {n} points, at most 7 distances, up to similarity:', len(mine), ' sets extending to 19:', len(theirs), ' the same:', mine == theirs)
