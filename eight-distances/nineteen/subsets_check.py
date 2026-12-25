"""The 13-point subsets of H2 with at most seven distances, up to similarity, are exactly the sets of extend13.json
that reach nineteen points.  Tests the list of 13-point sets and the extension program against each other."""
import json, os
from itertools import combinations
import extend13 as E

norm = lambda p, q: (p[0] - q[0]) ** 2 + (p[0] - q[0]) * (p[1] - q[1]) + (p[1] - q[1]) ** 2
turn, flip = (lambda p: (-p[1], p[0] + p[1])), (lambda p: (p[1], p[0]))
group = []
for f in (lambda p: p, flip):
    for k in range(6):
        def g(p, f=f, k=k):
            p = f(p)
            for _ in range(k):
                p = turn(p)
            return p
        group.append(g)
assert all({g(p) for p in E.H2} == set(E.H2) for g in group)
seen, reps = set(), []
for S in combinations(sorted(E.H2), 13):
    if S in seen:
        continue
    seen.update(tuple(sorted(map(g, S))) for g in group)
    if len({norm(p, q) for p, q in combinations(S, 2)}) <= 7:
        reps.append(S)


def key(c):
    D = sorted(c.distances())
    return tuple(d / D[0] for d in D), E.shape(c)


mine = {key(E.lattice_conf(S)) for S in reps}
res = {r['set']: r for r in json.load(open(os.path.join(E.HERE, 'extend13.json')))}
theirs = {key(c) for name, c in E.cores() if res[name]['largest'] == 19}
print('subsets of H2, 13 points, at most 7 distances, up to similarity:', len(mine))
print('13-point sets that extend to 19 points:', len(theirs), ' the same:', mine == theirs)
