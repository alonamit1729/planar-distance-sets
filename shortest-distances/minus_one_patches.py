"""The best lattice sets of lattice_best.json (3 <= d <= 48) with one point removed, and with two for d <= 24:
is the rest one patch of triangles of its two shortest distances (Section 6 of the note)?  Exact.

Run: python3 minus_one_patches.py   (a few minutes; output minus_one_patches.log)
"""
import collections, itertools, json
best = json.load(open('lattice_best.json'))


def nrm(a, b):
    dx, dy = a[0] - b[0], a[1] - b[1]
    return dx * dx - dx * dy + dy * dy


def find(par, x):
    while par[x] != x:
        par[x] = par[par[x]]; x = par[x]
    return x


def onepatch(Q, k):
    n = len(Q); vals = sorted({nrm(a, b) for a, b in itertools.combinations(Q, 2)})[:k]
    nb = [[j for j in range(n) if j != i and nrm(Q[i], Q[j]) in vals] for i in range(n)]
    T = set()
    for i in range(n):
        for a, b in itertools.combinations(nb[i], 2):
            if nrm(Q[a], Q[b]) in vals and \
                    (Q[a][0] - Q[i][0]) * (Q[b][1] - Q[i][1]) != (Q[a][1] - Q[i][1]) * (Q[b][0] - Q[i][0]):
                T.add(tuple(sorted((i, a, b))))
    T = sorted(T); par = list(range(len(T))); seen = {}
    for a, t in enumerate(T):
        for e in itertools.combinations(t, 2):
            if e in seen:
                par[find(par, a)] = find(par, seen[e])
            else:
                seen[e] = a
    cl = collections.defaultdict(set)
    for a, t in enumerate(T):
        cl[find(par, a)].update(t)
    return max((len(c) for c in cl.values()), default=0) == n


with open('minus_one_patches.log', 'w') as out:
    for r in (1, 2):
        c = collections.Counter(); bad = set()
        for key in sorted(best, key=int):
            if r == 2 and int(key) > 24:
                continue
            P = [tuple(p) for p in best[key]['points']]
            for rem in itertools.combinations(P, r):
                Q = [p for p in P if p not in rem]
                c['subsets'] += 1
                if onepatch(Q, 2):
                    c['one patch of the two shortest distances'] += 1
                else:
                    bad.add((int(key), len(Q)))
        line = f"{r} point(s) removed: {dict(c)}; not one patch (d of the best set, n): {sorted(bad)}"
        print(line, flush=True); out.write(line + '\n')
