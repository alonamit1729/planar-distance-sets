"""The hypothesis of the proposition "Two classes, for pieces of the triangular lattice" (Section 6 of the note),
tested on the triangular-lattice sets with 8 distances and 14 to 17 points.

Hypothesis: the graph G of the unit distances is connected; the graph on the edges of G in which two edges are
linked when they share a point and enclose 60 or 120 degrees is connected; and the set contains a unit rhombus.
The proposition says that the set is then isolated, up to similarity, among the configurations in which the pairs
at distance 1 stay equal and the pairs at distance sqrt(3) stay equal.  The program counts the sets with the
hypothesis and compares with the exact first-order test of class_rigidity_exact.py for the two shortest classes.

Run: python3 linked_edges.py      (standard library; seconds; output linked_edges.log)
"""
import json, os, sys
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
RANKS = os.path.join(HERE, '..', 'eight-distances', 'ranks')
sys.path.insert(0, RANKS)
import rigid  # noqa: E402


def jacobian(model, P, allowed):
    first = {}
    for i, j in combinations(range(len(P)), 2):
        k = model.key(P[i], P[j])
        if k not in allowed:
            continue
        g, h = model.gradient(P[i], P[j])
        row = [0] * (2 * len(P))
        row[2*i:2*i+2], row[2*j:2*j+2] = (g, h), (-g, -h)
        if k in first:
            yield [x - y for x, y in zip(row, first[k])]
        else:
            first[k] = row


def determines(model, P, keys, S):
    N = len(P)
    return rigid.rank(jacobian(model, P, {keys[r] for r in S}), model.p, 2 * N - 4) == 2 * N - 4


def classes(parent):
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    return find


def hypothesis(P):
    key = lambda s, t: (s[0] - t[0])**2 + (s[0] - t[0]) * (s[1] - t[1]) + (s[1] - t[1])**2
    n = len(P)
    E = [(i, j) for i, j in combinations(range(n), 2) if key(P[i], P[j]) == 1]
    par = list(range(n)); f = classes(par)
    for i, j in E:
        par[f(i)] = f(j)
    if len({f(i) for i in range(n)}) > 1:
        return False
    pe = list(range(len(E))); g = classes(pe)
    for a, b in combinations(range(len(E)), 2):
        s = set(E[a]) & set(E[b])
        if len(s) == 1:
            u = s.pop(); v = (set(E[a]) - {u}).pop(); w = (set(E[b]) - {u}).pop()
            if key(P[v], P[w]) in (1, 3):
                pe[g(a)] = g(b)
    if len({g(a) for a in range(len(E))}) > 1:
        return False
    Es = set(E) | {(j, i) for i, j in E}
    return any(sum(1 for a in range(n) if (a, b) in Es and (a, c) in Es) == 2 for b, c in E)


for N in (17, 16, 15, 14):
    count = hyp = det = both_fail = 0
    for ratios, ranks, name in json.load(open(os.path.join(RANKS, f'sets-{N}.json'))):
        if 'triangular' not in name:
            continue
        model, keys = rigid.model_and_keys(ratios, name)
        assert keys[:2] == [1, 3]
        R = [[None] * N for _ in range(N)]
        for (i, j), r in zip(combinations(range(N), 2), ranks):
            R[i][j] = R[j][i] = r
        P = rigid.rebuild(model, keys, R)
        h = hypothesis(P); d = determines(model, P, keys, (0, 1))
        count += 1; hyp += h; det += d; both_fail += h and not d
    print(f'{N} points: {count} triangular-lattice sets; hypothesis of the proposition holds for {hyp}; the two '
          f'shortest classes determine the set to first order (exact) for {det}; hypothesis without that: {both_fail}')
