"""Cycles and other invariants of the graph G of shortest distances, for every set of the Fixed Distances table.

Per cell (n, d) and kind, writes cycles.json:
  girth             distribution of the girth of G (0 = no cycle)
  triangles         minimum, mean and maximum number of triangles, over the sets of girth 3
  rhombi, squares   4-cycles without a chord (in a penny graph these are rhombi with angles strictly between
                    60 and 120 degrees), and how many of them are squares, over the sets of girth 4
  min_degree, cut_vertex, and for n >= 2d: independence number and chromatic number (exact, by search)

Same input and the same exact splitting of the distances into classes as graphs.py.
Run: python3 cycles.py   (about two minutes)
"""
import collections, itertools, json, os
import numpy as np
from graphs import sets, classes, components, HERE


def girth(adj):
    n = len(adj); best = 0
    for s in range(n):
        dist = {s: 0}; par = {s: -1}; q = [s]
        for x in q:
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1; par[y] = x; q.append(y)
                elif par[x] != y:
                    c = dist[x] + dist[y] + 1
                    if best == 0 or c < best:
                        best = c
    return best


def alpha(adj):
    n = len(adj); nb = [sum(1 << y for y in adj[x]) for x in range(n)]

    def rec(cand):
        if not cand:
            return 0
        x = cand.bit_length() - 1
        rest = cand & ~(1 << x)
        if not (nb[x] & cand):
            return 1 + rec(rest)
        return max(rec(rest), 1 + rec(rest & ~nb[x]))
    return rec((1 << n) - 1)


def chromatic(adj):
    n = len(adj)
    if not any(adj):
        return 1
    for k in (2, 3, 4):
        col = [-1] * n

        def rec(i):
            if i == n:
                return True
            for c in range(min(k, i + 1)):
                if all(col[y] != c for y in adj[i] if y < i):
                    col[i] = c
                    if rec(i + 1):
                        return True
            col[i] = -1
            return False
        if rec(0):
            return k
    return 5


def main():
    S = collections.defaultdict(lambda: collections.defaultdict(list)); notes = []
    for n, d, dim, card, z, lab in sets():
        R, lo, hi = classes(z, d); A = R == 1
        adj = [[int(j) for j in np.nonzero(A[i])[0]] for i in range(n)]
        g = girth(adj); s = S['%d,%d,%d' % (n, d, dim)]
        s['girth'].append(g); s['min_degree'].append(min(map(len, adj)))
        if g == 3:
            s['triangles'].append(sum(1 for i in range(n) for j in adj[i] if j > i for k in adj[j] if k > j and A[i, k]))
        if g == 4:
            rh = sq = 0; seen = set()
            for i, k in itertools.combinations(range(n), 2):
                if not A[i, k]:
                    for j, l in itertools.combinations([j for j in adj[i] if A[j, k]], 2):
                        key = frozenset((i, j, k, l))
                        if not A[j, l] and key not in seen:
                            seen.add(key); rh += 1; sq += abs(abs(z[i] - z[k]) - abs(z[j] - z[l])) < 1e-7
            s['rhombi'].append(rh); s['squares'].append(int(sq))
            if n >= 2 * d - 1:
                notes.append('girth 4, n >= 2d-1: (%d,%d) card %d: %d rhombi, %d squares: %s' % (n, d, card, rh, sq, lab[:70]))
        if g >= 5 and n >= 2 * d - 1 or (g == 0 and n >= 2 * d - 1):
            notes.append('girth %d, n >= 2d-1: (%d,%d) card %d: %s' % (g, n, d, card, lab[:70]))
        comp = components(A)
        cut = False
        if len(comp) == 1 and n > 2:
            for v in range(n):
                keep = [i for i in range(n) if i != v]
                if len(components(A[np.ix_(keep, keep)])) > 1:
                    cut = True; break
        s['connected'].append(len(comp) == 1); s['two_connected'].append(len(comp) == 1 and not cut)
        if n >= 2 * d:
            s['alpha'].append(alpha(adj)); s['chromatic'].append(chromatic(adj))
    out = {}
    for k, s in sorted(S.items(), key=lambda kv: tuple(map(int, kv[0].split(',')))):
        o = {'sets': len(s['girth']), 'girth': dict(sorted(collections.Counter(s['girth']).items())),
             'min_degree': dict(sorted(collections.Counter(s['min_degree']).items())),
             'connected': int(sum(s['connected'])), 'two_connected': int(sum(s['two_connected']))}
        for key in ('triangles', 'rhombi', 'squares'):
            if s[key]:
                o[key] = [int(min(s[key])), round(float(np.mean(s[key])), 2), int(max(s[key]))]
        for key in ('alpha', 'chromatic'):
            if s[key]:
                o[key] = dict(sorted(collections.Counter(s[key]).items()))
        out[k] = o
    json.dump(out, open(os.path.join(HERE, 'cycles.json'), 'w'), indent=1)
    open(os.path.join(HERE, 'cycles-special.txt'), 'w').write('\n'.join(sorted(notes)) + '\n')


if __name__ == '__main__':
    main()
