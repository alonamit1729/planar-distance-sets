"""Hypothesis of the proposition "Chains" (Section 6 of the note) on the rigid sets of the table with n >= 2d - 1.

G = graph of the shortest distance.  Two edges of G are linked if they share a point and their other ends are at
the shortest or the second shortest distance.  The proposition: if G is connected and the linking is connected,
the configurations near X that keep the pairs of the two shortest classes equal form at most a one-parameter
family, parametrised by the ratio of the two lengths.

Input and requirements as for graphs.py.   Run: python3 chains.py   (seconds; output chains.log)
"""
import collections, itertools
from graphs import sets, classes


def find(par, x):
    while par[x] != x:
        par[x] = par[par[x]]; x = par[x]
    return x


st = collections.defaultdict(collections.Counter)
for n, d, dim, card, z, label in sets():
    if dim != 0 or n < 2 * d - 1:
        continue
    R, lo, hi = classes(z, d)
    E = [(i, j) for i in range(n) for j in range(i + 1, n) if R[i, j] == 1]
    par = list(range(n))
    for i, j in E:
        par[find(par, i)] = find(par, j)
    conn = len({find(par, i) for i in range(n)}) == 1
    pe = list(range(len(E)))
    for a, b in itertools.combinations(range(len(E)), 2):
        s = set(E[a]) & set(E[b])
        if len(s) == 1:
            u = s.pop(); v = (set(E[a]) - {u}).pop(); w = (set(E[b]) - {u}).pop()
            if R[v, w] in (1, 2):
                pe[find(pe, a)] = find(pe, b)
    link = len({find(pe, a) for a in range(len(E))}) == 1
    off = n - 2 * d
    st[off]['rigid sets'] += 1; st[off]['G connected'] += conn; st[off]['G connected and linking connected'] += conn and link
with open('chains.log', 'w') as f:
    for k in sorted(st):
        line = f"n - 2d = {k:+d}: " + ', '.join(f"{a}: {b}" for a, b in st[k].items())
        print(line); f.write(line + '\n')
