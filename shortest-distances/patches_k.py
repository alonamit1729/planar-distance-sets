"""Patches of triangles with sides in the k shortest distances, k = 1, 2, 3, 4, on the rigid sets of the table
with n >= 2d - 3 (Section 6 of the note).

A patch is a set of nondegenerate triangles of X, all sides among the k shortest distances, connected through
common sides.  If one patch covers X, the configurations near X that keep the pairs of each of the k classes
equal form at most a (k-1)-parameter family up to similarity (the ratios of the k lengths).  For each value of
n - 2d the program counts the sets covered by one patch, for each k.

Input and requirements as for graphs.py.   Run: python3 patches_k.py   (about a minute; output patches_k.log)
"""
import collections, itertools
from graphs import sets, classes


def find(par, x):
    while par[x] != x:
        par[x] = par[par[x]]; x = par[x]
    return x


def covered(z, R, k):
    n = len(z)
    diam = abs(z[:, None] - z[None, :]).max()
    T = [t for t in itertools.combinations(range(n), 3)
         if R[t[0], t[1]] <= k and R[t[0], t[2]] <= k and R[t[1], t[2]] <= k
         and abs(((z[t[1]] - z[t[0]]).conjugate() * (z[t[2]] - z[t[0]])).imag) > 1e-6 * diam ** 2]
    par = list(range(len(T))); seen = {}
    for a, t in enumerate(T):
        for e in itertools.combinations(t, 2):
            if e in seen:
                par[find(par, a)] = find(par, seen[e])
            else:
                seen[e] = a
    cl = collections.defaultdict(set)
    for a, t in enumerate(T):
        cl[find(par, a)].update(t)
    return max((len(v) for v in cl.values()), default=0) == n


st = collections.defaultdict(collections.Counter)
for n, d, dim, card, z, label in sets():
    if dim != 0 or n < 2 * d - 3:
        continue
    R, lo, hi = classes(z, d)
    c = st[n - 2 * d]; c['rigid sets'] += 1
    for k in (1, 2, 3, 4):
        c[f'k={k}'] += covered(z, R, k)
with open('patches_k.log', 'w') as f:
    for off in sorted(st):
        line = f"n - 2d = {off:+d}: " + ', '.join(f"{a}: {b}" for a, b in st[off].items())
        print(line); f.write(line + '\n')
