"""Hypothesis of the proposition "Patches of two classes" (Section 6 of the note) on the rigid sets of the table
with n >= 2d - 1.

Take the nondegenerate triangles of X all of whose sides have the shortest or the second shortest distance, and
join two of them when they share a side.  The proposition: if one connected cluster of these triangles covers X,
the configurations near X that keep the pairs of the two shortest classes equal form at most a one-parameter
family.  The program counts the sets that are covered.

Input and requirements as for graphs.py.   Run: python3 patches2.py   (seconds; output patches2.log)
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
    diam = abs(z[:, None] - z[None, :]).max()
    T = [t for t in itertools.combinations(range(n), 3)
         if R[t[0], t[1]] <= 2 and R[t[0], t[2]] <= 2 and R[t[1], t[2]] <= 2
         and abs(((z[t[1]] - z[t[0]]).conjugate() * (z[t[2]] - z[t[0]])).imag) > 1e-6 * diam ** 2]
    par = list(range(len(T))); seen = {}
    for k, t in enumerate(T):
        for e in itertools.combinations(t, 2):
            if e in seen:
                par[find(par, k)] = find(par, seen[e])
            else:
                seen[e] = k
    cl = collections.defaultdict(set)
    for k, t in enumerate(T):
        cl[find(par, k)].update(t)
    cov = max((len(v) for v in cl.values()), default=0) == n
    st[n - 2 * d]['rigid sets'] += 1; st[n - 2 * d]['covered by one patch'] += cov
with open('patches2.log', 'w') as f:
    for k in sorted(st):
        line = f"n - 2d = {k:+d}: " + ', '.join(f"{a}: {b}" for a, b in st[k].items())
        print(line); f.write(line + '\n')
