"""Distinct distance patterns (up to renumbering points and renaming distances) among all subsets with
exactly D distances found by enum7 in every source; per n.  usage: python3 union.py NMIN NMAX"""
import json, glob, os, sys, itertools, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from cyclo import Ring
from patlib import canon, rgf
nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
pats = collections.defaultdict(set); src = collections.defaultdict(collections.Counter)
for fn in sorted(glob.glob(f'out/*_{nmin}_{nmax}.txt')):
    name = os.path.basename(fn).rsplit('_', 2)[0]
    if not os.path.exists(f'out/{name}.pts.json'): continue   # run not finished
    m = json.load(open(f'out/{name}.pts.json')); K = Ring(m['M']); P = m['pts']
    cache = {}
    def key(i, j):
        if (i, j) not in cache: cache[(i, j)] = tuple(K.norm2(K.sub(P[i], P[j])))
        return cache[(i, j)]
    for line in open(fn):
        a = list(map(int, line.split())); n, S = a[0], a[1:]
        if len(S) != n: continue                      # a line cut off by a timeout
        col = rgf([key(S[i], S[j]) for i, j in itertools.combinations(range(n), 2)])
        c = canon(n, col)
        if c not in pats[n]: pats[n].add(c); src[n][name] += 1
out = {n: len(pats[n]) for n in sorted(pats)}
print(out)
json.dump({'counts': out, 'top_sources': {n: src[n].most_common(5) for n in src}}, open(f'union_{nmin}_{nmax}.json', 'w'), indent=1)
json.dump({n: sorted(map(list, pats[n])) for n in pats if n >= 12}, open(f'patterns_ge12.json', 'w'))
