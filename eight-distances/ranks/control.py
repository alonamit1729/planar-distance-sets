"""Control of the search: the patterns that it must find because they come from actual sets.  Every m-point subset of the regular 16-gon
and 17-gon in which all points are on diameters, no four points cover the diameters, and no m - 11 points cover the pairs of
another rank has to be among the leaves in ranks-m.jsonl.      python3 control.py m [m ...]"""
import sys
from itertools import combinations
from leaves import canon, polygon_subsets, records
from thrackles import min_cover

for m in map(int, sys.argv[1:]):
    found = {canon(m, list(map(int, p))) for r in records(m) for p in r['patterns']}
    must = set(); P = list(combinations(range(m), 2))
    for c in polygon_subsets(m):
        G = [[p for p, x in zip(P, c) if x == r] for r in range(1, 9)]
        if len({v for e in G[7] for v in e}) == m and min_cover(G[7], m) >= 5 and all(min_cover(g, m) >= m - 10 for g in G[:7]):
            must.add(c)
    print(f'm = {m}: patterns that must occur {len(must)}, found among the leaves {len(must & found)}, other leaves {len(found - must)}', flush=True)
