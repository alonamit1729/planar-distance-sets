"""The 18-point sets of extend.py (11 -> 18) compared with a direct search: all 18-point sets with squared distances in
{1, 3, 4, 7, 9, 12, 13, 16}, by distances alone.  Prints lattice coordinates (a, b) for a + b w, w = exp(i pi/3)."""
import json, os
from itertools import combinations
import extend as E
F = E.Fraction
found = E.fd.sets_with_distances([1, 3, 4, 7, 9, 12, 13, 16], 18)
direct = {E.exact_shape(c): c for c in found.values()}
data = json.load(open(os.path.join(E.HERE, 'extend-11-18.json')))
listed = {(tuple(r), tuple(p)) for r, (_, p, _) in zip(data['exact_ratios'], data['shapes'])}
print('direct search:', len(direct), ' extend.py:', len(listed), ' the same:', {(tuple(map(E.ratio_text, r)), p) for r, p in direct} == listed)
H2 = E.fd.Configuration([(F(a), F(b)) for a in range(-2, 3) for b in range(-2, 3) if abs(a + b) <= 2], F(1), F(1), F(1, 2))
sub = {E.exact_shape(E.sub(H2, [i for i in range(19) if i != j])): H2.points[j] for j in range(19)}
for s, c in direct.items():
    if s in sub:
        print('H2 minus', tuple(map(int, sub[s])))
    else:
        print('not in H2:', c.A, c.B, c.C, sorted((str(x), str(y)) for x, y in c.points))
        import collections
        print('   multiplicities', dict(sorted(collections.Counter(int(c.d2(p, q)) for p, q in combinations(c.points, 2)).items())))
