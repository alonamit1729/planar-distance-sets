"""The numbers of completions found by extend.py, counted again inside the final sets with integers only.  Standard library.

For every n-point subset S (n = 11, 12) with at most seven distances of the hexagon H2, or of an 18-point set, normalise S by the
symmetries of the lattice and translations.  Each symmetry that attains the least image Y maps the final set to a completion of Y.  Y has
two points at distance 1 (checked), so every similarity between two such sets is an isometry of the lattice and is among the ones used.
So the totals are lower bounds for the numbers of completions.  extend.py finds exactly these numbers, hence nothing else.

This is the count proposed by ChatGPT Astra in its referee report of 25 December 2026, programmed separately.   python3 count_check.py   (20 s)"""
import json, os
from collections import Counter, defaultdict
from itertools import combinations

R = range(-2, 3)
H2 = tuple((a, b) for a in R for b in R if -2 <= a + b <= 2)
P = tuple((a, b) for a in R for b in R if -1 <= a + b <= 3)


def norm(p, q):
    a, b = p[0] - q[0], p[1] - q[1]
    return a * a + a * b + b * b


def images(X):
    """The images of the tuple X under the twelve symmetries of the lattice that fix 0."""
    for _ in range(6):
        yield X
        yield tuple((b, a) for a, b in X)
        X = tuple((-b, a + b) for a, b in X)


def completions(finals, n):
    out = defaultdict(set)
    for X in finals:
        ims = list(images(X)); D = [[1 << norm(p, q) for q in X] for p in X]
        for S in combinations(range(len(X)), n):
            m = 0
            for i, j in combinations(S, 2):
                m |= D[i][j]
            if m.bit_count() > 7:
                continue
            assert m & 2
            best = None
            for im in ims:
                u, v = min(im[i] for i in S)
                Y = tuple(sorted((im[i][0] - u, im[i][1] - v) for i in S))
                if best is None or Y < best:
                    best, whole = Y, []
                if Y == best:
                    whole.append(frozenset((a - u, b - v) for a, b in im))
            out[best].update(whole)
    return out


for n, N, finals in ((12, 19, [H2]), (11, 19, [H2]), (11, 18, [tuple(p for p in H2 if p != q) for q in H2] + [P])):
    c = completions(finals, n)
    mine = Counter(map(len, c.values()))
    res = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f'extend-{n}-{N}.json')))['sets']
    theirs = Counter(r['completions'] for r in res if r['completions'])
    print(f'{n} -> {N}: {len(c)} sets, {sum(map(len, c.values()))} completions; sets by number of completions {sorted(mine.items())}; extend.py the same: {mine == theirs}', flush=True)
