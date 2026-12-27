"""The best lattice sets of lattice_best.json (3 <= d <= 48) with one, two or three points removed: does the shortest
class alone determine the rest, and do the two shortest classes?  (Section 6 of the note.)
Floating-point ranks as in subsets_2d2.py.  Two points are removed only for d <= 24, three only for 5 <= d <= 16.

Run: python3 minus_one.py   (a few minutes; output minus_one.log)
"""
import collections, itertools, json
import numpy as np
best = json.load(open('lattice_best.json'))


def nrm(a, b):
    dx, dy = a[0] - b[0], a[1] - b[1]
    return dx * dx - dx * dy + dy * dy


def det(Q, k):
    n = len(Q); vals = sorted({nrm(a, b) for a, b in itertools.combinations(Q, 2)})[:k]
    rows = []
    for i, j in itertools.combinations(range(n), 2):
        v = nrm(Q[i], Q[j])
        if v in vals:
            dx, dy = Q[i][0] - Q[j][0], Q[i][1] - Q[j][1]; row = [0] * (2 * n + k)
            row[2 * i], row[2 * i + 1], row[2 * j], row[2 * j + 1] = 2 * dx - dy, dy, -(2 * dx - dy), -dy
            row[2 * n + vals.index(v)] = -1; rows.append(row)
    s = np.linalg.svd(np.array(rows, float), compute_uv=False)
    return int((s > 1e-8 * s[0]).sum()) == 2 * n + k - 4


tot = collections.defaultdict(collections.Counter); bad = collections.defaultdict(list)
for key in sorted(best, key=int):
    P = [tuple(p) for p in best[key]['points']]
    for r in (1, 2, 3):
        if (r == 2 and int(key) > 24) or (r == 3 and not 5 <= int(key) <= 16):
            continue
        for rem in itertools.combinations(P, r):
            Q = [p for p in P if p not in rem]
            c = tot[r]; c['subsets'] += 1
            one = det(Q, 1); c['determined by the shortest class'] += one
            two = one or det(Q, 2); c['by the two shortest'] += two
            if not two:
                bad[r].append((int(key), len(Q), len({nrm(a, b) for a, b in itertools.combinations(Q, 2)})))
with open('minus_one.log', 'w') as out:
    for r in (1, 2, 3):
        line = f"{r} point(s) removed: {dict(tot[r])}; not determined by two classes (d of the best set, n, d): {sorted(set(bad[r]))}"
        print(line, flush=True); out.write(line + '\n')
