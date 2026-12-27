"""Sets with n >= 2d + 1 that are not determined by their two shortest classes, for small d (Section 6 of the note).

From each of the best lattice sets of lattice_best.json with d <= 24 remove one lattice line that has points of the
set on both sides.  Whenever the rest has n >= 2d + 1 points, test whether its 1, 2, 3 shortest classes determine
it to first order.  The test is exact: in the coordinates (x - y/2, y) the rigidity matrix is rational, and its
rank is computed over Q by fraction-free elimination on integers.

Smallest case found: 23 points with 11 distances (n = 2d + 1), from the 27-point set with 11 distances; it is
determined by its three shortest classes and not by two.  Smallest with n >= 2d + 2: 32 points with 15 distances,
the hexagon of side 3 without its second row.

Run: python3 cut_line.py   (about 20 seconds; output cut_line.log)
"""
import itertools, json


def nrm(a, b):
    dx, dy = a[0] - b[0], a[1] - b[1]
    return dx * dx - dx * dy + dy * dy


def rank(M):
    """rank of an integer matrix, by fraction-free (Bareiss) elimination"""
    M = [r[:] for r in M]
    r, prev = 0, 1
    for c in range(len(M[0])):
        piv = next((i for i in range(r, len(M)) if M[i][c]), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(r + 1, len(M)):
            M[i] = [(M[i][j] * M[r][c] - M[i][c] * M[r][j]) // prev for j in range(len(M[0]))]
        prev = M[r][c]
        r += 1
        if r == len(M):
            break
    return r


def determined(Q, k):
    """do the k shortest classes of the lattice set Q leave only similarities, to first order?"""
    n = len(Q)
    vals = sorted({nrm(a, b) for a, b in itertools.combinations(Q, 2)})[:k]
    rows = []
    for i, j in itertools.combinations(range(n), 2):
        v = nrm(Q[i], Q[j])
        if v in vals:
            dx, dy = Q[i][0] - Q[j][0], Q[i][1] - Q[j][1]
            row = [0] * (2 * n + k)
            # vector (dx - dy/2, dy * sqrt(3)/2); the second coordinate is rescaled by 2/sqrt(3) in every column
            row[2 * i], row[2 * i + 1], row[2 * j], row[2 * j + 1] = 2 * dx - dy, dy, -(2 * dx - dy), -dy
            row[2 * n + vals.index(v)] = -1
            rows.append(row)
    return rank(rows) == 2 * n + k - 4


best = json.load(open('lattice_best.json'))
found = []
for key in sorted(best, key=int):
    if int(key) > 24:
        break
    P = [tuple(p) for p in best[key]['points']]
    for name, f in (('x', lambda p: p[0]), ('y', lambda p: p[1]), ('x-y', lambda p: p[0] - p[1])):
        for v in sorted({f(p) for p in P})[1:-1]:
            Q = [p for p in P if f(p) != v]
            d = len({nrm(a, b) for a, b in itertools.combinations(Q, 2)})
            if len(Q) >= 2 * d + 1:
                found.append((d, len(Q), int(key), name, v, Q))
found.sort()
with open('cut_line.log', 'w') as out:
    def say(s):
        print(s, flush=True); out.write(s + '\n')
    say(f"{len(found)} sets with n >= 2d + 1 obtained by removing one line; smallest numbers of distances first")
    for d, n, key, name, v, Q in found[:8]:
        say(f"d = {d}, n = {n} (best set with {key} distances without the line {name} = {v}): "
            f"1, 2, 3 shortest classes determine: {[determined(Q, k) for k in (1, 2, 3)]}")
    two = sum(determined(Q, 2) for d, n, key, name, v, Q in found)
    say(f"of all {len(found)} sets, determined by the two shortest classes: {two}")
    d, n, key, name, v, Q = next(x for x in found if x[1] >= 2 * x[0] + 2)
    say(f"smallest with n >= 2d + 2: d = {d}, n = {n} (best set with {key} distances without the line {name} = {v}): "
        f"1, 2, 3 shortest classes determine: {[determined(Q, k) for k in (1, 2, 3)]}; points {sorted(Q)}")
    d, n, key, name, v, Q = found[0]
    say(f"the first of them: {sorted(Q)}")
    say(f"its squared distances: {sorted({nrm(a, b) for a, b in itertools.combinations(Q, 2)})}")
