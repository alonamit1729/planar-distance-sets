"""Subsets of the best lattice sets with 9, 10 and 11 distances that still have n >= 2d + 1 points: are they
determined by their two shortest classes?  (Section 6 of the note.)

For d0 = 9, 10, 11 take the set of lattice_best.json with d0 distances (21, 24, 27 points) and remove up to
2, 3, 4 points in every possible way.  Each subset with n >= 2d + 1 points (d its own number of distances) is
tested exactly, as in cut_line.py.  Subsets are not reduced by symmetry, and they are only the subsets of one best
set, not all sets with these parameters.

Run: python3 subsets_two_classes.py   (about 6 minutes; output subsets_two_classes.log)
"""
import collections, itertools, json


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


def components(Q):
    """sizes of the components of the graph of the shortest distance"""
    m = min(nrm(a, b) for a, b in itertools.combinations(Q, 2))
    par = list(range(len(Q)))

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for i, j in itertools.combinations(range(len(Q)), 2):
        if nrm(Q[i], Q[j]) == m:
            par[find(i)] = find(j)
    return tuple(sorted(collections.Counter(find(i) for i in range(len(Q))).values()))


best = json.load(open('lattice_best.json'))
with open('subsets_two_classes.log', 'w') as out:
    for key, maxrem in (('9', 2), ('10', 3), ('11', 4)):
        P = [tuple(p) for p in best[key]['points']]
        c = collections.Counter(); shapes = collections.Counter()
        for r in range(maxrem + 1):
            for rem in itertools.combinations(P, r):
                Q = [p for p in P if p not in rem]
                d = len({nrm(a, b) for a, b in itertools.combinations(Q, 2)})
                if len(Q) < 2 * d + 1:
                    continue
                c['subsets with n >= 2d + 1'] += 1
                if determined(Q, 2):
                    c['determined by the two shortest classes'] += 1
                elif determined(Q, 3):
                    c['by three and not by two'] += 1
                    shapes[(len(Q), d, components(Q))] += 1
                elif determined(Q, d):
                    c['rigid, more than three needed'] += 1
                else:
                    c['not rigid to first order'] += 1
        line = f"best set with {key} distances ({len(P)} points), up to {maxrem} points removed: {dict(c)}"
        print(line, flush=True); out.write(line + '\n'); out.flush()
        for (n, d, comp), m in sorted(shapes.items()):
            line = f"   needing three classes: n = {n}, d = {d}, components of G of sizes {list(comp)}: {m} subsets"
            print(line, flush=True); out.write(line + '\n'); out.flush()
