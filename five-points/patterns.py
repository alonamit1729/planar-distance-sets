"""Distance patterns of five points: set partitions of the 10 pairs of {0,...,4}
into d classes, up to relabelling of the points (S5).  Written from scratch for the
(5,7) re-verification; no code shared with affinemess-applets/tools/fixed-distances."""
from itertools import permutations, combinations
from math import comb

N = 5
EDGES = list(combinations(range(N), 2))          # 10 pairs, fixed order
EIDX = {e: i for i, e in enumerate(EDGES)}
PERMS = list(permutations(range(N)))

def set_partitions(items, k):
    """All partitions of the list `items` into exactly k nonempty blocks (restricted growth strings)."""
    n = len(items)
    def rec(i, rgs, m):
        if n - i < k - m:
            return
        if i == n:
            if m == k:
                yield tuple(rgs)
            return
        for b in range(m):
            rgs.append(b); yield from rec(i + 1, rgs, m); rgs.pop()
        if m < k:
            rgs.append(m); yield from rec(i + 1, rgs, m + 1); rgs.pop()
    yield from rec(0, [], 0)

def normalize(labels):
    """Relabel classes in order of first appearance (restricted growth string)."""
    seen = {}; out = []
    for c in labels:
        if c not in seen: seen[c] = len(seen)
        out.append(seen[c])
    return tuple(out)

def act(perm, labels):
    """Image of an edge-labelling under the point permutation perm."""
    new = [None] * len(EDGES)
    for (a, b), c in zip(EDGES, labels):
        u, v = perm[a], perm[b]
        new[EIDX[(min(u, v), max(u, v))]] = c
    return normalize(new)

def canon(labels):
    return min(act(p, labels) for p in PERMS)

def classes(labels):
    k = max(labels) + 1
    return [[EDGES[i] for i in range(len(EDGES)) if labels[i] == c] for c in range(k)]

def orbit_reps(d):
    reps = sorted({canon(l) for l in set_partitions(list(range(len(EDGES))), d)})
    return reps

def burnside(d):
    """Number of S5-orbits on partitions into d blocks, by Burnside (independent count)."""
    allp = list(set_partitions(list(range(len(EDGES))), d))
    S = set(allp)
    fixed = sum(sum(1 for l in allp if act(p, l) == l) for p in PERMS)
    assert fixed % len(PERMS) == 0
    return len(allp), fixed // len(PERMS)

if __name__ == '__main__':
    import sys
    d = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    tot, orb = burnside(d)
    reps = orbit_reps(d)
    print(f'd={d}: {tot} set partitions, {orb} orbits by Burnside, {len(reps)} canonical forms')
    from collections import Counter
    print(Counter(tuple(sorted((len(c) for c in classes(r)), reverse=True)) for r in reps))
