"""Exact certificates that a lattice set is determined by its two shortest classes (Section 6 of the note).

Attachment lemma: if a subset S0 is determined (to first order) by the classes of the distances 1 and sqrt 3 and
contains pairs of both, and a point z has two points a, b of S0 at distance 1 or sqrt 3 from it with z, a, b not on
a line, then S0 + z is determined.  Two determined subsets with two common points have a determined union.
So a set is determined if it can be built from seeds by such steps.  Seeds (each checked by an exact rank in
attach_seeds below): a rhombus of two unit triangles, a triangle of side sqrt 3 with its centre, and the ring of
the six neighbours of a lattice point.  The search is integer combinatorics; no floating point.

The program runs this on the best lattice sets of lattice_best.json with one point removed (all d <= 48), two
(d <= 32), three (d <= 24) and four (d <= 16), and reports the sets with n >= 2d + 1 that it cannot certify (d counted in the set
itself).

Run: python3 attach.py   (a few minutes; output attach.log)
"""
import collections, itertools, json

CYC = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]          # unit vectors in cyclic order; |(x,y)|^2 = x^2-xy+y^2
U3 = [(2, 1), (1, 2), (-1, 1), (-2, -1), (-1, -2), (1, -1)]         # squared length 3
DIRS = CYC + U3


def nrm(a, b):
    dx, dy = a[0] - b[0], a[1] - b[1]
    return dx * dx - dx * dy + dy * dy


def add(p, u):
    return (p[0] + u[0], p[1] + u[1])


def seeds(S, cand=None):
    for p in (cand if cand is not None else S):
        if p in S:
            for i in range(6):
                q = (p, add(p, CYC[i]), add(p, CYC[(i + 1) % 6]), add(add(p, CYC[i]), CYC[(i + 1) % 6]))
                if all(x in S for x in q):
                    yield frozenset(q)
            for k in (0, 1):
                q = (p,) + tuple(add(p, CYC[i]) for i in (k, k + 2, k + 4))
                if all(x in S for x in q):
                    yield frozenset(q)
    for p in {add(s, u) for s in S for u in CYC}:                      # centres of rings, in S or not
        q = tuple(add(p, u) for u in CYC)
        if all(x in S for x in q):
            yield frozenset(q)


def grow(S, placed):
    placed = set(placed); todo = True
    while todo:
        todo = False
        for z in S - placed:
            ds = [d for d in DIRS if add(z, d) in placed]
            if len(ds) >= 3 or (len(ds) == 2 and add(ds[0], ds[1]) != (0, 0)):
                placed.add(z); todo = True
    return placed


def certified(S):
    """True if S is built from seeds by attachments and unions (then its two shortest classes determine it)."""
    S = set(S); comps = []
    for seed in seeds(S):
        if any(seed <= c for c in comps):
            continue
        c = grow(S, seed)
        changed = True
        while changed:                                # unions of determined subsets with two common points
            changed = False
            for o in comps:
                if len(o & c) >= 2:
                    comps.remove(o); c = grow(S, c | o); changed = True
                    break
        if c == S:
            return True
        comps.append(c)
    return False


def attach_seeds():
    """exact ranks for the three seeds, with the routine of cut_line.py"""
    src = open('cut_line.py').read().split("best = json.load")[0]
    env = {}; exec(src, env)
    p = (0, 0)
    return [env['determined'](list(q), 2) for q in (
        (p, CYC[0], CYC[1], add(CYC[0], CYC[1])), (p, CYC[0], CYC[2], CYC[4]), tuple(CYC))]


if __name__ == '__main__':
    best = json.load(open('lattice_best.json'))
    with open('attach.log', 'w') as out:
        def say(s):
            print(s, flush=True); out.write(s + '\n'); out.flush()
        say(f"seeds determined by their two classes (rhombus, triangle with centre, ring): {attach_seeds()}")
        for r, dmax in ((1, 48), (2, 32), (3, 24), (4, 16)):
            c = collections.Counter(); bad = collections.Counter()
            for key in sorted(best, key=int):
                if int(key) > dmax:
                    continue
                P = [tuple(p) for p in best[key]['points']]
                for rem in itertools.combinations(P, r):
                    S = set(P) - set(rem)
                    d = len({nrm(a, b) for a, b in itertools.combinations(S, 2)})
                    scope = len(S) >= 2 * d + 1
                    c['sets'] += 1; c['with n >= 2d+1'] += scope
                    if certified(S):
                        c['certified'] += 1; c['certified, n >= 2d+1'] += scope
                    else:
                        bad[(int(key), len(S), d, 'n >= 2d+1' if scope else 'n <= 2d')] += 1
            say(f"{r} point(s) removed, best sets with d <= {dmax}: {dict(c)}")
            say(f"   not certified (d of the best set, n, d, scope): count  {dict(sorted(bad.items()))}")
