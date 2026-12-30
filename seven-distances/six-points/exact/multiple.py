"""Finish the patterns that verify_all.py leaves open: multiple points, and values that sit on a rounding boundary.

Multiple points are where the engine finds no separating relation.

Let h = B^k mod I as in the engine. For each unknown s_i a relation h*g_i(s_i) in I is derived; at a solution with B != 0
the value s_i is then a root of g_i, so of its squarefree part. Adding these squarefree parts to the equations loses no
solution and makes every solution simple, after which the engine's own search and check apply unchanged."""
import sys, itertools, math
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent / 'engine'))
import algebra as A, generate, catalog
from algebra import P, Q, X, require

def relation(h, rule, x, cap=60):
    """monic-free g with h*g(x) in I (same elimination as the engine's krylov, for one unknown)"""
    piv = {}; u = h
    for i in range(cap + 1):
        w = u.copy(); v = A.t ** i
        while w and max(w) in piv:
            a, b = piv[max(w)]; c = Q(w[max(w)]); A.plus(w, a, -c); v -= b * c
        if not w: return v
        piv[max(w)] = A.monic(w), v / Q(w[max(w)])
        u = A.reduce_poly(A.times(u, {x: 1}), rule)
    raise ValueError('no relation within cap: positive-dimensional?')

def solve(p, rows):
    """the engine alone if it can, else the enlarged equations, over several relabellings"""
    pr = generate.job((0, p))
    if pr[4]:
        q, _ = generate.chart(p, pr[2][-1][0]); _, r, f, W = A.eliminate(q, *pr[4])
        counts, items, _ = catalog.fast(q, r[1], f, W); require(counts[4] == 0, 'collinear')
        return 'engine', counts, len(items), agree(items, rows)
    for seed in (0, 1000, 1001, 1002, 1003):
        try: return enlarged(p, rows, seed)
        except (A.subprocess.SubprocessError, ValueError) as e: last = e
    raise last

def enlarged(p, rows, seed=0, timeout=20, k=1):
    """-> degrees of the g_i, engine counts, classes, agreement with the published rows"""
    q, _ = generate.chart(p, seed); F = A.build(q)
    rule = A.replay(F, A.search(F, timeout)); h = {0: 1}
    fac = [{x: 1} for x in X] + [{x: 1, y: -1} for x, y in itertools.combinations([0] + X, 2)]
    for _ in range(k):
        for a in fac: h = A.reduce_poly(A.times(h, a), rule)
    require(h, 'empty: the engine handles this')
    extra = []; deg = []
    for x in X:
        g = relation(h, rule, x); s = g // g.gcd(g.derivative()); deg.append((g.degree(), s.degree()))
        c = s.numer().coeffs(); m = {}
        for e, v in enumerate(c):
            if v: m[e * x] = int(v)
        extra.append(m)
    old = A.build
    try:
        A.build = lambda w: old(w) + extra            # the engine now works with the enlarged ideal
        proof, r, f, W = A.eliminate(q, timeout=timeout)
        _, r2, f2, W2 = A.eliminate(q, proof, r); require((r2, f2, W2) == (r, f, W), 'replay')
    finally: A.build = old
    counts, items, _ = catalog.fast(q, r[1], f, W)     # validate() inside checks every root against the original minors
    require(counts[4] == 0, 'collinear')
    return deg, counts, len(items), agree(items, rows)

def agree(items, rows):
    """'exact': one set to one row at 14 digits. 'rounding': the same, once the half-unit cell is widened by one part in 10^4.
    That is needed for values whose digits after the 14th are 50000..., where the published list rounded the wrong way."""
    if catalog.compare_fast(items, rows)[0]: return 'exact'
    old = catalog.decimal_cell
    def wide(s):
        a, b = old(s); d = (b - a) / 20000; return a - d, b + d
    try:
        catalog.decimal_cell = wide
        return 'rounding' if catalog.compare_fast(items, rows)[0] else 'DIFFERS'
    finally: catalog.decimal_cell = old

if __name__ == '__main__':
    import gzip, json, collections                     # usage: multiple.py RELEASE PATTERN ... | multiple.py RELEASE open.json
    L = sys.argv[2:]
    if L[0].endswith('.json'): L = [x[0][1] for x in json.load(open(L[0]))]
    rows = collections.defaultdict(list)
    for l in gzip.open(sys.argv[1], 'rt'):
        if l[:15] in L: rows[l[:15]].append(l[16:].split())
    for p in L:
        try: print(p, *solve(p, rows[p]), flush=True)
        except Exception as e: print(p, 'STILL OPEN', repr(e)[:200], flush=True)
