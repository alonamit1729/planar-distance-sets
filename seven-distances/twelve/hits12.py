"""The choices with irrational candidates that the 50-digit arithmetic of core.interval_hits does not exclude (all in rigid.jsonl):
recompute each exactly, over Q(sqrt c), and list the number of distances.  python3 hits12.py"""
import sys, os, json, collections
HERE = os.path.dirname(os.path.abspath(__file__)); T13 = os.path.join(os.path.dirname(HERE), 'thirteen'); sys.path[:0] = [HERE, T13]
from rigid import *
from rigid import r13
S = json.load(open(T13 + '/solutions7.json')); ids = [r['i'] for r in map(json.loads, open('rigid.jsonl')) if r['hits']]; out = collections.Counter(); total = 0
for i in ids:
    for s in r13.sols(r13.L7[i], S[str(i)]):
        if not s.embeddings: continue
        K = fd.place(s.pattern, s.lengths); b = TOTAL - len(K.distances()); good, irr, red = candidates(K, b, s.field)
        if not irr: continue
        assert s.field is None, 'K is not rational'
        Q3 = fd.NumberField([Fraction(-3), Fraction(0), Fraction(1)]); e = lambda x: Q3.one * x; pts = {(e(x), e(y)) for x, y in good}; left = 0
        for f, nv, c in irr:
            if c < 0: continue
            r = fo.rat_sqrt(Fraction(c) / 3)
            if r is None: left += 1; continue                               # another quadratic field; must not occur in a hit
            for g in (r, -r): pts.add(tuple(e(f[k]) + Q3.t * (g * nv[k]) for k in (0, 1)))
        K3 = fd.Configuration([(e(x), e(y)) for x, y in K.points], e(K.A), e(K.B), e(K.C)); old = K3.distances(); pts = [p for p in pts if p not in K3.points]
        new = [{K3.d2(p, q) for q in K3.points} - old for p in pts]; found = 0
        def go(ch, start, v):
            global found
            if len(ch) == NEED:
                if any(pts[j][k].c[1] != 0 for j in ch for k in (0, 1)): out[len(old) + len(v)] += 1; keys.add(ff.shape_key(K3.with_points(pts[j] for j in ch), 1, Q3)); found += 1
                return
            for j in range(start, len(pts)):
                w = v | new[j] | ({K3.d2(pts[j], pts[k]) for k in ch} - old)
                if len(w) <= b: go(ch + [j], j + 1, w)
        keys = set() if not total else keys; go([], 0, set())
        h = [x for r in s.embeddings for x in interval_hits(K, b, None, r, list(good), irr, NEED)]; total += len(h)
        n = len({tuple(sorted((round(x, 9), round(y, 9)) for x, y in q[:-1])) for q in h})       # one point can come from several constructions
        print('pattern', i, 'candidates in Q(sqrt 3)', len(pts), 'other irrational', left, '| hits', len(h), 'different', n, 'exact over Q(sqrt 3)', found, flush=True); assert n == found
print('hits', total, 'distances:', dict(out), 'shapes', len(keys), [len(k[0]) for k in keys])
