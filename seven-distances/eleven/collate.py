"""Union of all runs (rigid.jsonl, mem.jsonl, *.pkl); comparison with the table's list for the cell (11,7); independent checks.
Writes result.json."""
import sys, os, re, json, gzip, math, pickle, collections
from itertools import combinations
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'thirteen'))
from core import *; import hits as hh
import sympy as sp
CAT = os.path.join(R, '..', '..', 'affinemess-website', 'tools', 'fixed-distances', 'data', 'catalogs', 'd7', 'n11.txt.gz')
TAB = json.load(open(os.path.join(os.path.dirname(CAT), '..', '..', 'applet_data.json')))['cells']; CELLS = [TAB[f'11,{d}']['dims'] for d in (6, 5)]
S = collections.defaultdict(set); H = []; ev = lambda s: eval(s, {'Fraction': Fraction}); npat = ncore = 0
for l in open('rigid.jsonl'):
    r = json.loads(l); npat += 1; ncore += r['cores']; H += [(r['i'], h) for h in r['hits']]
    for x in r['shapes']: S[ev(x)].add('rigid')
fam = set(); nm = nr = 0
for l in open('mem.jsonl'):
    r = json.loads(l); nm += 1; nr += r['cores']; H += [((r['i'], r['j'], r['f']), h) for h in r['hits']]; fam.add((r['i'], r['j']))
    for x in r['shapes']: S[ev(x)].add('family')
for f in ('nfr7', 'nf417', 'nf715', 'hexslide'):
    a, h = pickle.load(open(f + '.pkl', 'rb')); H += [(f, y) for y in h]
    for x in a: S[x].add(f)
main = {k for k in S if len(k[0]) == 7}; con = set()
for f in ('convex', 'pentagons'): a, h = pickle.load(open(f + '.pkl', 'rb')); con |= a; H += [(f, y) for y in h]
for x in con: S[x].add('convex')
print('sets from convex.py:', len(con), 'of them not found by the main search:', len(con - main))
print('rigid patterns', npat, 'realisations', ncore, '| family values', nm, 'realisations', nr, 'curves', len(fam))
print('irrational choices not excluded:', len(H), collections.Counter(hh.fp(h) for _, h in H))
t = sp.Symbol('t'); num = {}
def val(a):
    if a[0] == 'Q': return float(a[1])
    if a not in num: num[a] = float(sp.Poly([sp.Rational(c.numerator, c.denominator) for c in a[0]], t).real_roots()[a[1]].evalf(20))
    return num[a]
def key(P, form=(1, 1, 0)):
    """Numerical shape key: ratios of squared distances and the canonical pattern of distance ranks."""
    A, B, C = form; E = list(combinations(P, 2)); d = [A * (p[0] - q[0])**2 + B * (p[1] - q[1])**2 + 2 * C * (p[0] - q[0]) * (p[1] - q[1]) for p, q in E]; v = []
    for x in sorted(d):
        if not v or x - v[-1] > 1e-7 * x: v.append(x)
    rk = [next(i for i, w in enumerate(v) if abs(w - x) <= 1e-7 * x) for x in d]
    return tuple(round(w / v[0], 4) for w in v), fd.canonical(tuple(rk), named=True)
kinds = collections.Counter(tuple(round(val(a), 3) for a in k[0]) for k in S)
for k, v in sorted(kinds.items(), key=lambda x: (-x[1], x[0])): print(v, len(k), k)
near = lambda a, b: a[1] == b[1] and all(abs(x - y) < 2e-3 for x, y in zip(a[0], b[0]))
def missing(X, Y):
    D = collections.defaultdict(list)
    for y in Y: D[y[1]].append(y)
    return [x for x in X if not any(near(x, y) for y in D[x[1]])]
seven = {(tuple(round(val(a), 4) for a in k[0]), k[1]) for k in S if len(k[0]) == 7}
assert len(seven) == sum(len(k[0]) == 7 for k in S)
allsets = seven
def parse(l):
    _, src, *tk = l.split()
    if src == 'tri': return [tuple(map(int, x.split(','))) for x in tk], (1, 1, .5)
    if src.startswith('cyc'):
        M = int(src[3:]); K = [[] if x == 'o' else list(map(int, x.split('+'))) for x in tk]
        return [(sum(math.cos(2 * math.pi * k / M) for k in ks), sum(math.sin(2 * math.pi * k / M) for k in ks)) for ks in K], (1, 1, 0)
    if src == 'cls':                                                       # closed forms: the sets this classification added
        f = lambda e: eval(re.sub(r'√(\d+)', r'math.sqrt(\1)', e.replace('−', '-').replace('·', '*')))
        return [tuple(map(f, x.split(','))) for x in tk], (1, 1, 0)
    return [tuple(map(float, x.split(','))) for x in tk], (1, 1, 0)
T = {key(*parse(l)) for l in gzip.open(CAT, 'rt') if l[0] == 'R'}; T0 = {key(*parse(l)) for l in gzip.open(CAT, 'rt') if l[0] == 'R' and l[2:5] != 'cls'}
print('found by the earlier search in known point sets:', len(T0), 'missing here:', len(missing(T0, allsets)), 'not found by it:', [x[0] for x in missing(allsets, T0)])
a, b = missing(allsets, T), missing(T, allsets)
print('exactly seven distances:', len(allsets), 'table:', len(T), 'only here:', len(a), [x[0] for x in a][:5], 'only in table:', len(b), [x[0] for x in b][:5])
for pal in ([1, 3, 4, 7, 9, 12, 13], [1, 3, 4, 7, 9, 13, 16], [1, 3, 4, 7, 9, 13, 19], [1, 3, 4, 7, 9, 12, 16], [1, 3, 4, 7, 9, 13, 21], [1, 3, 4, 7, 9, 12, 19], [1, 3, 4, 7, 9, 12, 21], [1, 2, 4, 5, 8, 9, 10]):
    here = {k[1] for k in S if k[0] == tuple(('Q', Fraction(v)) for v in pal)}      # a search by distances alone, no seven-point patterns
    d = {fd.canonical(k, named=True) for k, c in fd.sets_with_distances(pal, 11).items() if len(c.distances()) == 7}
    print('direct search', pal, len(d), 'same as here:', d == here, flush=True)
R12 = json.load(open(R + '/twelve/result.json')); sub = set()
for ratios, p, _ in R12:
    v = [x if isinstance(x, float) else float(Fraction(x)) if isinstance(x, str) else val((tuple(map(Fraction, x[0])), x[1])) for x in ratios]
    E = list(combinations(range(12), 2)); at = dict(zip(E, p))
    for q in range(12):
        c = [at[e] for e in E if q not in e]; u = sorted(set(c)); sub.add((tuple(round(v[i] / v[u[0]], 4) for i in u), fd.canonical(tuple(u.index(x) for x in c), named=True)))
six = {(tuple(round(val(a), 4) for a in k[0]), k[1]) for k in S}
low = collections.Counter(len(k[0]) for k in S if len(k[0]) < 7); print('sets with fewer distances:', dict(low), '(the table has %s in the cells (11,6), (11,5))' % CELLS)
print('12-point sets minus a point:', len(sub), 'missing here:', len(missing(sub, six)))
out = [[[str(a[1]) if a[0] == 'Q' else [[str(c) for c in a[0]], a[1]] for a in k[0]], list(k[1]), sorted(v)] for k, v in S.items() if len(k[0]) == 7]
json.dump(sorted(out, key=str), open('result.json', 'w'))
