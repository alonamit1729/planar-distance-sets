"""The three cases that the diameter-graph count leaves open (README, "The reduction").

Let X have 11 points and at most seven distances, and suppose that every seven points of X that are not on a line determine
seven distances.  Then the m points of X on diameters are of one of these kinds:
    m = 11;    m = 10 and no six of them are free of diameters;    m = 9 and the diameters form a 9-cycle.
They are in strictly convex position, and every two diameters meet (Lemma 8).  For every graph of pairwise meeting chords that is
possible, up to rotation and reflection (graphs()), the rank patterns of the m points are found with the formula of
../twelve/convex.py: conditions (A), (B), (C) there, the diameters are exactly the edges of the graph, and every seven points see
all seven ranks.  With the diameters fixed most literals are decided, and Fixed drops them from the clauses.
Every pattern found is solved exactly with Singular, and each realisation is extended by 11 - m points that add no distance.
Two patterns, both with m = 10, have a curve of solutions; pentagons.py treats them.

python3 convex.py JOBS   writes convex.jsonl (one line per graph; resumes) and convex.pkl (the shapes)
python3 convex.py test   positive control: polygons that satisfy the conditions are found by the search"""
import sys, os, json, time, math, pickle, subprocess, multiprocessing as mp
import sympy as sp
from itertools import combinations
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.append(HERE)
import rigid as r; from rigid import fd, extend
from pentagons import is_pentagons
import importlib.util
_s = importlib.util.spec_from_file_location('convex12', os.path.join(os.path.dirname(HERE), 'twelve', 'convex.py')); C = importlib.util.module_from_spec(_s); _s.loader.exec_module(C)
from pysat.solvers import Solver
N, TOP = 11, 7


def graphs(m):
    """Sets of pairwise meeting chords of a convex m-gon that touch every vertex, up to rotation and reflection, with a chord in
    every (m - 4)-subset (such a subset and the N - m other points would be seven points without the diameter)."""
    E = list(combinations(range(m), 2)); sub = [set(T) for T in combinations(range(m), 7 - (N - m))]
    meet = lambda e, f: bool(set(e) & set(f)) or (e[0] < f[0] < e[1]) != (e[0] < f[1] < e[1])
    nb = {e: {f for f in E if f != e and meet(e, f)} for e in E}; out = set()
    def canon(G): return min(tuple(sorted(tuple(sorted(((s * a + t) % m, (s * b + t) % m))) for a, b in G)) for s in (1, -1) for t in range(m))
    def go(G, cand):
        if len({v for e in G for v in e}) == m and all(any(set(e) <= T for e in G) for T in sub): out.add(canon(G))
        for i, e in enumerate(cand): go(G + [e], [f for f in cand[i + 1:] if f in nb[e]])
    go([], E); return sorted(out)


class Fixed(C.Formula):
    """The formula with the diameter graph fixed."""
    def __init__(self, n, diam, seven=True, solver='cadical153'):
        self.known = {}; super().__init__(n, solver); D = {self.ix[e] for e in diam}; k = {}; g = self.g
        for e in range(len(self.E)):
            k[g[e][TOP]] = e in D
            if e in D: k.update((g[e][x], True) for x in range(2, TOP))
        for (e, f), v in self.le.items():
            if f in D: k[v] = True
            elif e in D: k[v] = False
        old, self.clauses, self.known = self.clauses, [[v if b else -v] for v, b in k.items()], k
        self.S.delete(); self.S = Solver(name=solver, bootstrap_with=self.clauses)
        for c in old: self.add(c)
        if not seven: return
        is_ = {}
        for e in range(len(self.E)):
            for x in range(1, TOP):
                if e not in D: q = is_[e, x] = self.new(); self.add([-q, g[e][x]]); self.add([-q, -g[e][x + 1]])
        for T in combinations(range(n), 7):
            T = [self.ix[p] for p in combinations(T, 2)]
            if not any(e in D for e in T): self.add([])
            for x in range(1, TOP): self.add([is_[e, x] for e in T if e not in D])

    def add(self, c):
        o = []
        for l in c:
            b = self.known.get(abs(l))
            if b is None: o.append(l)
            elif b == (l > 0): return
        if not o: o = [self.nv + 1]; self.nv += 1; self.clauses.append([-o[0]]); self.S.add_clause([-o[0]])   # the empty clause
        self.clauses.append(o); self.S.add_clause(o)


def patterns(m, g):
    F = Fixed(m, g); models = 0; left = []
    while F.S.solve():
        models += 1; c = F.ranks(F.S.get_model()); v = F.violations(c)
        if v is None: left.append(c); F.exclude(c); continue
        for q in v[1]: F.forbid(v[0], q)
    G = Solver(name='glucose4', bootstrap_with=F.clauses); assert not G.solve(), 'second solver disagrees'
    return models, left, len(F.clauses)


def primes(p, minors):
    """Minimal primes (dimension, lex basis) of the Gram minors saturated by the nondegeneracy factors (Singular)."""
    xs, eqs = fd.planarity_equations(p, minors); st = lambda e: str(sp.fraction(sp.together(e))[0].expand()).replace('**', '^'); v = ','.join(map(str, xs))
    s = f'LIB "primdec.lib"; LIB "elim.lib"; option(redSB); ring r=0,({v}),dp; short=0; ideal I={(","+chr(10)).join(sorted(set(map(st, eqs))))}; I=std(I);\n'
    for f in fd._nondegeneracy_factors(p): s += f'I=sat(I,ideal({st(f)}));\n'
    s += f'if(dim(I)>=0){{list l=minAssGTZ(I); int j; for(j=1;j<=size(l);j++){{ideal q=std(l[j]); print("D "+string(dim(q))); ring s=0,({v}),lp; short=0; ideal q=std(imap(r,q)); print("B "+string(q)); setring r; kill s; kill q;}}}} print("OK"); quit;\n'
    o = subprocess.run(['Singular', '-q'], input=s, capture_output=True, text=True).stdout.replace(',\n', ',').splitlines(); assert 'OK' in o and not any('?' in l for l in o), o
    return [(int(a[2:]), b[2:].split(',')) for a, b in zip([l for l in o if l[:2] == 'D '], [l for l in o if l[:2] == 'B '])]


def realise(m, c):
    """Shapes, undecided irrational choices, and number of realisations of a rank pattern, extended by N - m points."""
    p = C.norm(c); P = primes(p, 'principal')
    if any(d for d, _ in P): P = primes(p, 'all')
    if any(d for d, _ in P): assert m == 10 and is_pentagons(c), 'a family'; print('two turned pentagons (pentagons.py):', c, flush=True)
    sh = set(); H = []; k = 0
    for s in r.r13.sols(p, P):
        if s.embeddings: a, h, q = extend(s, N - m); sh |= a; H += h; k += q
    return sh, H, k


def search(a):
    m, g = a; t = time.time(); models, left, nc = patterns(m, g)
    return dict(m=m, graph=g, models=models, patterns=left, clauses=nc, t=round(time.time() - t))


def test():
    """Convex m-subsets of regular polygons that satisfy the hypotheses for m = 10 and 11 must be models of their formula; for
    subsets that see every rank on seven points only partly, the formula without that condition must accept them."""
    n = 0; full = 0
    for M in (11, 12, 13, 14, 15):
        for m in (9, 10, 11):
            for drop in combinations(range(M), M - m):
                if drop and drop[0]: continue
                P = [(math.cos(2 * math.pi * i / M), math.sin(2 * math.pi * i / M)) for i in range(M) if i not in drop]; E = list(combinations(range(m), 2))
                d = [round(math.dist(P[a], P[b]), 9) for a, b in E]; v = sorted(set(d)); c = [TOP + 1 - len(v) + v.index(x) for x in d]
                D = [e for e, x in zip(E, c) if x == TOP]; at = dict(zip(E, c)); sees = len(v) == 7 and all(len({at[p] for p in combinations(T, 2)}) == 7 for T in combinations(range(m), 7))
                if not sees and hash(drop) % 40: continue
                F = Fixed(m, D, sees); n += 1; full += sees; assert F.violations(c) is None
                assert F.S.solve(assumptions=[F.g[e][x] if c[e] >= x else -F.g[e][x] for e in range(len(E)) for x in range(2, TOP + 1)]), (M, drop)
    print(n, 'subsets of regular polygons accepted,', full, 'of them with every seven points seeing all seven distances')


if __name__ == '__main__':
    if sys.argv[1] == 'test': test(); sys.exit()
    W = [(11, g) for g in graphs(11)] + [(10, g) for g in graphs(10)] + [(9, tuple(sorted(tuple(sorted((i, (i + 4) % 9))) for i in range(9))))]
    print('graphs:', {m: sum(w[0] == m for w in W) for m in (11, 10, 9)}, flush=True); jobs = int(sys.argv[1]); t = time.time(); done = []
    if os.path.exists('convex.jsonl'): done = [json.loads(l) for l in open('convex.jsonl')]
    have = {(r['m'], str(r['graph']).replace('[', '(').replace(']', ')')) for r in done}
    # two separate stages: PARI crashes in a process that has run the SAT solvers
    with mp.Pool(jobs, maxtasksperchild=1) as P, open('convex.jsonl', 'a') as fh:
        for a in P.imap_unordered(search, [w for w in W if (w[0], str(w[1])) not in have]):
            done.append(a); fh.write(json.dumps(a) + '\n'); fh.flush(); print(a['m'], a['graph'], 'models', a['models'], 'patterns', len(a['patterns']), 'clauses', a['clauses'], a['t'], 's', flush=True)
    assert len(done) == len(W); L = [(a['m'], c) for a in done for c in a['patterns']]; shapes = {}; H = []; real = {}
    with mp.Pool(jobs) as P:
        for (m, c), (sh, h, k) in zip(L, P.starmap(realise, L, 1)): H += h; real[m] = real.get(m, 0) + (k > 0); shapes.setdefault(m, set()).update(sh)
    for m in (11, 10, 9): print(f'm = {m}: patterns', sum(x[0] == m for x in L), 'with realisations', real.get(m, 0), '| 11-point shapes', len(shapes.get(m, ())))
    pickle.dump((set().union(*shapes.values()), H), open('convex.pkl', 'wb')); print('shapes', len(set().union(*shapes.values())), 'undecided irrational choices', len(H), 'time', round(time.time() - t))
