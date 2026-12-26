"""Adds points to the realisations of a rank pattern, also when these form curves that are not rational (14 points, README).

Let K be a realisation of a pattern of the m points on diameters of X, with k distances, and b = 8 - k.  Every other point q of X has all its
distances to K smaller than the diameter D, and at most b of them are new.
1. The ideal of the 3x3 Gram minors, saturated by "the distances are different and not zero" (msolve, Singular).  It must have dimension at most 1;
   the components of the curves over Q are found from a generic plane projection.
2. On a curve b must be 0 or 1.  If b = 0, q has old distances to any three points T.  If b = 1, either q has old distances to at least four points, and
   among these are three from a fixed list of triples, or all but at most three points of K have the same new distance to q, and some four points are on a circle.
   For each T and each choice of three old distances the distances satisfy one more equation, the Cayley-Menger determinant of T and q; for four points on a
   circle det |ab|^2 = 0.  Either it vanishes on a component, or it leaves finitely many K.  So outside a finite list of K (all computed) only the
   points q for which the equation vanishes on the component can be added.  They exist for every K of the component, so their number is at most the
   number of all possible q at an arbitrary K of it ('counts'); it is 0 if three points of K are on a line
   for every solution, since K is strictly convex; if no realisation with the right order was found, an arbitrary real solution is used (formal).
   If b = 0 there is one T, and the number of its triples of distances is a bound too.  A point q that is itself in K is left out ('own').
3. For each K of the list, and each K of a pattern with finitely many, all q are found numerically and all sets of 14 - m of them with at most b new distances in all are
   listed.  Two numbers count as different only if they differ by more than TOL, so nothing is lost.  Every hit is reported.

python3 curves.py m FILE OUT PROCESSES [ORDER SHARDS]      patterns of FILE (lines of ranks-m*.jsonl); one JSON line per pattern; resumes"""
import gzip, itertools, json, math, os, random, re, subprocess, sys, tempfile, time
from fractions import Fraction
from itertools import combinations, product
from multiprocessing import get_context
import numpy as np, sympy as sp, mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', '..', 'seven-distances'))
import fewdist as fd
mp.mp.dps = 40; TOL = 1e-6; N = 14; TOTAL = 8
st = lambda e: str(sp.fraction(sp.together(sp.sympify(e)))[0].expand()).replace('**', '^').replace(' ', '')

# patterns that need 2b + 2 > m or have a curve with b = 2; each is treated separately
SPECIAL = {'123321123321233123121': 'regular 7-gon',
           '1234321123432123431234123121': 'regular 8-gon',
           '123443211234432123443123441234123121': 'regular 9-gon',
           '1234321123432124431344234121': 'regular 9-gon minus a vertex',
           '1346532235643134652356134231': 'two squares'}          # seven.py, eight.py (twice), nine.py, squares.py


def minors(p):
    """(variables, 3x3 minors of the Gram matrix) of a pattern: all of them for m <= 8, those whose rows and columns share two indices for m >= 9.
    A subset is enough: place() checks every realisation."""
    X, val = fd.length_symbols(p); R = sp.ring(X, sp.QQ)[0]; G = fd.gram2(fd.distance_table(p, [R.from_expr(sp.sympify(v)) for v in val])); n = len(G); T = list(combinations(range(n), 3)); out = set()
    for I in T:
        for J in T:
            if I <= J and (n < 8 or len(set(I) & set(J)) >= 2):
                d = fd._det3([[G[i][j] for j in J] for i in I])
                if d != 0: out.add(d.monic())
    return X, sorted({str(d.clear_denoms()[1]).replace('**', '^').replace(' ', '') for d in out})


def msolve(V, P, args, timeout=900):
    assert not any('(' in p for p in P)                               # msolve reads only expanded polynomials
    a, b = (os.path.join(tempfile.gettempdir(), f'curves-{os.getpid()}.{x}') for x in ('in', 'out'))
    open(a, 'w').write(','.join(V) + '\n0\n' + ',\n'.join(P) + '\n')
    if os.path.exists(b): os.remove(b)
    r = subprocess.run(['msolve', '-f', a, '-o', b, '-t', '1'] + args, capture_output=True, timeout=timeout); assert r.returncode == 0, r
    return open(b).read()


def basis(V, P, args=()):
    o = msolve(V, P, ['-g', '2', *args]); return [g for g in o[o.index('['):].strip().rstrip(':').strip()[1:-1].replace('\n', '').replace(' ', '').split(',') if g]


def singular(s, timeout=900):
    o = subprocess.run(['Singular', '-q'], input=s + 'quit;', capture_output=True, text=True, timeout=timeout).stdout; assert '?' not in o, o[:500]; return o


def saturated(X, I, F):
    """(dimension, basis) of I : (product of F)^oo; I is a list of polynomials.  I : f^oo = (I, z f - 1) without z."""
    I = basis(X, I)
    for f in F:
        if I == ['1']: break
        g = sp.Poly(sp.Symbol('z') * sp.sympify(f.replace('^', '**')) - 1, *sp.symbols(['z'] + X))
        I = basis(['z'] + X, I + [st(g.as_expr())], ['-e', '1'])
    if not I or I == ['0']: return len(X), I
    if I == ['1']: return -1, I
    return int(singular(f'ring r=0,({",".join(X)}),dp;ideal i={",".join(I)};attrib(i,"isSB",1);print(dim(i));')), I


def roots(X, P):
    """Real solutions (midpoints of msolve's isolating boxes), or None if there are infinitely many over C."""
    n = len(X); s = None
    for k in range(12):                                                                # msolve sometimes stalls; then a new last variable, a random linear form, helps
        try: s = msolve(X, P, ['-p', '200'], 20 * (1 + k // 3)); break
        except subprocess.TimeoutExpired: rng = random.Random(k); X = X[:n] + ['w']; P = [p for p in P if 'w' not in p] + ['w' + ''.join(f'-{rng.randint(1, 50)}*{x}' for x in X[:n])]
    assert s, 'msolve stalls'
    s = s.replace('\n', '').replace(' ', '').rstrip(':')
    if s.startswith('[-1'): return []
    if s.startswith('[1,'): return None
    assert s.startswith('[0,'), s[:100]
    t = json.loads(re.sub(r'(-?\d+)(?:/(\d+)(?:\^(\d+))?)?', lambda m: f'"{m[0]}"', s))
    def num(q):
        a, _, c = q.partition('/'); b, _, e = c.partition('^'); return mp.mpf(int(a)) / (mp.mpf(int(b or 1)) ** int(e or 1))
    return [[(num(a) + num(b)) / 2 for a, b in sol[:n]] for sol in t[1][1]]


def components(X, I):
    """The curves of a one-dimensional ideal, irreducible over Q, and its isolated points, in the variables X + [y0, y1] of a generic plane projection."""
    rng = random.Random(1); Y = ['y0', 'y1']; I = I + [y + ''.join(f'-{rng.randint(1, 30)}*{x}' for x in X) for y in Y]
    E = basis(X + Y, I, ['-e', str(len(X))]); f = sp.Integer(0)
    for g in E: f = sp.gcd(f, sp.sympify(g.replace('^', '**')))
    G = [st(g) for g, _ in sp.factor_list(f)[1]]; assert G; C = []
    for i, g in enumerate(G):
        d, J = saturated(X + Y, I + [g], G[:i] + G[i + 1:]); assert d == 1, 'component'; C.append(J)
    d, J = saturated(X + Y, I, G); assert d <= 0, 'rest'
    return C, (J if d == 0 else None)


def place(m, D):
    """Coordinates from the matrix of squared distances (mpmath), or None if they are not real."""
    i, j = max(combinations(range(m), 2), key=lambda e: D[e]); d = mp.sqrt(D[i, j]); g = lambda a, b: mp.mpf(0) if a == b else D[min(a, b), max(a, b)]; P = []
    for a in range(m): x = (g(i, a) + D[i, j] - g(j, a)) / (2 * d); P.append([x, g(i, a) - x * x])
    if any(y < -mp.mpf(10) ** -20 for _, y in P): return None
    P = [[x, mp.sqrt(max(y, 0))] for x, y in P]; t = max(range(m), key=lambda a: P[a][1])
    for a in range(m):
        u, v = P[a], P[t]; s = [abs((u[0] - v[0]) ** 2 + (e * u[1] - v[1]) ** 2 - g(a, t)) for e in (1, -1)]
        if s[1] < s[0]: u[1] = -u[1]
    if any(abs((P[a][0] - P[b][0]) ** 2 + (P[a][1] - P[b][1]) ** 2 - g(a, b)) > mp.mpf(10) ** -15 for a, b in combinations(range(m), 2)): return None
    return np.array([[float(x), float(y)] for x, y in P])


def spread(vals, have):
    """The members of vals that are new: more than TOL from `have` and from each other (never more than the true number of new values)."""
    out = list(have)
    for v in vals:
        if all(abs(v - u) > TOL for u in out): out.append(v)
    return out


def candidates(P, old, b):
    m = len(P); C = []; low = old[:-1]
    for i, j in combinations(range(2 * b + 2), 2):                    # at least m - 2b >= 2 old distances if no new one occurs three times
        u = P[j] - P[i]; d = np.hypot(*u); u = u / d; n = np.array([-u[1], u[0]])
        for r, s in product(low, repeat=2):
            x = (r * r - s * s + d * d) / (2 * d); h = r * r - x * x
            if h > -1e-9: C += [P[i] + x * u + e * math.sqrt(max(h, 0)) * n for e in (1, -1)]
    if b:
        for i, j, k in combinations(range(m), 3):
            M = 2 * np.array([P[j] - P[i], P[k] - P[i]])
            if abs(np.linalg.det(M)) > 1e-12: C.append(np.linalg.solve(M, [P[j] @ P[j] - P[i] @ P[i], P[k] @ P[k] - P[i] @ P[i]]))
    good = []; k = len(old)
    for q in C:
        d = np.hypot(*(P - q).T)
        if d.min() < TOL or d.max() > old[-1] + TOL or any(np.hypot(*(q - g)) < TOL / 10 for g, _ in good): continue
        w = spread(d, old)
        if len(w) - k <= b: good.append((q, w[k:]))
    return good


def fill(P, old, b, need):
    """(number of candidates, largest number that fits, sets of `need` points)"""
    G = candidates(P, old, b); k = len(old); hits = []; best = 0
    def go(ch, have, pool):
        nonlocal best; best = max(best, len(ch))
        if len(ch) == need: hits.append([G[i][0].tolist() for i in ch]); return
        for a, i in enumerate(pool):
            if len(ch) + len(pool) - a < need: return
            w = spread(G[i][1] + [np.hypot(*(G[i][0] - G[j][0])) for j in ch], have)
            if len(w) <= k + b: go(ch + [i], w, pool[a + 1:])
    go([], old, list(range(len(G)))); return len(G), best, hits


def formal(m, v, L, s, names, b):
    """The number of points q named by `names` with at most b new distances, for a real solution s that need not come from points: with squared
    distances and the scalar product of the frame T, which exist for any solution."""
    E = list(combinations(range(m), 2)); w = {r: (mp.mpf(1) if L[r] == 1 else s[str(L[r])]) for r in L}; eq = lambda x, y: abs(x - y) < mp.mpf(10) ** -20 * (1 + abs(x)); top = max(w); found = []
    g = lambda i, j: mp.mpf(0) if i == j else w[v[E.index((min(i, j), max(i, j)))]]
    A = (0, 1, 2); M = mp.matrix(2, 2)
    for i in (1, 2):
        for j in (1, 2): M[i - 1, j - 1] = (g(0, i) + g(0, j) - g(i, j)) / 2
    assert abs(mp.det(M)) > mp.mpf(10) ** -20
    P = [mp.lu_solve(M, mp.matrix([(g(0, a) + g(0, i) - g(a, i)) / 2 for i in (1, 2)])) for a in range(m)]
    d2 = lambda p, q: ((p - q).T * M * (p - q))[0]
    assert all(eq(d2(P[i], P[j]), g(i, j)) for i, j in E)
    for n in names:
        T = n[1][:3]; rho = [w[r] for r in n[2]] if n[0] == 'old' else [0, 0, 0]          # 2 q.(p_i - p_0) = |p_i|^2 - |p_0|^2 - rho_i + rho_0
        B = mp.matrix(2, 2); c = mp.matrix(2, 1); N2 = lambda p: (p.T * M * p)[0]
        for i in (1, 2):
            u = M * (P[T[i]] - P[T[0]]); B[i - 1, 0], B[i - 1, 1] = 2 * u[0], 2 * u[1]; c[i - 1] = N2(P[T[i]]) - N2(P[T[0]]) - rho[i] + rho[0]
        assert abs(mp.det(B)) > mp.mpf(10) ** -20; q = mp.lu_solve(B, c); D = [d2(q, p) for p in P]; new = []
        if any(eq(x, w[top]) for x in D) or any(eq(x, 0) for x in D): continue
        for x in D:
            if not any(eq(x, y) for y in list(w.values()) + new): new.append(x)
        if len(new) <= b and all(max(abs(q[0] - f[0]), abs(q[1] - f[1])) > mp.mpf(10) ** -15 for f in found): found.append(q)
    return len(found)


def hitting(m, size):
    """Triples such that every subset of `size` points contains one of them (greedy)."""
    S = [set(s) for s in combinations(range(m), size)]; T = []
    while S: t = max(combinations(range(m), 3), key=lambda t: sum(set(t) <= s for s in S)); T.append(t); S = [s for s in S if not set(t) <= s]
    return T


def solve(m, pat):
    t0 = time.time(); v = list(map(int, pat)); k = max(v); b = TOTAL - k; E = list(combinations(range(m), 2)); order = list(dict.fromkeys(v)); p = tuple(order.index(x) for x in v)
    X, eq = minors(p); _, val = fd.length_symbols(p); V = list(map(str, X)); assert set(v) == set(range(1, k + 1))
    L = {order[i]: val[i] for i in range(k)}                                              # rank -> squared distance (symbol or 1)
    F = [st(f) for f in fd._nondegeneracy_factors(p)]; out = dict(p=pat, k=k); I = basis(V, eq)
    d, I = saturated(V, I, F); out['dim'] = d; hits = []; stat = dict(K=0, cand=0, best=0); seen = set()
    def member(x):
        """Numerical K at a solution x, if the distances are positive and in the right order; then add points."""
        s = dict(zip(V, x)); w = {r: (mp.mpf(1) if L[r] == 1 else s[str(L[r])]) for r in L}
        if w[1] <= 0 or any(w[r] >= w[r + 1] for r in range(1, k)): return
        P = place(m, {e: w[r] / w[k] for e, r in zip(E, v)})
        if P is None: return
        key = tuple(round(float(w[r] / w[k]), 12) for r in range(1, k + 1))
        if key in seen: return
        seen.add(key); c, best, h = fill(P, [math.sqrt(float(w[r] / w[k])) for r in range(1, k + 1)], b, N - m)
        stat['K'] += 1; stat['cand'] = max(stat['cand'], c); stat['best'] = max(stat['best'], best); hits.extend([P.tolist() + q for q in h])
    if d == 0:
        for x in roots(V, I): member(x)
    elif d == 1:
        assert b <= 1, 'curve with b > 1'
        g = lambda a, c: L[v[E.index((min(a, c), max(a, c)))]]
        T = [(0, 1, 2)] if b == 0 else hitting(m, 4); conds = []
        if b == 0: T = [min(combinations(range(m), 3), key=lambda t: len({v[E.index(e)] for e in combinations(t, 2)}))]
        for t in T:
            for r in product(range(1, k), repeat=3):
                D = lambda a, c: 0 if a == c else L[r[a]] if c == 3 else L[r[c]] if a == 3 else g(t[a], t[c])
                M = sp.Matrix(3, 3, lambda i, j: D(i, 3) + D(j, 3) - D(i, j)); conds.append((('old', t, r), sp.expand(M.det(method='berkowitz'))))
        if b:
            for Q in combinations(range(m), 4): conds.append((('circle', Q), sp.expand(sp.Matrix(4, 4, lambda i, j: 0 if i == j else g(Q[i], Q[j])).det(method='berkowitz'))))
        out['generic'] = []; uniq = {}
        for name, f in conds: uniq.setdefault(st(f) if f != 0 else '0', []).append(name)
        for f, names in uniq.items():
            x = None if f == '0' else roots(V, I + [f])
            if x is None:                                                                  # f vanishes on some component
                out['generic'] += names; dj, J = (-1, []) if f == '0' else saturated(V, I, [f])   # the other components
                x = [] if dj < 1 else roots(V, J + [f]); assert x is not None
            for y in x: member(y)
        own = {(t, r) for t in T for r in product(range(1, k), repeat=3) if any(all(v[E.index((min(a, j), max(a, j)))] == x for a, x in zip(t, r)) for j in range(m) if j not in t)}
        out['generic'] = [n for n in out['generic'] if n[1:] not in own]                    # q is not a point of K
        if len(out['generic']) >= (N - m if b == 0 else 1):                                # if b = 0, every such q belongs to one entry (T, r)
            C, rest = components(V, I); W = V + ['y0', 'y1']; rng = random.Random(2); out['counts'] = []
            if rest:
                for x in roots(W, rest): member(x)
            for J in C:                                                                    # an arbitrary member has at least the candidates that exist always
                got = R0 = None
                for trial in range(200):
                    z = ''.join(f'+{rng.randint(1, 9)}*{x}' for x in V)[1:] + f'-{rng.randint(1, 60 + 5 * trial)}'
                    for x in roots(W, J + [z]):
                        R0 = x
                        c0 = stat['K']; stat['cand'] = 0; member(x)
                        if stat['K'] > c0: got = stat['cand'] if got is None else min(got, stat['cand'])
                    if got is not None: break
                if got is None:                                                            # three points of K on a line for every solution?  K is strictly convex
                    for x, y, z in combinations(range(m), 3):
                        A, B, D = g(x, y), g(x, z), g(y, z); h = sp.expand(4 * A * B - (A + B - D) ** 2)
                        if h == 0 or R0 is not None and abs(sp.lambdify(X, h, 'mpmath')(*R0[:len(X)])) < mp.mpf(10) ** -15 and roots(W, J + [st(h)]) is None: got = 0; break
                if got is None:                                                            # no realisation in the right order was found: count at any real solution
                    for trial in range(200):
                        z = ''.join(f'+{rng.randint(1, 9)}*{x}' for x in V)[1:] + f'-{rng.randint(1, 60 + 5 * trial)}'; R = roots(W, J + [z])
                        if R: got = formal(m, v, L, dict(zip(V, R[0])), out['generic'], b); break
                out['counts'].append(got)
    else: assert d == -1, f'dimension {d}'
    out.update(stat, hits=hits, sec=round(time.time() - t0, 1)); return out


def job(a):
    if a[1] in SPECIAL: return dict(p=a[1], special=SPECIAL[a[1]])
    try: return solve(*a)
    except Exception as e: return dict(p=a[1], error=repr(e)[:300])


if __name__ == '__main__':
    from fifteen_points import canon, compress
    m = int(sys.argv[1]); op = gzip.open if sys.argv[2].endswith('.gz') else open; W = set()
    for l in op(sys.argv[2], 'rt'): W |= {''.join(map(str, canon(m, compress(tuple(map(int, p)))))) for p in json.loads(l)['patterns']}
    done = {r['p'] for r in map(json.loads, open(sys.argv[3])) if 'error' not in r} if os.path.exists(sys.argv[3]) else set(); W = sorted(W - done)
    print(m, 'patterns to do', len(W), flush=True)
    if len(sys.argv) > 5: W = W[::int(sys.argv[5])]
    with get_context('spawn').Pool(int(sys.argv[4]), maxtasksperchild=4) as pool, open(sys.argv[3], 'a') as fh:
        for r in pool.imap_unordered(job, [(m, p) for p in W]): fh.write(json.dumps(r) + '\n'); fh.flush()
