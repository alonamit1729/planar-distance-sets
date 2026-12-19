"""Reviewer R: independent recomputation of C's table (journal C, section 2.4).
For every item of the cells (g(k),k), k=2..7 of the Fixed Distances catalog (read-only):
  D, |Aut(~)|, |Sym|, [F:Q] (degree of a generic combination of squared-distance ratios, 260 digits),
  |H| = number of distance-class permutations f induced by Aut(~) for which (r_f(c)/r_f(c0))_c is a
        Galois conjugate of (r_c/r_c0)_c  (Thm 2.4(a) criterion),
  triangle-connectivity (Lemma 2.5 (i),(ii)) for the minimum distance.
Aut is computed by an own backtracking and, for n <= 9, also by brute force over all n! permutations.
Exact coordinates are parsed from the catalog's 'exact' strings.  Run: python3 audit_C_table.py"""
import json, re, itertools, random
import mpmath as mp
mp.mp.dps = 260
d = json.load(open('/home/user/affinemess-website/tools/fixed-distances/data/applet_data.json'))
def parse(s):
    s = s.replace('−', '-').replace('·', '*').replace('π', '*pi')
    s = re.sub(r'(\d)√3', r'\1*sqrt(3)', s).replace('√3', 'sqrt(3)')
    s = s.replace('(2*pi', '(2*pi')
    return eval(s, {'sqrt': mp.sqrt, 'cos': mp.cos, 'sin': mp.sin, 'pi': mp.pi, '__builtins__': {}})
def classes(P):
    n = len(P); vals = []; col = {}
    for i in range(n):
        for j in range(i+1, n):
            v = abs(P[i]-P[j])**2
            for t, u in enumerate(vals):
                if abs(u-v) < mp.mpf(10)**-40: col[i, j] = col[j, i] = t; break
            else:
                vals.append(v); col[i, j] = col[j, i] = len(vals)-1
    return col, vals
def auts(n, col, D):
    """all permutations pi with a bijection f of classes, col[pi i,pi j] = f(col[i,j]); returns list of f"""
    out = []; img = [None]*n; used = [False]*n
    def rec(i, f, g):
        if i == n: out.append(tuple(f[c] for c in range(D))); return
        for t in range(n):
            if used[t]: continue
            f2 = dict(f); g2 = dict(g); ok = True
            for j in range(i):
                a = col[i, j]; b = col[t, img[j]]
                if f2.get(a, b) != b or g2.get(b, a) != a: ok = False; break
                f2[a] = b; g2[b] = a
            if ok:
                img[i] = t; used[t] = True; rec(i+1, f2, g2); used[t] = False
    rec(0, {}, {})
    return out
def brute(n, col):
    cnt = 0; pairs = list(itertools.combinations(range(n), 2))
    for p in itertools.permutations(range(n)):
        f = {}; g = {}; ok = True
        for i, j in pairs:
            a = col[i, j]; b = col[p[i], p[j]]
            if f.setdefault(a, b) != b or g.setdefault(b, a) != a: ok = False; break
        cnt += ok
    return cnt
def degree(theta, maxdeg=12):
    for deg in range(1, maxdeg+1):
        p = mp.findpoly(theta, deg, maxcoeff=10**24, tol=mp.mpf(10)**-200, maxsteps=200000)
        if p: return deg, p
    return None, None
def triconn(P):
    n = len(P); m = min(abs(P[i]-P[j]) for i in range(n) for j in range(i))
    e = lambda i, j: abs(abs(P[i]-P[j])-m) < 1e-30
    T = [t for t in itertools.combinations(range(n), 3) if e(t[0], t[1]) and e(t[0], t[2]) and e(t[1], t[2])]
    if not T: return False
    comp = {0}; todo = [0]
    while todo:
        a = todo.pop()
        for b in range(len(T)):
            if b not in comp and len(set(T[a]) & set(T[b])) == 2: comp.add(b); todo.append(b)
    return len(comp) == len(T) and len(set(itertools.chain(*T))) == n
random.seed(1)
total = 0
for key in ['5,2', '7,3', '9,4', '12,5', '13,6', '16,7']:
    cell = d['cats'][key]
    for it in cell['items']:
        total += 1
        P = [mp.mpc(parse(x), parse(y)) for x, y in it['exact']]
        Pf = [complex(float(x), float(y)) for x, y in it['coords']]
        assert max(abs(complex(a)-b) for a, b in zip(P, Pf)) < 1e-8, 'exact != coords'
        n = len(P); col, vals = classes(P); D = len(vals)
        A = auts(n, col, D); nA = len(A); nS = sum(f == tuple(range(D)) for f in A)
        br = brute(n, col) if n <= 9 else None
        w = [random.randint(1, 50) for _ in range(D)]
        theta = sum(w[c]*vals[c]/vals[0] for c in range(D))
        deg, pol = degree(theta); assert pol
        H = set()
        for f in set(A):
            th = sum(w[c]*vals[f[c]]/vals[f[0]] for c in range(D))
            if abs(mp.polyval(pol, th)) < mp.mpf(10)**-150: H.add(f)
        print(f"({key}) complete={cell['complete']} {it['label'][:34]:34s} n={n} D={D} |Aut|={nA}"
              f"{'' if br is None else ' (brute %d)' % br} |Sym|={nS} index={nA//nS} [F:Q]={deg} |H|={len(H)}"
              f" distinct class perms={len(set(A))} tri-conn={triconn(P)}", flush=True)
print('items:', total)
