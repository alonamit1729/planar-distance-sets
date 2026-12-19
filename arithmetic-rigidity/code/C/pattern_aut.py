"""Pattern automorphisms vs geometric symmetries of small extremizers. [COMPUTED]
Aut(~) = permutations pi of P with  d(p,q)=d(r,s) <=> d(pi p,pi q)=d(pi r,pi s);
Sym(P) = those fixing every distance class (= induced by isometries of P).
[Aut:Sym] bounds the group H of 'exotic' Galois conjugations (journal C, Prop. 2.6).
Also checks triangle-connectivity (journal C, Lemma 2.8) for lattice sets."""
import cmath, math, itertools, sys
def classes(pts):
    n = len(pts); key = {}; col = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                d = round(abs(pts[i]-pts[j])**2, 7)
                col[i][j] = key.setdefault(d, len(key)+1)
    return col, len(key)
def aut(pts):
    col, D = classes(pts); n = len(pts); count = [0, 0]
    img = [-1]*n; used = [False]*n; cmap = {}; rmap = {}
    def rec(i):
        if i == n:
            count[0] += 1
            if all(k == v for k, v in cmap.items()): count[1] += 1
            return
        for t in range(n):
            if used[t]: continue
            added = []; ok = True
            for j in range(i):
                c = col[i][j]; c2 = col[t][img[j]]
                if c in cmap:
                    if cmap[c] != c2: ok = False; break
                elif c2 in rmap: ok = False; break
                else: cmap[c] = c2; rmap[c2] = c; added.append((c, c2))
            if ok:
                img[i] = t; used[t] = True; rec(i+1); used[t] = False; img[i] = -1
            for c, c2 in added: del cmap[c]; del rmap[c2]
    rec(0)
    return D, count[0], count[1]
def tri_connected(pts):
    """graph on equilateral triangles of the MINIMUM distance; adjacent if sharing an edge;
    connected and covering all points?"""
    n = len(pts); m = min(abs(pts[i]-pts[j]) for i in range(n) for j in range(i))
    adj = lambda i, j: abs(abs(pts[i]-pts[j]) - m) < 1e-7
    T = [t for t in itertools.combinations(range(n), 3) if adj(t[0],t[1]) and adj(t[1],t[2]) and adj(t[0],t[2])]
    if not T: return False
    seen = {0}; stack = [0]
    while stack:
        a = stack.pop()
        for b in range(len(T)):
            if b not in seen and len(set(T[a]) & set(T[b])) == 2: seen.add(b); stack.append(b)
    return len(seen) == len(T) and set().union(*[set(T[i]) for i in seen]) == set(range(n))
w = cmath.exp(1j*math.pi/3)
def hexagon(s): return [(a, b) for a in range(-s, s+1) for b in range(-s, s+1) if abs(a+b) <= s]
def emb(L): return [a + b*w for a, b in L]
def ngon(n): return [cmath.exp(2j*math.pi*t/n) for t in range(n)]
H2 = hexagon(2); corners = [(2,0),(0,2),(-2,2),(-2,0),(0,-2),(2,-2)]
T12 = [(a, b) for a in range(-3, 4) for b in range(-3, 4) if (3*a-1)**2 + (3*a-1)*(3*b-1) + (3*b-1)**2 <= 21]
ex = {
 'k=2 pentagon': ngon(5), 'k=3 heptagon': ngon(7), 'k=3 hexagon+centre': emb(hexagon(1)),
 'k=4 nonagon': ngon(9), 'k=5 12 pts (1,2)-hexagon': emb(T12),
 'k=6 13 pts H2 minus 6 corners': emb([p for p in H2 if p not in corners]),
 'k=7 16 pts H2 minus corners 0,2,4': emb([p for p in H2 if p not in corners[0::2]]),
 'k=7 16 pts H2 minus corners 0,1,2': emb([p for p in H2 if p not in corners[0:3]]),
 'k=8 19 pts H2': emb(H2), 'k=15 37 pts H3': emb(hexagon(3)),
}
# 9-point 4-distance subsets of T12 obtained by deleting 3 points
seen = 0
for rem in itertools.combinations(range(12), 3):
    S = [p for i, p in enumerate(T12) if i not in rem]
    if classes(emb(S))[1] == 4 and seen < 1:
        ex['k=4 9 pts T12 minus 3 (first found)'] = emb(S); seen += 1
for name, pts in ex.items():
    if len(pts) > 20 and '--big' not in sys.argv:
        D = classes(pts)[1]; print(f"{name:38s} n={len(pts):2d} D={D:2d} (aut skipped) tri-connected={tri_connected(pts)}"); continue
    D, A, S = aut(pts)
    print(f"{name:38s} n={len(pts):2d} D={D:2d} |Aut(~)|={A:3d} |Sym|={S:3d} index={A//S}  tri-connected={tri_connected(pts)}", flush=True)
