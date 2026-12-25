"""The case without seven points that see at most six distances. Usage: python3 convex.py WORKDIR N   (N = 11 or 12)

Unknown: the rank 1..7 of the distance of every pair of p_0..p_{N-1}, in strictly convex position in this cyclic order.
Conditions (all necessary):
  Q  in a convex quadrilateral the two diagonals are together longer than two opposite sides, so the ranks of the
     diagonals are not both <= those of two opposite sides, in either matching;
  D  N=12: every point has a pair of rank 7;  N=11: rank 7 exactly on the pairs {i,i+5};
  S  any seven points see all seven ranks;
  L  any five or six points that see at most six ranks have a pattern in L5.txt, L6.txt.
L is imposed lazily: solve, look for five or six points that violate L, forbid that partial pattern in all positions.
The equality patterns of the solutions are appended to WORKDIR/convex_patterns.txt, for lift.py.
The clauses are found with CaDiCaL; the final formula is then solved again from scratch with OR-Tools CP-SAT."""
import sys, itertools, time
from functools import lru_cache
from pysat.solvers import Cadical153
wd, N = sys.argv[1], int(sys.argv[2]); R = 7
E = {}
for j in range(N):
    for i in range(j): E[i, j] = E[j, i] = len(E)//2
nE = N*(N-1)//2; cnt = 0; clauses = []
def new():
    global cnt; cnt += 1; return cnt
b = [[new() for r in range(R)] for e in range(nE)]          # b[e][r]: rank of e is r+1
t = [[new() for r in range(R)] for e in range(nE)]          # t[e][r]: rank of e is <= r+1
for e in range(nE):
    clauses.append([t[e][R-1]])
    for r in range(R):
        if r: clauses += [[-t[e][r-1], t[e][r]], [-b[e][r], -t[e][r-1]], [-t[e][r], t[e][r-1], b[e][r]]]
        else: clauses += [[-t[e][0], b[e][0]]]
        clauses.append([-b[e][r], t[e][r]])
def not_both_le(e, f, g, h):   # not (rank e <= rank g and rank f <= rank h)
    le1, le2 = le(e, g), le(f, h); clauses.append([-le1, -le2])
@lru_cache(None)
def le(e, g):                  # variable that is true whenever rank e <= rank g
    v = new()
    for r in range(R): clauses.append([-t[e][r], v]+([t[g][r-1]] if r else []))   # e<=r, g>=r
    return v
for i, j, k, l in itertools.combinations(range(N), 4):
    d1, d2 = E[i, k], E[j, l]
    for s1, s2 in ((E[i, j], E[k, l]), (E[j, k], E[i, l])): not_both_le(d1, d2, s1, s2); not_both_le(d1, d2, s2, s1)
print(len(clauses), "order clauses", flush=True)
if N == 12:
    for i in range(N): clauses.append([b[E[i, j]][R-1] for j in range(N) if j != i])
else:
    D = {E[i, (i+5) % 11] for i in range(11)}
    for e in range(nE): clauses.append([b[e][R-1] if e in D else -b[e][R-1]])
for S in itertools.combinations(range(N), 7):
    es = [E[p] for p in itertools.combinations(S, 2)]
    for r in range(R): clauses.append([b[e][r] for e in es])
@lru_cache(None)
def eqv(e, f):                 # variable equivalent to rank e = rank f
    v = new(); add = []
    for r in range(R): add += [[-b[e][r], -b[f][r], v], [-v, -b[e][r], b[f][r]], [-v, -b[f][r], b[e][r]]]
    put(add); return v
eq = lambda e, f: eqv(min(e, f), max(e, f))
def put(cs):
    clauses.extend(cs)
    if sat: 
        for c in cs: sat.add_clause(c)
sat = None
# ---- lists
P = {n: [(i, j) for j in range(n) for i in range(j)] for n in (5, 6)}
IDX = {n: {**{p: q for q, p in enumerate(P[n])}, **{(p[1], p[0]): q for q, p in enumerate(P[n])}} for n in (5, 6)}
PERM = {n: [[IDX[n][s[i], s[j]] for i, j in P[n]] for s in itertools.permutations(range(n))] for n in (5, 6)}
def rgs(c):
    m = {}; return tuple(m.setdefault(x, len(m)) for x in c)
LIST = {n: {tuple(map(int, l)) for l in open(f"{wd}/L{n}.txt").read().split()} for n in (5, 6)}
LAB5 = {rgs([c[q] for q in p]) for c in LIST[5] for p in PERM[5]}
@lru_cache(None)
def allowed(c):                # c: restricted growth string
    n = 5 if len(c) == 10 else 6
    if max(c) >= 6: return True
    return c in LAB5 if n == 5 else min(rgs([c[q] for q in p]) for p in PERM[6]) in LIST[6]
def partitions(k):
    def rec(i, m, cur):
        if i == k: yield tuple(cur); return
        for x in range(m+1): yield from rec(i+1, max(m, x+1), cur+[x])
    return rec(0, 0, [])
@lru_cache(None)
def reason(c):
    """Class representatives and pairs of classes whose distinctness is needed: no pattern that has all equalities of c
    and keeps these pairs distinct is allowed."""
    k = max(c)+1; need = []
    good = [m for m in partitions(k) if allowed(rgs([m[x] for x in c]))]
    while good:                # greedy hitting set
        best = max(itertools.combinations(range(k), 2), key=lambda p: sum(m[p[0]] == m[p[1]] for m in good))
        need.append(best); good = [m for m in good if m[best[0]] != m[best[1]]]
    return need
done = set()
def forbid(c):
    n = 5 if len(c) == 10 else 6
    for rot in range(n):       # all positions of the convex n-gon, both orientations
        for s in (1, -1):
            c2 = rgs([c[IDX[n][(s*i+rot) % n, (s*j+rot) % n]] for i, j in P[n]])
            if c2 in done: continue
            done.add(c2); need = reason(c2); k = max(c2)+1; cl = [[q for q in range(len(c2)) if c2[q] == x] for x in range(k)]
            for S in itertools.combinations(range(N), n):
                e = [E[S[i], S[j]] for i, j in P[n]]
                put([[-eq(e[q[0]], e[x]) for q in cl for x in q[1:]]+[eq(e[cl[u][0]], e[cl[v][0]]) for u, v in need]])
def violations(m):
    out = set()
    for n in (5, 6):
        for S in itertools.combinations(range(N), n):
            c = rgs([m[E[S[i], S[j]]] for i, j in P[n]])
            if not allowed(c): out.add(c)
        if out: return out
    return out
def images(m):
    return {tuple(m[E[(s*i+a) % N, (s*j+a) % N]] for j in range(N) for i in range(j)) for a in range(N) for s in (1, -1)}
sat = Cadical153(bootstrap_with=clauses); sols = []; t0 = time.time(); it = 0
while sat.solve():
    M = set(x for x in sat.get_model() if x > 0); m = [next(r for r in range(R) if b[e][r] in M) for e in range(nE)]
    v = violations(m); it += 1
    if it % 20 == 0: print(f"round {it}: {len(done)} forbidden patterns, {len(clauses)} clauses, {time.time()-t0:.0f} s", flush=True)
    if v:
        for c in sorted(v, key=lambda c: (max(c), c))[:6]: forbid(c)
    else:
        im = images(m); sols.append(im); print("solution: sides", [m[E[i, (i+1) % N]]+1 for i in range(N)], len(im), "images", flush=True)
        put([[-b[e][x] for e, x in enumerate(q)] for q in im])
        with open(f"{wd}/convex_patterns.txt", "a") as f: print(N, 0, "".join(map(str, rgs([m[E[i, j]] for j in range(N) for i in range(j)]))), "convex", file=f)
        rk = [m[E[i, (i+1) % N]]+1 for i in range(N)]
        print("  rank = smaller sum of side ranks along the boundary:", all(m[E[i, j]]+1 == min(sum(rk[i:j]), sum(rk)-sum(rk[i:j])) for j in range(N) for i in range(j)), flush=True)
print(f"N={N}: CaDiCaL finds {len(sols)} solutions up to symmetry; {it} rounds, {len(done)} forbidden patterns, {len(clauses)} clauses, {time.time()-t0:.0f} s", flush=True)
from ortools.sat.python import cp_model
M = cp_model.CpModel(); X = [None]+[M.NewBoolVar("") for _ in range(cnt)]
for c in clauses: M.AddBoolOr([X[x] if x > 0 else X[-x].Not() for x in c])
s = cp_model.CpSolver(); s.parameters.num_workers = int(sys.argv[3]) if len(sys.argv) > 3 else 4; s.parameters.max_time_in_seconds = 3000
print("CP-SAT on the final formula (found solutions excluded):", s.StatusName(s.Solve(M)), f"{s.WallTime():.0f} s")
