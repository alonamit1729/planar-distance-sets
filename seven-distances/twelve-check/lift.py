"""Real 12-point sets with the patterns found modulo primes. Usage: python3 lift.py WORKDIR found_fam.txt OUT.txt [jobs]
Solves each pattern over Q with msolve and writes "index pattern x_0 x_1 ..." lines for rigid.cpp, which places the points,
checks all 66 distances and removes similar copies. Prints the patterns that have no real solution."""
import sys, os, subprocess, itertools
from multiprocessing import Pool
import solve
from solve import pr, add, mul
def equations(pat, n):
    # with p_0, p_a, p_b not collinear, the 3x3 minors bordering their 2x2 Gram matrix say that all points are in one plane
    k = max(pat)+1; nw = 4; N = k-1+nw; e = lambda i: tuple(1 if t == i else 0 for t in range(N)); one = {(0,)*N: 1}
    X = [one]+[{e(i): 1} for i in range(k-1)]; G = {}
    for i in range(1, n):
        for j in range(1, n):
            G[i, j] = {m: 2*c for m, c in X[pat[pr(0, i)]].items()} if i == j else add(add(X[pat[pr(0, i)]], X[pat[pr(0, j)]]), X[pat[pr(i, j)]], -1)
    out = {}
    for A, B in itertools.chain(((( a, b, i), (a, b, j)) for a, b in ((1, 2), (1, 3), (2, 3)) for i in range(1, n) for j in range(i, n) if not {i, j} & {a, b})):
        d = {}
        for p, sg in (((0,1,2),1),((1,2,0),1),((2,0,1),1),((0,2,1),-1),((2,1,0),-1),((1,0,2),-1)):
            d = add(d, mul(mul(G[A[0], B[p[0]]], G[A[1], B[p[1]]]), G[A[2], B[p[2]]]), sg)
        if d: out[tuple(sorted(d.items()))] = d
    out = list(out.values()); fac = [X[i] for i in range(1, k)]+[add(X[i], X[j], -1) for i in range(k) for j in range(i)]
    for w in range(nw):
        f = {e(k-1+w): 1}
        for g in fac[w::nw]: f = mul(f, g)
        out.append(add(f, one, -1))
    return k, nw, out
def job(a):
    solve.equations = equations
    i, line, wd = a; return solve.job((i, line, wd))
if __name__ == "__main__":
    wd, fn, out = sys.argv[1:4]; L = [l.split() for l in open(fn)]
    with Pool(int(sys.argv[4]) if len(sys.argv) > 4 else 4) as p, open(out, "w") as f:
        none = many = 0
        for r in p.imap(job, [(i, l[2], wd) for i, l in enumerate(L)]):
            if r["dim"] == 1: many += 1; print("infinitely many solutions:", r["pat"])
            if r["dim"] == -1 or (r["dim"] == 0 and not r["sols"]): none += 1; print("no", "complex" if r["dim"] < 0 else "real", "solution:", *L[r["i"]])
            for s in r["sols"]: print(r["i"], r["pat"], 1, *s, file=f)
    print(len(L), "patterns,", none, "without real solution,", many, "with infinitely many")
