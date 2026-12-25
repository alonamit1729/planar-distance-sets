"""Solve every seven-point pattern of L7.txt with msolve (real solutions, colour 0 = squared distance 1).
Usage: python3 solve.py WORKDIR OUT.jsonl [jobs]
Each line of the output: {"i": index, "pat": string, "dim": 0 | 1 | -1, "sols": [[x_1, ...], ...]} with 60-digit decimals.
dim -1: no complex solution, 1: infinitely many (treated in families.cpp)."""
import sys, os, re, json, subprocess, itertools
from fractions import Fraction
from multiprocessing import Pool
from mpmath import mp, mpf
mp.dps = 80
pr = lambda i, j: j*(j-1)//2+i if i < j else i*(i-1)//2+j

def mul(a, b):
    r = {}
    for m, c in a.items():
        for n, d in b.items():
            e = tuple(x+y for x, y in zip(m, n)); r[e] = r.get(e, 0)+c*d
    return {m: c for m, c in r.items() if c}
def add(a, b, s=1):
    r = dict(a)
    for m, c in b.items():
        r[m] = r.get(m, 0)+s*c
        if not r[m]: del r[m]
    return r

def equations(pat, n):
    """3x3 minors of the Gram matrices, x_0 = 1, plus Rabinowitsch equations for distinct nonzero x."""
    k = max(pat)+1; nw = NW if k > 2 else 1; N = k-1+nw
    e = lambda i: tuple(1 if t == i else 0 for t in range(N))
    one = {(0,)*N: 1}
    X = [one]+[{e(i): 1} for i in range(k-1)]
    out, seen = [], set()
    for b in range(n):
        q = [i for i in range(n) if i != b]
        G = {}
        for i in q:
            for j in q:
                if i == j: G[i, j] = {m: 2*c for m, c in X[pat[pr(b, i)]].items()}
                else: G[i, j] = add(add(X[pat[pr(b, i)]], X[pat[pr(b, j)]]), X[pat[pr(i, j)]], -1)
        T = list(itertools.combinations(q, 3))
        for s in range(len(T)):
            for t in range(s, len(T)):
                if b and s != t: continue
                A, B = T[s], T[t]; d = {}
                for p, sg in (((0,1,2),1),((1,2,0),1),((2,0,1),1),((0,2,1),-1),((2,1,0),-1),((1,0,2),-1)):
                    d = add(d, mul(mul(G[A[0], B[p[0]]], G[A[1], B[p[1]]]), G[A[2], B[p[2]]]), sg)
                if d:
                    key = tuple(sorted(d.items()))
                    if key[0][1] < 0: key = tuple((m, -c) for m, c in key)
                    if key not in seen: seen.add(key); out.append(d)
    fac = [X[i] for i in range(1, k)]+[add(X[i], X[j], -1) for i in range(k) for j in range(i)]
    for w in range(nw):
        f = {e(k-1+w): 1}
        for g in fac[w::nw]: f = mul(f, g)
        out.append(add(f, one, -1))
    return k, nw, out
NW = 4

def show(p, names):
    return "+".join("%d" % c+"".join("*%s^%d" % (names[i], x) for i, x in enumerate(m) if x) for m, c in sorted(p.items(), reverse=True)).replace("+-", "-")

def job(a):
    i, line, wd = a
    pat = [int(c) for c in line]; n = 7 if len(pat) == 21 else {10: 5, 15: 6, 28: 8, 66: 12}[len(pat)]
    k, nw, eqs = equations(pat, n)
    names = ["x%d" % t for t in range(1, k)]+["w%d" % t for t in range(nw)]
    # eliminate-friendly order: w's first
    f, g = f"{wd}/s{i}.in", f"{wd}/s{i}.out"
    order = names[k-1:]+names[:k-1]
    open(f, "w").write(",".join(order)+"\n0\n"+",\n".join(show(p, names) for p in eqs)+"\n")
    subprocess.run(["msolve", "-f", f, "-o", g, "-p", "256"], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=3600)
    s = open(g).read().strip().rstrip(":"); os.remove(f); os.remove(g)
    if s.startswith("[-1]"): return dict(i=i, pat=line, dim=-1, sols=[])
    if s.startswith("[1,"): return dict(i=i, pat=line, dim=1, sols=[])
    # every number is "N", "N / 2^e" or "N / D": read it exactly
    s = re.sub(r"(-?\d+)(?:\s*/\s*(\d+)(?:\^(\d+))?)?", lambda m: 'F(%s,%s)' % (m[1], "1" if not m[2] else m[2] if not m[3] else str(int(m[2])**int(m[3]))), s)
    r = eval(s, {"__builtins__": {}, "F": Fraction})
    assert r[0] == 0 and r[1][0] == 1
    sols = []
    for box in r[1][1]:
        x = []
        for lo, hi in box[nw:]:
            lo, hi = [mpf(v.numerator)/v.denominator for v in (lo, hi)]
            assert abs(hi-lo) < mpf(10)**-40, (i, hi-lo)
            x.append(mp.nstr((lo+hi)/2, 60))
        sols.append(x)
    return dict(i=i, pat=line, dim=0, sols=sols)

if __name__ == "__main__":
    wd, out = sys.argv[1:3]; jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    L = open(sys.argv[4] if len(sys.argv) > 4 else wd+"/L7.txt").read().split()
    with Pool(jobs) as p, open(out, "w") as fo:
        for r in p.imap_unordered(job, [(i, l, wd) for i, l in enumerate(L)]):
            fo.write(json.dumps(r)+"\n"); fo.flush()
