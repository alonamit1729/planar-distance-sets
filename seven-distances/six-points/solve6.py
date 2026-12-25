"""Solve every six-point pattern with exactly seven distances: msolve real root isolation, self-contained.

A pattern is a partition of the 15 pairs of K6 into seven classes, written as a restricted-growth string of 15 digits
(pairs in the order 01 02 03 04 05 12 13 ... 45; the pair 01 has class 0). Unknowns: the squared distances s1..s6 of
classes 1..6, with class 0 equal to 1. Equations: all 3x3 minors of the 5x5 matrix C_ij = (s_0i + s_0j - s_ij)/2,
i, j = 1..5 (rank <= 2: the six points lie in a plane). Inequation: the seven values are distinct and non-zero, imposed by
three Rabinowitsch variables t0, t1, t2, each inverting the product of one third of the 27 factors s_c, s_c - 1, s_a - s_b.
(One variable for the whole product is the textbook form; the split is equivalent and makes msolve about 100x faster.)
msolve needs expanded integer polynomials (it reads anything else silently wrong).
A real solution is a configuration when C is positive semidefinite (eigenvalues at 40 digits, threshold 1e-25).

usage: python3 solve6.py SHARD NSHARDS PATTERNFILE OUT.jsonl [TIMEOUT]
       one JSON line per pattern: [pattern, fewest distances on five points, seconds, status, #real solutions,
       configurations: the squared distances of classes 0..6 / the largest (14 digits), one per similarity class]; status
       zerodim | empty | posdim | timeout.
       (The first full run, on AWS, wrote each configuration as its sorted values and so merged two non-similar
       configurations of one pattern with the same distance values; recount.py restores them.)
       An identically zero 3x3 minor is skipped (the first full run passed it to msolve as 'nan', which made msolve
       report no solutions; the 2,681 patterns affected were rerun).
       Restartable: patterns already in OUT are skipped."""
import sys, os, json, time, itertools, subprocess, re
from fractions import Fraction
import sympy as sp
import mpmath as mp
mp.mp.dps = 40
E6 = list(itertools.combinations(range(6), 2))
S = sp.symbols('s1:7')
MSOLVE = os.environ.get('MSOLVE', 'msolve')
TMP = os.environ.get('TMPDIR', '/tmp')

def ps(e):
    return str(sp.expand(e)).replace('**', '^').replace(' ', '')

FAC = list(S) + [s - 1 for s in S] + [a - b for a, b in itertools.combinations(S, 2)]
T = sp.symbols('t0:3')
HALF = [ps(T[i] * sp.Mul(*FAC[i::3]) - 1) for i in range(3)]
VV = ['t0', 't1', 't2'] + [str(s) for s in S]

def minors(col):
    val = [sp.Integer(1)] + list(S)
    D = {}
    for (i, j), c in zip(E6, col):
        D[i, j] = D[j, i] = val[c]
    C = sp.Matrix(5, 5, lambda i, j: D[0, i + 1] + D[0, j + 1] - (D[i + 1, j + 1] if i != j else 0))   # twice the Gram matrix
    out = set()
    for r in itertools.combinations(range(5), 3):
        for c in itertools.combinations(range(5), 3):
            m = sp.expand(C.extract(list(r), list(c)).det())
            if m == 0:
                continue   # identically zero minor (dividing by its content would give nan, which msolve reads as 'no solutions')
            m = sp.expand(m / sp.gcd_terms(sp.Poly(m, *S).content()))   # primitive, integer coefficients
            out.add(ps(m))
    assert all('nan' not in p and 'zoo' not in p for p in out)
    return sorted(out)

def parse_real(out):
    s = out.replace('\n', '').replace(' ', '').rstrip(':')
    if s.startswith('[-1'): return 'empty'
    if s.startswith('[1,'): return 'posdim'
    tok = re.findall(r'-?\d+/2\^\d+|-?\d+/\d+|-?\d+|[\[\],]', s)
    def build(i):
        if tok[i] == '[':
            lst = []; i += 1
            while tok[i] != ']':
                v, i = build(i); lst.append(v)
                if tok[i] == ',': i += 1
            return lst, i + 1
        t = tok[i]
        if '^' in t:
            num, den = t.split('/'); b, e = den.split('^'); return Fraction(int(num), int(b) ** int(e)), i + 1
        return Fraction(t), i + 1
    tree, _ = build(0)
    return [[(a, b) for a, b in sol] for sol in tree[1][1]]

def run_msolve(polys, timeout):
    a = os.path.join(TMP, f's6_{os.getpid()}.in'); b = os.path.join(TMP, f's6_{os.getpid()}.out')
    open(a, 'w').write(','.join(VV) + '\n0\n' + ',\n'.join(polys) + '\n')
    if os.path.exists(b): os.remove(b)
    r = subprocess.run([MSOLVE, '-f', a, '-o', b, '-p', '160', '-t', os.environ.get('MSOLVE_THREADS', '1')],
                       capture_output=True, timeout=timeout)
    if r.returncode != 0 or not os.path.exists(b):
        raise RuntimeError(f'msolve failed (exit {r.returncode}; -9 is usually out of memory)')
    return open(b).read()

def psd(col, v):
    val = [mp.mpf(1)] + v; D = mp.zeros(6, 6)
    for (i, j), c in zip(E6, col): D[i, j] = D[j, i] = val[c]
    G = mp.matrix(5, 5)
    for i in range(1, 6):
        for j in range(1, 6): G[i - 1, j - 1] = (D[0, i] + D[0, j] - D[i, j]) / 2
    ev = sorted(mp.eigsy(G)[0])
    return ev[0] > -mp.mpf(10) ** -25 and ev[2] < mp.mpf(10) ** -25

def solve(col, timeout=600):
    try:
        r = parse_real(run_msolve(minors(col) + HALF, timeout))
    except subprocess.TimeoutExpired:
        return 'timeout', 0, []
    if isinstance(r, str): return r, 0, []
    conf = []; seen = set()
    for q in r:
        v = [mp.mpf(Fraction(a + b).numerator) / (2 * Fraction(a + b).denominator) for a, b in q[3:]]
        if psd(col, v):
            vals = [mp.mpf(1)] + v; top = max(vals)
            key = [mp.nstr(x / top, 14) for x in vals]          # values of classes 0..6, scaled to max 1
            k = canon(col, vals)
            if k not in seen: seen.add(k); conf.append(key)
    return 'zerodim', len(r), conf

VPERM = [[E6.index(tuple(sorted((p[i], p[j])))) for i, j in E6] for p in itertools.permutations(range(6))]

def canon(col, vals):
    """similarity class of the configuration: least relabelling of its edges by value rank, plus the scaled values"""
    order = sorted(range(7), key=lambda c: vals[c]); rank = {c: i for i, c in enumerate(order)}
    e = [rank[c] for c in col]; top = max(vals)
    return min(tuple(e[k] for k in p) for p in VPERM), tuple(mp.nstr(vals[c] / top, 12) for c in order)

if __name__ == '__main__':
    sh, ns, FN, OUT = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    TMO = int(sys.argv[5]) if len(sys.argv) > 5 else 600
    done = set()
    if os.path.exists(OUT): done = {json.loads(l)[0] for l in open(OUT)}
    fo = open(OUT, 'a')
    for k, l in enumerate(open(FN)):
        if k % ns != sh: continue
        w = l.split()
        if not w: continue
        s, m = w[0], (w[1] if len(w) > 1 else -1)   # the pattern list may give just the pattern
        if s in done: continue
        col = tuple(map(int, s)); t = time.time()
        try:
            st, n, conf = solve(col, TMO)
        except Exception as e:
            st, n, conf = 'error ' + repr(e)[:200], 0, []
            print(s, st, file=sys.stderr, flush=True)
        fo.write(json.dumps([s, int(m), round(time.time() - t, 3), st, n, conf]) + '\n'); fo.flush()
