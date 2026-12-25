"""Run last: convert a published list of 12-point sets to the input format of rigid.cpp.
Usage: python3 compare.py LIST.json OUT.txt      entries [values, pattern, ...], pairs in the order 01,02,...,0b,12,...
A value is a rational number or [minimal polynomial, highest degree first; index of the real root, from the smallest]."""
import json, sys, itertools
from fractions import Fraction
from mpmath import mp, mpf, polyroots
mp.dps = 80
def val(v):
    if isinstance(v, (str, int)): f = Fraction(v); return mpf(f.numerator)/f.denominator
    co, i = v; r = sorted(z.real for z in polyroots([mpf(Fraction(c).numerator)/Fraction(c).denominator for c in co], maxsteps=500, extraprec=400) if abs(z.imag) < mpf(10)**-50)
    return r[i]
def values(v, c):
    if not any(isinstance(x, float) for x in v): return [val(x) for x in v]
    # the list gives four decimals: take the real solution of the pattern that is nearest
    import lift, tempfile
    m = {}; pat = [m.setdefault(x, len(m)) for x in c]
    S = lift.job((0, "".join(map(str, pat)), tempfile.mkdtemp()))["sols"]; best = None
    for s in S:
        x = [mpf(1)]+[mpf(t) for t in s]; x = [x[m[q]] for q in range(len(v))]; lo = min(x); x = [t/lo for t in x]
        w = max(abs(t-u) for t, u in zip(x, v)); best = min(best, (w, x)) if best else (w, x)
    assert best[0] < 1e-3; return best[1]
lex = [(i, j) for i in range(12) for j in range(i+1, 12)]
with open(sys.argv[2], "w") as f:
    for i, e in enumerate(json.load(open(sys.argv[1]))):
        v, c = e[0], e[1]; m = {p: x for p, x in zip(lex, c)}
        c = [m[a, b] for b in range(12) for a in range(b)]
        print(i, "".join(map(str, c)), *[mp.nstr(x, 60) for x in values(v, c)], file=f)
