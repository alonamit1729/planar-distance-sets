"""The rigid sets of the positive-dimensional patterns, with every value on its class.

curves6.py recorded the rigid (isolated) points of a positive-dimensional pattern as sorted value lists, and collate.py
rebuilt the sets from them by trying every planar assignment of the values to the classes. An assignment that lies on a
family also passed, so a few sets on families were listed as rigid (found by ChatGPT's audit, December 2026). This
script recomputes only the isolated part, as curves7.py does (the components of positive dimension are saturated away,
the zero-dimensional rest is solved by msolve), and writes each rigid point with its values in class order (class 0
first, divided by the largest), as curves7.py does. The component analysis of curves7.py is skipped.

usage: python3 rigid7.py SHARD NSHARDS PATTERNFILE OUT.jsonl"""
import sys, os, json, time, random, subprocess
import sympy as sp, mpmath as mp
from curves6 import ms, gb, ex, dimdeg, saturate, realpts, minors, psd, S, SN

def isolated(col, rng):
    J = gb(ms(SN, minors(col), ['-g', '2']))
    if J == ['1']: return []
    cur = J
    while True:
        d, m = dimdeg(cur)
        if d <= 0: break
        A = [[rng.randint(1, 30) for _ in S] for _ in range(d + 1)]; Y = sp.symbols(f'y0:{d+1}')
        E = gb(ms(SN + [str(y) for y in Y], cur + [ex(Y[k] - sum(a * s for a, s in zip(A[k], S))) for k in range(d + 1)],
                  ['-e', '6', '-g', '2']))
        f = sp.Integer(0)
        for g in E: f = sp.gcd(f, sp.sympify(g.replace('^', '**')))
        F = sp.Mul(*[g for g, e in sp.factor_list(f)[1]]); Ydef = [(Y[k], sum(a * s for a, s in zip(A[k], S))) for k in range(d + 1)]
        cur = saturate(cur, sp.expand(F), Ydef)
        if cur == ['1']: return []
    out = []
    if dimdeg(cur)[0] == 0:
        r = realpts(cur)
        for v in (r if isinstance(r, list) else []):
            if psd(col, v):
                vals = [mp.mpf(1)] + v; top = max(vals); key = [mp.nstr(x / top, 14) for x in vals]
                if key not in out: out.append(key)
    return out

if __name__ == '__main__':
    sh, ns, FN, OUT = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    done = {tuple(json.loads(l)['col']) for l in open(OUT)} if os.path.exists(OUT) else set()
    fo = open(OUT, 'a')
    for k, l in enumerate(open(FN)):
        if k % ns != sh or not l.strip(): continue
        col = tuple(map(int, l.split()[0]))
        if col in done: continue
        t = time.time()
        try: rec = {'col': list(col), 'rigid': isolated(col, random.Random(str(col))), 'status': 'ok'}
        except Exception as e: rec = {'col': list(col), 'status': 'error ' + repr(e)[:300]}
        rec['sec'] = round(time.time() - t, 2); fo.write(json.dumps(rec) + '\n'); fo.flush()
