"""Positive-dimensional (and hard) six-point patterns without the Rabinowitsch variables.

curves6.py first eliminates t0, t1, t2 from minors + inequations (the closure of the non-degenerate solutions). For a few
hundred patterns that step needs more than 15 GB or hours. Here we start from the ideal of the 3x3 minors alone (no t's;
its Groebner basis takes well under a second) and peel off its components by dimension with the same generic projection.
A component on which one of the 27 factors s_c, s_c - 1, s_a - s_b vanishes identically holds only degenerate points
(two equal distances, or a zero one) and is dropped; every other component is analysed exactly as in curves6.py. The
zero-dimensional part left at the end gives the isolated (rigid) configurations.

usage: python3 curves7.py SHARD NSHARDS TIMELIMIT PATTERNFILE OUT.jsonl   (same output format as curves6.py)"""
import sys, os, json, time, random, subprocess, itertools
import sympy as sp, mpmath as mp
from curves6 import (ms, gb, ex, sing, dimdeg, saturate, realpts, gram2, jrank, lin, minors, psd, S, SN, MSTIME)

def jacminors(G, c):
    """as curves6.jacminors (G plus the c x c minors of the Jacobian of c random combinations of G), with the Groebner
    basis computed by msolve: Singular's std takes far longer on the surfaces"""
    rng = random.Random(len(G)); comb = ['+'.join(f'({rng.randint(-50, 50)})*({g})' for g in G) for _ in range(c)]
    l = sing('ring r=0,(' + ','.join(SN) + '),dp; ideal q=' + ','.join(comb) + '; ideal m=minor(jacob(q),' + str(c)
             + '); int i; for(i=1;i<=size(m);i++){print(m[i]);} quit;', timeout=MSTIME)
    H = gb(ms(SN, G + [x.replace(' ', '') for x in l if x.strip() and x.strip() != '0'], ['-g', '2']))
    if H == ['1']: return -1, H
    return dimdeg(H)[0], H
FACS = [ex(s) for s in S] + [ex(s - 1) for s in S] + [ex(a - b) for a, b in itertools.combinations(S, 2)]

def degenerate(G):
    """True if some factor s_c, s_c - 1, s_a - s_b lies in the ideal G (vanishes on the whole component)"""
    l = sing('ring r=0,(' + ','.join(SN) + '),dp; ideal g=std(ideal(' + ','.join(G) + ')); int k=0; '
             + ' '.join(f'if(reduce({f},g)==0){{k=1;}}' for f in FACS) + ' print(k); quit;', timeout=600)
    return l[-1] == '1'

def process(col, rng):
    J = gb(ms(SN, minors(col), ['-g', '2']))
    rec = {'col': list(col), 'comps': [], 'rigid': [], 'method': 'no-t'}
    if J == ['1']: rec['status'] = 'empty'; return rec
    cur = J
    while True:
        d, m = dimdeg(cur)
        if d <= 0: break
        A = [[rng.randint(1, 30) for _ in S] for _ in range(d + 1)]; Y = sp.symbols(f'y0:{d+1}')
        E = gb(ms(SN + [str(y) for y in Y], cur + [ex(Y[k] - sum(a * s for a, s in zip(A[k], S))) for k in range(d + 1)],
                  ['-e', '6', '-g', '2']))
        f = sp.Integer(0)
        for g in E: f = sp.gcd(f, sp.sympify(g.replace('^', '**')))
        fac = sp.factor_list(f)[1]; Ydef = [(Y[k], sum(a * s for a, s in zip(A[k], S))) for k in range(d + 1)]
        rec.setdefault('levels', []).append({'dim': d, 'mult': m, 'degs': [sp.Poly(g, *Y).total_degree() for g, e in fac]})
        F = sp.Mul(*[g for g, e in fac])
        for g, e in fac:
            Pg = saturate(cur, sp.expand(sp.cancel(F / g)), Ydef, [g])
            comp = {'dim': d, 'deg': sp.Poly(g, *Y).total_degree()}
            if Pg == ['1'] or degenerate(Pg):
                comp['degenerate'] = True; rec['comps'].append(comp); continue
            hits = 0; pts = []
            for _ in range(40):
                r = realpts(Pg + [ex(l) for l in lin(rng, d)], 60)
                for v in (r if isinstance(r, list) else []):
                    if psd(col, v): hits += 1; pts.append([mp.nstr(x, 20) for x in v]); break
                if hits >= 2: break
            comp['real_psd'] = hits; comp['point'] = pts[:1]
            sd, H = jacminors(Pg, 6 - d); comp['sing_dim'] = sd
            if sd == 0:
                cand = [v for v in realpts(H) if psd(col, v)]; comp['sing_cand'] = len(cand)
                comp['sing'] = [[mp.nstr(x, 20) for x in v] for v in cand if jrank(Pg, v) < 6 - d]
            elif sd > 0: comp['sing'] = 'posdim'
            else: comp['sing'] = []
            r1 = realpts(Pg + gram2(col)); comp['rank1'] = r1 if isinstance(r1, str) else [[mp.nstr(x, 20) for x in v] for v in r1 if psd(col, v)]
            rec['comps'].append(comp)
        cur = saturate(cur, sp.expand(F), Ydef)
        if cur == ['1']: break
    if cur != ['1']:
        d, m = dimdeg(cur)
        if d == 0:
            r = realpts(cur); rec['isolated'] = 0 if isinstance(r, str) else len(r)
            for v in (r if isinstance(r, list) else []):     # realpts drops points with a zero or repeated value
                if psd(col, v):
                    vals = [mp.mpf(1)] + v; top = max(vals); key = [mp.nstr(x / top, 14) for x in vals]
                    if key not in rec['rigid']: rec['rigid'].append(key)
    rec['status'] = 'ok'; return rec

if __name__ == '__main__':
    sh, ns, LIM, FN, OUT = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), sys.argv[4], sys.argv[5]
    done = set()
    if os.path.exists(OUT): done = {tuple(json.loads(l)['col']) for l in open(OUT)}
    fo = open(OUT, 'a'); t0 = time.time()
    for k, l in enumerate(open(FN)):
        if k % ns != sh or not l.strip(): continue
        col = tuple(json.loads(l)) if l.startswith('[') else tuple(map(int, l.split()[0]))
        if col in done: continue
        if time.time() - t0 > LIM: break
        t = time.time()
        try: rec = process(col, random.Random(str(col)))
        except subprocess.TimeoutExpired: rec = {'col': list(col), 'status': 'timeout'}
        except Exception as e:
            rec = {'col': list(col), 'status': 'error ' + repr(e)[:300]}; print(col, rec['status'], file=sys.stderr, flush=True)
        rec['sec'] = round(time.time() - t, 2); fo.write(json.dumps(rec) + '\n'); fo.flush()
