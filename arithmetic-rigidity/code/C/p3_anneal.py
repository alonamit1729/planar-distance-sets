#!/usr/bin/env python3
"""Phase 3, Task 1(a): unstructured search.  Among the subsets S of a lattice disc with a prescribed number n
of points (density 1/2 and 1/3), minimise D(S) by simulated annealing (swap moves), and compare with the
best 'window' subsets: the n points nearest to a centre c (c over a fine grid), in the lattice and in its
ideals of small norm.  Run: python3 p3_anneal.py > p3_anneal.log  (about 3 minutes)
"""
import numpy as np, math, sys, time
rng = np.random.default_rng(20261219)

def setup(lat, R):
    m = int(1.2*R)+2
    a, b = np.meshgrid(np.arange(-m, m+1), np.arange(-m, m+1), indexing='ij')
    a = a.ravel(); b = b.ravel()
    q = (a*a+b*b) if lat == 'Zi' else (a*a+a*b+b*b)
    k = q <= R*R
    a = a[k]; b = b[k]
    da = a[:, None]-a[None, :]; db = b[:, None]-b[None, :]
    NM = (da*da+db*db) if lat == 'Zi' else (da*da+da*db+db*db)
    vals, inv = np.unique(NM, return_inverse=True)
    return a, b, inv.reshape(NM.shape), len(vals)

def D_set(ID, nv, idx):
    sub = ID[np.ix_(idx, idx)]
    c = np.bincount(sub.ravel(), minlength=nv)
    c[ID[idx[0], idx[0]]] = 0
    return int((c > 0).sum())

def window_reference(lat, a, b, ID, nv, n):
    """min D over sets 'n nearest points to c' with c in a fine grid; also inside ideals/sublattice cosets"""
    x = a.astype(float) if lat == 'Zi' else a + 0.5*b
    y = b.astype(float) if lat == 'Zi' else (math.sqrt(3)/2)*b
    best = (10**9, None, None)
    masks = {'lattice': np.ones(len(a), bool)}
    if lat == 'Zi':
        masks['ideal (1+i)'] = (a+b) % 2 == 0
        masks['ideal (2)'] = (a % 2 == 0) & (b % 2 == 0)
        masks['ideal (2+i)'] = (a+2*b) % 5 == 0
    else:
        masks['ideal (sqrt-3)'] = (a-b) % 3 == 0
        masks['ideal (2)'] = (a % 2 == 0) & (b % 2 == 0)
    for name, mk in masks.items():
        ids = np.nonzero(mk)[0]
        if len(ids) < n: continue
        for cx in np.linspace(-1.5, 1.5, 13):
            for cy in np.linspace(-1.5, 1.5, 13):
                d2 = (x[ids]-cx)**2 + (y[ids]-cy)**2
                sel = ids[np.argsort(d2, kind='stable')[:n]]
                D = D_set(ID, nv, sel)
                if D < best[0]: best = (D, name, sel)
    return best

def anneal(ID, nv, N, start, steps, T0, T1):
    inS = np.zeros(N, bool); inS[start] = True
    idx = np.nonzero(inS)[0]
    cnt = np.bincount(ID[np.ix_(idx, idx)].ravel(), minlength=nv).astype(np.int64)
    zero = ID[0, 0]; cnt[zero] = 0
    D = int((cnt > 0).sum()); best = D; bestS = inS.copy()
    for t in range(steps):
        T = T0*(T1/T0)**(t/steps)
        p = rng.choice(np.nonzero(inS)[0]); q = rng.choice(np.nonzero(~inS)[0])
        inS[p] = False
        members = np.nonzero(inS)[0]
        dec = np.bincount(ID[p, members], minlength=nv)*2
        inc = np.bincount(ID[q, members], minlength=nv)*2
        new = cnt - dec + inc
        D2 = int((new > 0).sum())
        if D2 <= D or rng.random() < math.exp(-(D2-D)/T):
            cnt = new; D = D2; inS[q] = True
            if D < best: best = D; bestS = inS.copy()
        else:
            inS[p] = True
    return best, bestS

for lat, R in [('Zw', 9.0), ('Zi', 8.5)]:
    a, b, ID, nv = setup(lat, R)
    N = len(a)
    Dfull = D_set(ID, nv, np.arange(N))
    print(f"\n=== {lat}, disc radius {R}: N = {N} points, D(M) = {Dfull}")
    for frac in [2, 3]:
        n = N//frac
        Dref, name, sel = window_reference(lat, a, b, ID, nv, n)
        print(f" n = {n} (density 1/{frac}): best window subset: D = {Dref}  [{name}]"); sys.stdout.flush()
        t0 = time.time()
        res = []
        # (i) start from the best window subset, low temperature: is it a local minimum, can it be improved?
        Db, Sb = anneal(ID, nv, N, sel, 200000, 0.3, 0.05)
        res.append(('from best window', Db))
        # (ii) random starts
        for r in range(3):
            st = rng.choice(N, n, replace=False)
            Dr, Sr = anneal(ID, nv, N, st, 600000, 2.0, 0.08)
            res.append((f'random start {r}', Dr))
        for nm, Dv in res:
            print(f"    annealing {nm:18s}: best D = {Dv}   (window reference {Dref}; D of a random n-subset is about {Dfull})")
        print(f"    time {time.time()-t0:.0f}s"); sys.stdout.flush()
