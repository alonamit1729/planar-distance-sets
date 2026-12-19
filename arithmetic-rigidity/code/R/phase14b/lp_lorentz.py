#!/usr/bin/env python3
# R, phase 14b. Lorentzian two-set constant, restricted class: W=W' subset R^2, sections W_x = [-a(x)/2, a(x)/2].
# Then image {(x-x')(y-y')} = [-m, m], m = sup |x-x'| (a(x)+a(x'))/2, measure 2m = sup |x-x'|(a(x)+a(x')).
# LP: maximise int a subject to |x-x'|(a(x)+a(x')) <= 1.  Ratio image/|W| = 1/optimum.  Diamond gives 1.
import numpy as np, sys
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
for N in [int(s) for s in sys.argv[1:]] or [60, 120, 240]:
    xs = (np.arange(N)+0.5)/N*2-1      # support in [-1,1] (scale invariant problem; support length is free via a=0)
    h = 2.0/N
    I, J = np.triu_indices(N, 1)
    # conservative: use the largest distance between the two cells, |xi-xj|+h
    dist = np.abs(xs[I]-xs[J]) + h
    rows = np.arange(len(I))
    Aub = coo_matrix((np.concatenate([dist, dist]), (np.concatenate([rows, rows]), np.concatenate([I, J]))), shape=(len(I), N)).tocsr()
    # same-cell constraint: h * 2a <= 1
    res = linprog(-np.ones(N)*h, A_ub=Aub, b_ub=np.ones(len(I)), bounds=[(0, 1/(2*h))]*N, method='highs')
    a = res.x
    print(f"N={N}: max int a = {-res.fun:.5f}  -> ratio image/area = {1/(-res.fun):.5f}  (diamond: 1; lemma: >= 1/2)")
    if N <= 120:
        print("   a(x) profile:", np.round(a[::max(1,N//30)], 3))
