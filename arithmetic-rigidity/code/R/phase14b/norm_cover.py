#!/usr/bin/env python3
# R, phase 14b.  How many of the norms whose type lies in the admissible region are realised as distances?
#   U_box = #{nu in N(O_K): 0<rho1(nu)<=4R^2, |rho2(nu)|<=4R^2}   (upper bound for D(full box))
#   U_dia = #{nu in N(O_K): 0<rho1(nu)<=4R^2, |rho2(nu)|<=R^2}    (upper bound for D(diamond))
# Norms are enumerated through reduced representatives (|x|,|y| <= sqrt(lam*|rho2|), lam = 1.7221 generates U^1 mod torsion).
import numpy as np, math, sys
from nc_subsets import lattice, normAB, D_of, lam
w1, w2 = (1-math.sqrt(13))/2, (1+math.sqrt(13))/2      # Euclidean place: A+B*w1 ; Lorentzian place: A+B*w2
mK = 1.3780
for R in [float(a) for a in sys.argv[1:]] or [7, 11]:
    out = {}
    for name, c2 in (("box", 4.0), ("dia", 1.0)):
        Rl = math.sqrt(max(lam, 1/lam)*c2)*R*1.0001
        pts, v, lim = lattice(2*R, Rl, Rl)
        A, B = normAB(*pts)
        t1 = (A+B*w1)/R**2; t2 = (A+B*w2)/R**2
        ok = (t1 > 1e-12) & (t1 <= 4) & (np.abs(t2) <= c2)
        out[name] = len(np.unique(A[ok]*(1 << 31)+B[ok]))
    pts, v, lim = lattice(R, R, R)
    n = pts.shape[1]; dia = np.abs(v[2])+np.abs(v[3]) <= R
    Db = D_of(pts, lim); Dd = D_of(pts[:, dia], lim); nd = int(dia.sum())
    # asymptotic predictions: 4 m_K n/sqrt(log n), 2 m_K n_d/sqrt(log n_d)
    pb = 4*mK*n/math.sqrt(math.log(n)); pd = 2*mK*nd/math.sqrt(math.log(nd))
    print(f"R={R:g}: n={n} D(box)={Db} U_box={out['box']} D/U={Db/out['box']:.4f} U_box/asympt={out['box']/pb:.4f} | "
          f"n_dia={nd} D(dia)={Dd} U_dia={out['dia']} D/U={Dd/out['dia']:.4f} U_dia/asympt={out['dia']/pd:.4f}", flush=True)
