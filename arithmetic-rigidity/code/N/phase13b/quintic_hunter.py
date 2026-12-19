# N phase 13b: Hunter search for all totally real quintic fields with d_F <= X.
# Hunter's theorem [SOURCE-CLAIM: Cohen, Advanced Topics in Computational Number Theory, ch. 9]: a number field K of degree n
# has alpha in O_K \ Z with 0 <= Tr(alpha) <= n/2 and T2(alpha) <= Tr(alpha)^2/n + gamma_{n-1} (|d_K|/n)^(1/(n-1)).
# n=5: gamma_4 = sqrt(2); alpha generates K (prime degree).  Totally real: T2 = c1^2 - 2 c2 for
# p = x^5 + c1 x^4 + c2 x^3 + c3 x^2 + c4 x + c5, c1 = -Tr(alpha) in {0,-1,-2}.
# This script lists a SUPERSET of the polynomials with five real roots in that range (floating point with tolerance,
# Rolle intervals for c3, c4, c5); quintic_fields.gp then tests each exactly.
import numpy as np, math, sys
X = float(sys.argv[1]); out = open(sys.argv[2], "w")
TOL = 1e-6
cnt = 0
for c1 in (0, -1, -2):
    B = c1 * c1 / 5 + math.sqrt(2) * (X / 5) ** 0.25
    c2lo = math.ceil((c1 * c1 - B) / 2 - 1e-9); c2hi = math.floor(2 * c1 * c1 / 5 + 1e-9)
    for c2 in range(c2lo, c2hi + 1):
        # p''/20 = x^3 + (3c1/5) x^2 + (3c2/10) x + c3/10
        disc = (6 * c1 / 5) ** 2 - 4 * 3 * (3 * c2 / 10)
        if disc < 0: continue
        xm = (-(6 * c1 / 5) - math.sqrt(disc)) / 6; xp = (-(6 * c1 / 5) + math.sqrt(disc)) / 6
        h = lambda x: x ** 3 + (3 * c1 / 5) * x * x + (3 * c2 / 10) * x
        c3lo = math.ceil(-10 * h(xm) - TOL); c3hi = math.floor(-10 * h(xp) + TOL)
        for c3 in range(c3lo, c3hi + 1):
            if c1 == 0 and c3 < 0: continue                      # symmetry x -> -x
            r = np.roots([1, 3 * c1 / 5, 3 * c2 / 10, c3 / 10])
            if np.max(np.abs(r.imag)) > 1e-4: continue
            r = np.sort(r.real)
            q = lambda x: x ** 4 + (4 * c1 / 5) * x ** 3 + (3 * c2 / 5) * x * x + (2 * c3 / 5) * x
            c4lo = math.ceil(-5 * q(r[1]) - TOL); c4hi = math.floor(-5 * max(q(r[0]), q(r[2])) + TOL)
            if c4hi < c4lo: continue
            c4 = np.arange(c4lo, c4hi + 1, dtype=float); n = len(c4)
            # roots of p' = 5x^4 + 4c1 x^3 + 3c2 x^2 + 2c3 x + c4  via companion matrices
            M = np.zeros((n, 4, 4)); M[:, 1, 0] = M[:, 2, 1] = M[:, 3, 2] = 1
            M[:, 0, 3] = -c4 / 5; M[:, 1, 3] = -2 * c3 / 5; M[:, 2, 3] = -3 * c2 / 5; M[:, 3, 3] = -4 * c1 / 5
            s = np.linalg.eigvals(M)
            ok = np.max(np.abs(s.imag), axis=1) < 1e-3
            s = np.sort(s.real, axis=1)
            Q = s ** 5 + c1 * s ** 4 + c2 * s ** 3 + c3 * s ** 2 + c4[:, None] * s
            lo = np.ceil(np.maximum(-Q[:, 0], -Q[:, 2]) - 1e-4); hi = np.floor(np.minimum(-Q[:, 1], -Q[:, 3]) + 1e-4)
            for i in np.nonzero(ok & (hi >= lo))[0]:
                for c5 in range(int(lo[i]), int(hi[i]) + 1):
                    if c1 == 0 and c3 == 0 and c5 < 0: continue
                    out.write(f"[1,{c1},{c2},{c3},{int(c4[i])},{c5}]\n"); cnt += 1
    print("c1", c1, "polys so far", cnt, flush=True)
out.close()
