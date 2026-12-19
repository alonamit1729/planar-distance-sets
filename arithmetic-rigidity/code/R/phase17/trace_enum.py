# Independent check of Prop 16.4(b) for type (1,0,2): reciprocal degree-10 units with exactly 2 roots on the circle,
# no real roots, M <= B.  Enumerate the trace polynomial Q(t) = t^5+q1 t^4+...+q5 (t = z+1/z):
# one real root in (-2,2), two complex pairs with |t| <= R = sqrt(B)+1/sqrt(B).  Newton power-sum bounds, then eigenvalues.
import numpy as np, sys, math
B = float(sys.argv[1]) if len(sys.argv) > 1 else 1.9
R = math.sqrt(B) + 1/math.sqrt(B)
def rng(k):   # bounds for p_k = t0^k + 2Re(t1^k) + 2Re(t2^k)
    hi = 2**k + 4*R**k
    lo = -hi if k % 2 else -4*R**k
    return lo, hi
out = []; ncand = 0
l1, h1 = rng(1)
for q1 in range(0, int(h1) + 1):            # t -> -t symmetry: q1 >= 0
    p1 = -q1
    l2, h2 = rng(2)
    for q2 in range(math.ceil((q1*q1 - h2)/2), math.floor((q1*q1 - l2)/2) + 1):
        p2 = -(q1*p1 + 2*q2)
        l3, h3 = rng(3)
        for q3 in range(math.ceil((-h3 - q1*p2 - q2*p1)/3), math.floor((-l3 - q1*p2 - q2*p1)/3) + 1):
            p3 = -(q1*p2 + q2*p1 + 3*q3)
            l4, h4 = rng(4)
            q4 = np.arange(math.ceil((-h4 - q1*p3 - q2*p2 - q3*p1)/4), math.floor((-l4 - q1*p3 - q2*p2 - q3*p1)/4) + 1)
            if len(q4) == 0: continue
            p4 = -(q1*p3 + q2*p2 + q3*p1 + 4*q4)
            l5, h5 = rng(5)
            base = -(q1*p4 + q2*p3 + q3*p2 + q4*p1)       # p5 = base - 5 q5
            lo5 = np.ceil((base - h5)/5).astype(int); hi5 = np.floor((base - l5)/5).astype(int)
            Q4 = np.repeat(q4, np.maximum(hi5 - lo5 + 1, 0))
            if len(Q4) == 0: continue
            Q5 = np.concatenate([np.arange(a, b + 1) for a, b in zip(lo5, hi5)])
            # Q(2) > 0 > Q(-2)
            v2 = 32 + 16*q1 + 8*q2 + 4*q3 + 2*Q4 + Q5; vm = -32 + 16*q1 - 8*q2 + 4*q3 - 2*Q4 + Q5
            ok = (v2 > 0) & (vm < 0); Q4 = Q4[ok]; Q5 = Q5[ok]
            if len(Q4) == 0: continue
            ncand += len(Q4)
            C = np.zeros((len(Q4), 5, 5)); C[:, 1, 0] = C[:, 2, 1] = C[:, 3, 2] = C[:, 4, 3] = 1
            C[:, 0, 4] = -Q5; C[:, 1, 4] = -Q4; C[:, 2, 4] = -q3; C[:, 3, 4] = -q2; C[:, 4, 4] = -q1
            t = np.linalg.eigvals(C)
            cx = np.abs(t.imag) > 1e-7
            good = cx.sum(axis=1) == 4
            z = (t + np.sqrt(t*t - 4 + 0j))/2; zm = np.maximum(np.abs(z), 1/np.abs(z))
            M = np.prod(np.where(cx, zm, 1.0), axis=1)
            sel = good & (M <= B + 1e-9)
            for i in np.nonzero(sel)[0]:
                out.append((M[i], [1, q1, q2, q3, int(Q4[i]), int(Q5[i])]))
out.sort()
print("B =", B, " candidates with eigenvalue test:", ncand, " survivors:", len(out))
for M, q in out[:40]: print("%.6f" % M, q)
