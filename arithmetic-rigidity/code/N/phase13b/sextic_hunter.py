# N phase 13b: Hunter search, totally real fields of degree n (used for n=6; n=5 reproduces quintic_hunter.py).
# Hunter [SOURCE-CLAIM, Cohen, Advanced Topics, ch. 9]: alpha in O_K \ Z, 0 <= Tr(alpha) <= n/2,
# T2(alpha) <= Tr^2/n + gamma_{n-1} (|d_K|/n)^(1/(n-1));  gamma_4^4 = 4, gamma_5^5 = 8.
# For a primitive field alpha generates K.  Output: superset (floating point + tolerance) of the monic integer
# polynomials with n real roots, c1 = -Tr in {0,-1,..,-floor(n/2)}, c1^2 - 2 c2 <= Hunter bound.  Robinson's method:
# p^(n-k) must have k real roots, which bounds c_k by the values of p^(n-k) - const at the roots of p^(n-k+1).
import numpy as np, math, sys
n = int(sys.argv[1]); X = float(sys.argv[2]); out = open(sys.argv[3], "w")
gamma = {4: 2 ** 0.5, 5: 8 ** 0.2}[n - 1]
TOL = 1e-5
fact = math.factorial
cnt = 0
def dercoef(c, k):
    """coefficients (highest first) of p^(n-k), degree k, from c[0..k] (c[0]=1); the constant term uses c[k]"""
    return [c[j] * fact(n - j) / fact(k - j) for j in range(k + 1)]
def rec(c):
    global cnt
    k = len(c)                      # choose c_k, k>=3
    D = dercoef(c + [0], k)         # p^(n-k) with c_k = 0
    crit = np.roots(dercoef(c, k - 1) if k - 1 >= 1 else [1.0])
    if np.max(np.abs(crit.imag)) > 1e-4: return
    crit = np.sort(crit.real)       # k-1 real critical points of p^(n-k)
    vals = np.polyval(D, crit)
    lo, hi = -1e300, 1e300
    for i in range(k - 1):          # last critical point is a local min: value + const <= 0, then alternate
        if (k - 2 - i) % 2 == 0: hi = min(hi, -vals[i])
        else: lo = max(lo, -vals[i])
    f = fact(n - k)
    a = math.ceil(lo / f - TOL); b = math.floor(hi / f + TOL)
    if b < a: return
    if k == n:
        for ck in range(a, b + 1):
            if c[1] == 0:           # symmetry x -> -x: first nonzero odd-index coefficient among c3, c5 is > 0
                odd = [x for x in (c + [ck])[3::2] if x != 0]
                if odd and odd[0] < 0: continue
            out.write("[" + ",".join(str(x) for x in c + [ck]) + "]\n"); cnt += 1
        return
    for ck in range(a, b + 1):
        rec(c + [ck])
for c1 in range(0, -(n // 2) - 1, -1):
    B = c1 * c1 / n + gamma * (X / n) ** (1 / (n - 1))
    for c2 in range(math.ceil((c1 * c1 - B) / 2 - 1e-9), math.floor((n - 1) * c1 * c1 / (2 * n) + 1e-9) + 1):
        rec([1, c1, c2])
    print("c1", c1, "polys so far", cnt, flush=True)
out.close()
