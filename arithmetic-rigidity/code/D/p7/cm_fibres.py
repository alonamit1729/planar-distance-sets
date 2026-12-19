#!/usr/bin/env python3
"""D phase 7: fibre sums S_nu(theta) for an imaginary quadratic maximal order O = Z[tau], any class number.
usage: cm_fibres.py DISC X
Checks (1) r(nu) >= 2^(omega_split(nu) - |G|^2) for every norm nu (Lemma G of the notes), prints min r/2^omega;
       (2) the window factorisation S_nu(theta) = (1/w) sum_{y in Phi_nu2} S_nu1(theta ybar) with nu1 a product of
           split primes with PRINCIPAL prime factors;
       (3) E_1(theta) = mean over norms nu <= X of |S_nu(theta)|/r(nu) at minor and major frequencies.
Pairing: <theta, z> = Tr(theta zbar) = 2 Re(theta zbar); dual lattice of O is O/sqrt(DISC)."""
import sys, numpy as np, math, cmath
D = int(sys.argv[1]); X = int(float(sys.argv[2]))
assert D < 0 and D % 4 in (0, 1)
tau = complex((D % 2) / 2.0, math.sqrt(-D) / 2.0)        # O = Z + Z tau
a_, b_, c_ = 1, D % 2, ((D % 2) - D) // 4                  # N(x + y tau) = x^2 + b xy + c y^2
w = {-3: 6, -4: 4}.get(D, 2)
ymax = int(math.sqrt(4 * X / -D)) + 1
xs = []; ys = []
for y in range(-ymax, ymax + 1):
    # x^2 + b x y + c y^2 <= X
    disc = (b_ * y) ** 2 - 4 * (c_ * y * y - X)
    if disc < 0: continue
    s = math.sqrt(disc)
    lo = math.ceil((-b_ * y - s) / 2); hi = math.floor((-b_ * y + s) / 2)
    if hi >= lo:
        xx = np.arange(lo, hi + 1, dtype=np.int64); xs.append(xx); ys.append(np.full(len(xx), y, dtype=np.int64))
x = np.concatenate(xs); y = np.concatenate(ys)
n = x * x + b_ * x * y + c_ * y * y
keep = (n > 0) & (n <= X); x, y, n = x[keep], y[keep], n[keep]
r = np.bincount(n, minlength=X + 1)
norms = np.nonzero(r)[0]
print(f"disc {D}, X={X}, w={w}, lattice points {len(n)}, norms {len(norms)}, N(X)sqrt(log X)/X = {len(norms)*math.sqrt(math.log(X))/X:.4f}")
# omega_split
def kron(D, p):
    if p == 2:
        if D % 2 == 0: return 0
        return 1 if D % 8 == 1 else -1
    t = pow(D % p, (p - 1) // 2, p)
    return 0 if D % p == 0 else (1 if t == 1 else -1)
om = np.zeros(X + 1, dtype=np.int16)
sieve = np.ones(X + 1, dtype=bool)
for p in range(2, X + 1):
    if sieve[p]:
        sieve[2 * p::p] = False
        if kron(D, p) == 1: om[p::p] += 1
ratio = r[norms] / (2.0 ** om[norms])
i = np.argmin(ratio)
print(f"(1) min over norms of r(nu)/2^omega_split = {ratio.min():.4f} at nu={norms[i]} (r={r[norms[i]]}, omega={om[norms[i]]}); max omega = {om[norms].max()}")
# (3) fibre sums
z = x + y * tau
rng = [("generic (sqrt2, sqrt3)/2", complex(math.sqrt(2), math.sqrt(3)) / 2),
       ("generic (pi, e)/2", complex(math.pi, math.e) / 2),
       ("0", 0j),
       ("K=10: 10/sqrt X", 10 / math.sqrt(X) / 2),
       ("K=1: 1/sqrt X", 1 / math.sqrt(X) / 2),
       ("1/(3 sqrtD)", 1 / (3 * cmath.sqrt(D))),
       ("tau/(5 sqrtD)", tau / (5 * cmath.sqrt(D))),
       ("(1+2tau)/(7 sqrtD)", (1 + 2 * tau) / (7 * cmath.sqrt(D))),
       ("1/(101 sqrtD)", 1 / (101 * cmath.sqrt(D))),
       ("1/(2 sqrtD)", 1 / (2 * cmath.sqrt(D)))]
print("(3) E_1(theta) = mean_{nu<=X} |S_nu|/r(nu);  E_1 restricted to r(nu) >= 8w;  mean of |S|^2/r over r = 4w, 8w, 16w")
S = {}
for name, th in rng:
    ph = 2 * (th * np.conj(z)).real
    Sn = np.bincount(n, weights=np.cos(2 * np.pi * ph), minlength=X + 1)
    S[name] = Sn
    q = np.abs(Sn[norms]) / r[norms]
    big = r[norms] >= 8 * w
    row = [ (Sn[norms][r[norms] == k * w] ** 2 / (k * w)).mean() if (r[norms] == k * w).any() else float('nan') for k in (4, 8, 16)]
    print(f"   {name:24s} E1={q.mean():.4f}  E1(r>=8w)={q[big].mean():.4f}   |S|^2/r: " + ", ".join(f"{v:.2f}" for v in row))
# (2) window identity: find two split primes with principal prime factors (p is a norm), 50 < p
pr = [p for p in range(50, 2000) if sieve[p] and kron(D, p) == 1 and r[p] > 0][:2]
m = pr[0] * pr[1]
th = complex(math.sqrt(2), math.sqrt(3)) / 2
xm = z[n == m]
assert len(xm) == 4 * w, len(xm)
ok = 0; worst = 0.0
cands = [v for v in norms if v * m <= X and math.gcd(int(v), m) == 1][:400]
for v in cands:
    yv = z[n == v]
    lhs = np.cos(2 * np.pi * 2 * (th * np.conj(z[n == v * m])).real).sum()
    rhs = sum(np.cos(2 * np.pi * 2 * (th * np.conj(yy) * np.conj(xm)).real).sum() for yy in yv) / w
    assert r[v * m] * w == r[m] * r[v], (v, r[v * m], r[m], r[v])
    worst = max(worst, abs(lhs - rhs)); ok += 1
print(f"(2) window part m = {pr[0]}*{pr[1]} (principal primes), r(m) = {len(xm)} = 4w; identity S_(m nu2) = (1/w) sum_y S_m(theta ybar) and r(m nu2) = r(m) r(nu2)/w checked for {ok} values nu2; max abs error {worst:.2e}")
