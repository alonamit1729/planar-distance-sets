"""How fast do discs overtake hexagons in the triangular lattice?  (Claude, 28 December 2026)

Checks and numbers for the note rate.pdf in this folder. Standard library and numpy; about 3 seconds and
1 GB of memory with the default N = 6000.

1. Proposition 1: the differences of T_{r,s} are exactly the lattice points of the regular hexagon H_{r+s}
   (brute force for 0 <= r, s <= 12).
2. f(N) = number of norms a^2+ab+b^2 with a >= b >= 0, 0 < a+b <= N  ( = D(T_{r,s}) for r+s = N ),
   against A(N^2), the number of represented norms up to N^2; delta_N = 1 - f(N)/A(N^2).
3. The comparison of Theorem 1 of ChatGPT's note at the budget k = f(N): the disc P_k = {z : 4|z|^2 <= q_k}
   against the hexagon with r+s = N.
4. Proposition 2: the primes p = 1 mod 3 in (3N^2/4, N^2] that are not norms of H_N, against the prediction
   (1/2) I N^2 / log(N^2).

Run: python3 hexagon_rate.py [N] > hexagon_rate.log
"""
import math, sys
import numpy as np

def Q(a, b): return a*a + a*b + b*b

def T(r, s):
    N = r + s
    return [(a, b) for a in range(N+1) for b in range(N+1) if r <= a+b <= r+N]

print("1. differences of T_{r,s} = lattice points of H_{r+s}, 0 <= r,s <= 12:", end=" ")
for r in range(13):
    for s in range(13):
        P = T(r, s); N = r + s
        diff = {(a-c, b-d) for (a, b) in P for (c, d) in P}
        hexN = {(x, y) for x in range(-N, N+1) for y in range(-N, N+1) if abs(x+y) <= N}
        assert diff == hexN, (r, s)
print("all equal")

Nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
X = Nmax*Nmax
s = np.full(X+1, 65535, np.uint16)          # s[m] = least a+b over representations a >= b >= 0 of m
w = np.zeros(X+1, np.uint8)                 # w[m] = number of such representations
for b in range(Nmax+1):
    a = np.arange(b, 2*Nmax+1, dtype=np.int64)
    m = a*a + a*b + b*b; keep = m <= X; a = a[keep]; m = m[keep]
    if len(m) == 0: break
    np.minimum.at(s, m, (a+b).astype(np.uint16)); np.add.at(w, m, 1)
s[0] = 65535; w[0] = 0
rep = s < 65535
f = np.cumsum(np.bincount(s[rep].astype(np.int64), minlength=Nmax+2))
Acum = np.cumsum(rep)
reps = np.nonzero(rep)[0]

def L(x):   # lattice points with a^2+ab+b^2 <= x
    tot = 0; bmax = math.isqrt(int(4*x/3)) + 1
    for b in range(-bmax, bmax+1):
        d = int(4*x) - 3*b*b
        if d < 0: continue
        r = math.isqrt(d); tot += max(0, math.floor((-b+r)/2) - math.ceil((-b-r)/2) + 1)
    return tot

def hexsize(N):
    r = N // 2
    return 3*r*r + 3*r + 1 if N % 2 == 0 else 3*(r+1)**2

print("\n2. distances of hexagons: f(N) = D(T_{r,s}), r+s = N")
print(f"{'N':>6} {'points':>10} {'f(N)':>9} {'A(N^2)':>9} {'delta':>7} {'delta*sqrt(log N^2)':>20} {'share w=1':>10}")
for N in (21, 22, 23, 60, 61, 100, 200, 500, 1000, 2000, 3000, 4000, 5000, 6000):
    if N > Nmax: break
    A = int(Acum[N*N]); d = 1 - f[N]/A; W = w[:N*N+1][rep[:N*N+1]]
    print(f"{N:6d} {hexsize(N):10d} {int(f[N]):9d} {A:9d} {d:7.4f} {d*math.sqrt(math.log(N*N)):20.4f} {(W==1).mean():10.3f}")

print("\n3. at the budget k = f(N): disc P_k = {4|z|^2 <= q_k} against the hexagon")
print(f"{'N':>6} {'hexagon':>10} {'k':>9} {'q_k/N^2':>8} {'|P_k|':>10} {'ratio':>7} {'(2pi/3sqrt3)(1-delta)':>22}")
c = 2*math.pi/(3*math.sqrt(3))
for N in (22, 40, 60, 100, 200, 400, 1000, 2000, 4000, 6000):
    if N > Nmax: break
    n = hexsize(N); k = int(f[N]); q = int(reps[k-1]); P = L(q/4); d = 1 - k/int(Acum[N*N])
    print(f"{N:6d} {n:10d} {k:9d} {q/N/N:8.4f} {P:10d} {P/n:7.4f} {c*(1-d):22.4f}")

print("\n4. primes p = 1 mod 3 in (3N^2/4, N^2] that are not norms of H_N")
qf = lambda t: math.acos(min(1.0, math.sqrt(3)/(2*math.sqrt(t))))*6/math.pi
M = 200000; I = sum(qf(0.75 + 0.25*(i+0.5)/M) for i in range(M))*0.25/M
b = 0.638909405   # A(x) ~ b x / sqrt(log x)
print(f"I = {I:.6f},  c_* = I/(2b) = {I/(2*b):.6f}")
sieve = np.ones(X+1, bool); sieve[:2] = False
for p in range(2, math.isqrt(X)+1):
    if sieve[p]: sieve[p*p::p] = False
for N in (1000, 3000, 6000):
    if N > Nmax: break
    Y = N*N; p = np.nonzero(sieve[:Y+1])[0]; p = p[p % 3 == 1]
    missed = int(((4*p > 3*Y) & (s[p] > N)).sum())
    print(f"N={N}: missed primes {missed}, predicted {0.5*I*Y/math.log(Y):.0f}; share of A(N^2) {missed/int(Acum[Y]):.4f}"
          f" (c_*/sqrt(log N^2) = {I/(2*b)/math.sqrt(math.log(Y)):.4f}; all missed norms {1-f[N]/int(Acum[Y]):.4f})")
