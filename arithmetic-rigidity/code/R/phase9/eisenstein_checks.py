# Referee phase 9: checks of the Z[omega] transposition (Section 8 of dense-subsets.tex)
import numpy as np, math, cmath, random
from scipy.special import j1
w = complex(-0.5, math.sqrt(3)/2)
s3 = complex(0, math.sqrt(3))          # sqrt(-3)
def ip(theta, z): return (theta*z.conjugate()).real
print("== dual lattice: <2u/sqrt(-3), z> integral for u,z in O; covolume")
bad=0
for _ in range(2000):
    u = random.randint(-9,9)+random.randint(-9,9)*w; z = random.randint(-9,9)+random.randint(-9,9)*w
    t = ip(2*u/s3, z)
    if abs(t-round(t))>1e-9: bad+=1
print(" non-integral cases:", bad)
# points of O by norm
Rmax = 700
pts = {}
for x in range(-2*Rmax, 2*Rmax+1):
    for y in range(-2*Rmax, 2*Rmax+1):
        n = x*x - x*y + y*y
        if 0 < n <= Rmax*Rmax//4*0+ 120000:
            pts.setdefault(n, []).append(x + y*w)
def split_primes(lim): 
    from sympy import primerange
    return [p for p in primerange(2, lim) if p % 3 == 1]
from sympy import factorint
print("== r(n) = 6 prod (v_p+1) over split p, for all norms n <= 120000")
bad = 0
for n, L in pts.items():
    f = factorint(n); r = 6
    for p, e in f.items():
        if p % 3 == 1: r *= e+1
    if r != len(L): bad += 1
print(" mismatches:", bad, "of", len(pts))
print("== window identity S_n(theta) = (1/6) sum_{y in Phi_n2} S_n1(theta conj y), window primes {7,13,19}")
W = [7, 13, 19]; maxerr = 0; cnt = 0
keys = [n for n in pts if any(n % p == 0 for p in W) and n <= 120000]
random.seed(1)
for n in random.sample(keys, 300):
    n1 = 1; m = n
    for p in W:
        while m % p == 0: m //= p; n1 *= p
    n2 = m
    if n1 not in pts or n2 not in pts and n2 != 1: continue
    theta = complex(random.random()*3, random.random()*3)
    S = sum(cmath.exp(2j*math.pi*ip(theta, z)) for z in pts[n])
    Phi2 = pts[n2] if n2 > 1 else [w**k for k in range(6)]+[]
    if n2 == 1: Phi2 = [1, -1, w, -w, w*w, -w*w]
    T = sum(sum(cmath.exp(2j*math.pi*ip(theta*y.conjugate(), x)) for x in pts[n1]) for y in Phi2)/6
    maxerr = max(maxerr, abs(S-T)); cnt += 1
    assert len(pts[n]) == len(pts[n1])*len(Phi2)//6
print(" cases:", cnt, " max |S - T| =", maxerr)
print("== Lemma R main term in Z[omega]: ratio sum rho e(<phi,y>) / sum rho, Q = split primes < 40, Y = 3e5")
Y = 300000; Q = split_primes(40)
ys = []; 
B = int(math.sqrt(Y)*1.2)+2
X_, Y_ = np.meshgrid(np.arange(-B, B+1), np.arange(-B, B+1))
N = X_*X_ - X_*Y_ + Y_*Y_
mask = (N > 0) & (N <= Y)
for p in Q: mask &= (N % p != 0)
Zr = (X_ - 0.5*Y_)[mask]; Zi = (math.sqrt(3)/2*Y_)[mask]
tot = mask.sum()
def ratio(phi):
    return abs(np.exp(2j*np.pi*(phi.real*Zr + phi.imag*Zi)).sum())/tot
a = 2/s3
tests = [("a/q, q=3+w (N=7), a=2/sqrt(-3): expect 1/6", a/(3+w), 1/6),
         ("a/q, q=7: expect 1/36", a/7, 1/36),
         ("a/q, q=sqrt(-3): expect 0", a/s3, 0),
         ("a/q, q=2: expect 0", a/2, 0),
         ("a/q, q=4+w (N=13): expect 1/12", a/(4+w), 1/12),
         ("a(1+w)/q', q' = conj(3+w): expect 1/6", a*(1+w)/(3+w).conjugate(), 1/6),
         ("generic (sqrt2, sqrt3): expect 0", complex(math.sqrt(2), math.sqrt(3)), 0)]
for name, phi, exp in tests: print("  %-50s got %.4f  expected %.4f" % (name, ratio(phi), exp))
t = 0.5; beta = t/math.sqrt(Y)
print("  beta = 0.5/sqrt(Y): got %.4f, expected |J1(pi)|/(pi/2) = %.4f" % (ratio(complex(beta,0)), abs(j1(math.pi))/(math.pi/2)))
print("  count of sifted points / (2pi/sqrt3 * V_Q * Y) =", tot/(2*math.pi/math.sqrt(3)*np.prod([(1-1/p)**2 for p in Q])*Y))
