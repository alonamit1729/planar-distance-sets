#!/usr/bin/env python3
"""Phase 6, check of Lemma R: exponential sums over Q-rough Gaussian integers,
rho_Q(y) = 1 iff N(y) has no prime factor in Q (Q = set of primes = 1 mod 4 below z).
Prints |sum_{N(y)<=Y} rho(y) e(phi.y)| / sum rho(y)  and the prediction of the proof for phi = a/q:
1/prod_{pi | q}(N(pi)-1) if q is a squarefree product of Q-primes, 0 otherwise (q != 1).
Also checks the identity S_n(theta) = (1/4) sum_{y in Phi_{n2}} S_{n1}(theta*conj(y)).
usage: rough_sums.py Y z"""
import sys, math, numpy as np
Y = int(float(sys.argv[1])); z = int(sys.argv[2])
R = math.isqrt(Y)
xs, ys = np.meshgrid(np.arange(-R, R+1), np.arange(-R, R+1), indexing='ij')
m = xs*xs + ys*ys <= Y
xs = xs[m]; ys = ys[m]; n = xs*xs + ys*ys
Q = [p for p in range(5, z+1) if p % 4 == 1 and all(p % d for d in range(2, int(p**0.5)+1))]
rho = np.ones(len(n), bool)
for p in Q: rho &= (n % p != 0)
tot = rho.sum(); V = np.prod([(1-1/p)**2 for p in Q])
print(f"Y={Y} z={z} Q={Q}\n#rough={tot}  pi*Y*V={math.pi*Y*V:.1f}")
sY = math.sqrt(Y)
def val(a, b):
    ph = 2*np.pi*((a*xs[rho]) % 1.0 + (b*ys[rho]) % 1.0)
    return abs(np.exp(1j*ph).sum())/tot
tests = [("(1/2,0)  q=2: pred 0",0.5,0,0), ("(1/2,1/2) q=1+i: pred 0",0.5,0.5,0), ("(1/3,0) q=3: pred 0",1/3,0,0),
 ("(1/5,2/5) q=2-i type: pred 1/4",0.2,0.4,0.25), ("(2/5,1/5) : pred 1/4",0.4,0.2,0.25), ("(1/5,0) q=5: pred 1/16",0.2,0,1/16),
 ("(1/13,5/13): pred 1/12",1/13,5/13,1/12), ("(1/13,0) q=13: pred 1/144",1/13,0,1/144), ("(1/7,0): pred 0",1/7,0,0),
 ("(1/65,0): pred 1/(16*144)",1/65,0,1/2304), ("(sqrt2,sqrt3): pred 0",math.sqrt(2)%1,math.sqrt(3)%1,0),
 ("K=1/2: (0.5/sqrtY,0): pred |J1(pi)|/(pi/2)=%.3f" % (0.2846/ (math.pi/2)),0.5/sY,0,None), ("K=3",3/sY,0,None), ("K=10",10/sY,0,None),
 ("(1/5,2/5)+(3/sqrtY,0)",0.2+3/sY,0.4,None)]
for name,a,b,pred in tests:
    print(f"{name:45s} ratio={val(a,b):.4f}")
# identity check
def Phi(k):
    r = math.isqrt(k); out = []
    for x in range(-r, r+1):
        y2 = k - x*x; y = math.isqrt(y2)
        if y*y == y2:
            out.append(complex(x, y)); 
            if y: out.append(complex(x, -y))
    return out
def S(k, th): return sum(np.exp(2j*np.pi*(th*zz.conjugate()).real) for zz in Phi(k))
th = complex(math.sqrt(2)%1, math.sqrt(3)%1)
for n1, n2 in [(5*13, 2*9*29), (5*13*17, 37*41), (65, 49*2*101*4)]:
    lhs = S(n1*n2, th); rhs = sum(S(n1, th*y.conjugate()) for y in Phi(n2))/4
    print(f"identity n1={n1} n2={n2}: S_n={lhs.real:.6f}  (1/4)sum_y S_n1(theta ybar)={rhs.real:.6f}  r(n)={len(Phi(n1*n2))}")
