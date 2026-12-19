#!/usr/bin/env python3
"""Phase 6, check of the heart of Theorem E (journal section 3): for a fixed window part m (product of split primes),
  A(theta) = sum_{N(y)<=Y, gcd(N(y),m)=1} W(y) |G_m(theta*conj(y))|^2 / sum W(y),   W(y)=1/r(N(y)),
should be about 1/r(m) (the L^2 norm of G_m) for theta off the major arcs, and larger on them.
Also the resulting bound for the fibres: B(theta) = mean over norms n=m*n2<=m*Y (n2 prime to m) of |S_n(theta)|/r(n)
against sqrt(A).   usage: window_check.py Y"""
import sys, math, numpy as np
Y = int(float(sys.argv[1])); R = math.isqrt(Y)
xs, ys = np.meshgrid(np.arange(-R, R+1), np.arange(-R, R+1), indexing='ij')
msk = (xs*xs + ys*ys <= Y) & ((xs != 0) | (ys != 0))
xs = xs[msk].astype(float); ys = ys[msk].astype(float); n = (xs*xs + ys*ys).astype(np.int64)
rn = np.bincount(n, minlength=Y+1).astype(float)
def Phi(k):
    r = math.isqrt(k); out = []
    for x in range(-r, r+1):
        y2 = k - x*x; y = math.isqrt(y2)
        if y*y == y2:
            out.append((x, y))
            if y: out.append((x, -y))
    return np.array(out, float)
sY = math.sqrt(Y)
for m in (5*13, 5*13*17, 5*13*17*29):
    P = Phi(m); rm = len(P)
    ok = np.ones(len(n), bool)
    for p in (5, 13, 17, 29):
        if m % p == 0: ok &= (n % p != 0)
    X_, Y_, N_ = xs[ok], ys[ok], n[ok]; W = 1.0/rn[N_]
    print(f"m={m} r(m)={rm} 1/r(m)={1/rm:.4f}  Y={Y}  #y={ok.sum()}  sum W = #norms n2 = {W.sum():.0f}")
    sXm = math.sqrt(Y*m)
    for name,(a,b) in [("(sqrt2,sqrt3)",(math.sqrt(2)%1,math.sqrt(3)%1)), ("(pi,e)",(math.pi%1,math.e%1)), ("(golden,0)",((math.sqrt(5)-1)/2,0)),
                       ("(1/101,0)",(1/101,0)), ("(1/1009,3/1009)",(1/1009,3/1009)), ("(30/sqrtX,0)",(30/sXm,0)),
                       ("(1/3,0)",(1/3,0)), ("(1/2,1/2)",(.5,.5)), ("(1/7,2/7)",(1/7,2/7)), ("(1/sqrtX,0)",(1/sXm,0))]:
        # theta*conj(y) = (a+ib)(x-iy) = (a x + b y) + i(b x - a y); G_m(phi) = (1/rm) sum_x e(<phi,x>)
        u = a*X_ + b*Y_; v = b*X_ - a*Y_
        G = np.zeros(len(u), complex)
        for (px, py) in P: G += np.exp(2j*np.pi*((u*px) % 1.0 + (v*py) % 1.0))
        G /= rm
        A = (W*np.abs(G)**2).sum()/W.sum()
        # fibre sums S_n for n = m*n2: S_n = (1/4) sum_{y in Phi_n2} S_m(theta ybar)
        Sre = np.bincount(N_, weights=G.real, minlength=Y+1); Sim = np.bincount(N_, weights=G.imag, minlength=Y+1)
        sel = np.bincount(N_, minlength=Y+1) > 0
        B = (np.hypot(Sre[sel], Sim[sel])/rn[sel]).mean()
        print(f"   {name:18s} A={A:.4f}  A*r(m)={A*rm:.2f}   B=mean|S_n|/r(n)={B:.4f}  sqrt(A)={math.sqrt(A):.4f}")
