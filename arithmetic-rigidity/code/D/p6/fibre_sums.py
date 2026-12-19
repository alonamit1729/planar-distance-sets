#!/usr/bin/env python3
"""Phase 6, check of Theorem E (fibre exponential sums on minor arcs).
For theta in R^2/Z^2 and X: S_n(theta) = sum_{x^2+y^2=n} e(theta.(x,y)), r(n) = #.
Prints  E1 = (1/N(X)) sum_{n<=X norm} |S_n|/r(n),  E2 = (1/N(X)) sum |S_n|^2/r(n)^2,
        U2 = sum |S_n|^2 / sum r(n)^2 (unweighted second moment ratio),
and the table by r: mean over {n: r(n)=r} of |S_n|^2/r  (random-phase prediction: O(1), not growing with r).
usage: fibre_sums.py X
"""
import sys, numpy as np, math
X = int(float(sys.argv[1]))
R = int(math.isqrt(X))
def run(thetas):
    T = len(thetas)
    re = np.zeros((T, X+1)); im = np.zeros((T, X+1)); cnt = np.zeros(X+1)
    ys_all = np.arange(-R, R+1)
    bx, by, bn, tot = [], [], [], 0
    def flush():
        nonlocal bx, by, bn, tot, cnt
        if not bn: return
        n = np.concatenate(bn); xs = np.concatenate(bx); ys = np.concatenate(by)
        cnt += np.bincount(n, minlength=X+1)
        for t,(a,b) in enumerate(thetas):
            ph = 2*np.pi*((a*xs) % 1.0 + (b*ys) % 1.0)
            re[t] += np.bincount(n, weights=np.cos(ph), minlength=X+1)
            im[t] += np.bincount(n, weights=np.sin(ph), minlength=X+1)
        bx, by, bn, tot = [], [], [], 0
    for x in range(-R, R+1):
        ym = math.isqrt(X - x*x)
        ys = ys_all[R-ym:R+ym+1]
        bn.append(x*x + ys*ys); by.append(ys); bx.append(np.full(len(ys), x)); tot += len(ys)
        if tot > 4_000_000: flush()
    flush()
    return cnt, re, im
sX = math.sqrt(X)
thetas = [("0",(0,0)), ("(1/2,0)",(0.5,0)), ("(1/2,1/2)",(0.5,0.5)), ("(1/3,0)",(1/3,0)), ("(1/4,0)",(0.25,0)),
 ("(1/5,0)",(0.2,0)), ("(1/5,2/5)",(0.2,0.4)), ("(1/7,0)",(1/7,0)), ("(1/13,5/13)",(1/13,5/13)), ("(1/13,2/13)",(1/13,2/13)),
 ("(1/29,0)",(1/29,0)), ("(1/101,0)",(1/101,0)), ("(1/1009,3/1009)",(1/1009,3/1009)),
 ("(sqrt2,sqrt3)",(math.sqrt(2)%1,math.sqrt(3)%1)), ("(golden,0)",((math.sqrt(5)-1)/2,0)), ("(pi,e)",(math.pi%1,math.e%1)),
 ("K=1: (1/sqrtX,0)",(1/sX,0)), ("K=3",(3/sX,0)), ("K=10",(10/sX,0)), ("K=100",(100/sX,0)), ("K=X^(1/4)",(X**0.25/sX,0)),
 ("1/3+10/sqrtX",(1/3+10/sX,0)), ("1/2+100/sqrtX",(0.5+100/sX,0.5))]
B = 6
print(f"X={X}")
for i in range(0, len(thetas), B):
    blk = thetas[i:i+B]
    cnt, re, im = run([t for _,t in blk])
    m = cnt[1:] > 0; r = cnt[1:][m]; NX = m.sum()
    for t,(name,_) in enumerate(blk):
        a2 = (re[t][1:][m]**2 + im[t][1:][m]**2)
        E1 = (np.sqrt(a2)/r).sum()/NX; E2 = (a2/r**2).sum()/NX; U2 = a2.sum()/(r**2).sum()
        tab = []
        for rv in (4,8,16,32,64,128):
            s = r == rv
            if s.sum() >= 20: tab.append(f"r={rv}:{(a2[s]/rv).mean():.2f}({(np.sqrt(a2[s])/rv).mean():.3f})")
        print(f"{name:18s} E1={E1:.4f} E2={E2:.4f} U2={U2:.4f} | |S|^2/r (|S|/r) by r: " + " ".join(tab), flush=True)
print("N(X) =", NX, " mean 1/r =", (1/r).mean(), " mean r^-1/2 =", (r**-0.5).mean())
