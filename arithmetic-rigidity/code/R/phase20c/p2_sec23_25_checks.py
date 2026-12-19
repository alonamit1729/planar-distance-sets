#!/usr/bin/env python3
"""Second-referee numeric sanity checks for Price--Astra Sections 23-25 (TeX numbering).
T1  Lemma 23.1 (reciprocal prime-ideal sum, no factor d) on cyclotomic fields Q(zeta_m).
T2  Elementary-symmetric monotonicity used in 25.5 (negative part of U_p vanishes when >3b primes hit).
T3  Cayley-graph inequality behind (characters-3): |MS| >= ceil(M/3)|S| when MS != G.
T4  Hoelder exponent in 25.5: f(t)=(1+t)/2-1+2^(-1-t), f'(0)=(1-log2)/2 < 0.249.
T5  Width inequality 2*floor(M_i/M^j)+1 >= (2M_i+1)/(3M^j).
T6  Toy aggregate congruence sum (characters-1) in Z[i] for a skew rank-2 progression.
T7  Lemma 23.2 toy: rotations of Q(i) with denominator norm in [e^x,e^(x+1)).
"""
import math, random, itertools, sys
from math import gcd, log, exp

def sieve(N):
    s = bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(N+1) if s[i]]

def phi(m):
    r=m; q=2; n=m
    while q*q<=n:
        if n%q==0:
            while n%q==0: n//=q
            r-=r//q
        q+=1
    if n>1: r-=r//n
    return r

def disc_cyclo(m):
    # |disc Q(zeta_m)| = m^phi / prod_{p|m} p^{phi/(p-1)}
    ph=phi(m); val=ph*log(m); n=m; q=2
    while q<=n:
        if n%q==0:
            val-= ph/(q-1)*log(q)
            while n%q==0: n//=q
        q+=1
    return val

def T1():
    print("T1: sup over A>=c(d+logD), B of  sum_{A<logNp<=B} 1/Np - log(B/A)")
    N=20_000_000; P=sieve(N); LB=log(N)
    for m in [4,3,5,8,12,7,16,15,20,24]:
        d=phi(m); lD=disc_cyclo(m)
        # prime ideals: unramified p: order f of p mod m, d/f ideals of norm p^f. ramified: ignore-> add trivially
        items=[]
        for p in P:
            if m%p==0:
                # p = p^k part: ideals above p in Q(zeta_m): for m=p^k*m', order f of p mod m', phi(m')/f ideals norm p^f
                mp=m
                while mp%p==0: mp//=p
                if mp==1: f=1; g=1
                else:
                    f=1; x=p%mp
                    while x!=1: x=x*p%mp; f+=1
                    g=phi(mp)//f
            else:
                f=1; x=p%m
                while x!=1: x=x*p%m; f+=1
                g=d//f
            ln=f*log(p)
            if ln<=LB: items.append((ln,g/ (p**f)))
        items.sort()
        import bisect
        lns=[a for a,_ in items]; cs=[0.0]
        for _,w in items: cs.append(cs[-1]+w)
        def S(A,B): return cs[bisect.bisect_right(lns,B)]-cs[bisect.bisect_right(lns,A)]
        out=[]
        for c in [1.0,0.5,0.25,0.1]:
            A0=max(1.0,c*(d+lD))
            if A0>=LB: out.append((c,None)); continue
            best=-9
            grid=[A0+(LB-A0)*i/60 for i in range(61)]
            for i,A in enumerate(grid):
                for B in grid[i:]:
                    best=max(best,S(A,B)-log(B/A))
            out.append((c,round(best,3)))
        print(f"  m={m:3d} d={d:2d} logD={lD:6.2f} ", out)

def esym(h,b):
    e=[1]+[0]*b
    for x in h:
        for j in range(b,0,-1): e[j]+=e[j-1]*x
    return e

def T2():
    random.seed(1); bad=0; worst=0
    for trial in range(20000):
        b=random.choice([2,4,6,8]); d=random.randint(1,6)
        N=random.randint(1,5*b)
        h=[random.randint(1,d) for _ in range(N)]
        e=esym(h,b); U=sum((-1)**j*e[j] for j in range(b+1))
        if N>3*b and U<0: bad+=1
        if N<=3*b: worst=max(worst, max(0,-U)/((1+d)**(3*b)))
    print(f"T2: violations of U>=0 when >3b primes hit: {bad}; max negpart/(1+d)^(3b) otherwise: {worst:.3g}")
    # sharper: what threshold N is truly needed? smallest N with all e_j nondecreasing for j<=b when h=1: N>=2b-1
    
def T3():
    random.seed(2); viol=0; tests=0
    for trial in range(4000):
        q=random.choice([30,42,66,70,105,210,101,97*3])
        k=random.randint(1,4)
        gens=set([0,1,q-1])
        for _ in range(k):
            g=random.randrange(q); gens|={g,(-g)%q}
        # make S a symmetric "progression-like" set
        S=gens
        cur={0}; 
        for M in range(1,40):
            cur={(a+s)%q for a in cur for s in S}
            if len(cur)<q:
                tests+=1
                if len(cur)*3 < M*len(S): viol+=1
            else: break
    print(f"T3: Cayley inequality |MS|>=(M/3)|S| when MS!=G: {viol} violations in {tests} tests")

def T4():
    f=lambda t:(1+t)/2-1+2**(-1-t)
    print("T4: f'(0)=",(1-log(2))/2," ; (f(t)-0.249t)/(1+t) for t=.01,.05,.1:",[round((f(t)-0.249*t)/(1+t),6) for t in (.01,.05,.1)])

def T5():
    bad=0
    for Mi in range(1,3000):
        for Mj in (2,3,7,50,400,2999,5000):
            if 3*Mj*(2*(Mi//Mj)+1) < 2*Mi+1: bad+=1
    print("T5: width inequality violations:",bad)

def T6():
    # P = { x + y*beta : 0<=x<M1, 0<=y<M2 } in Z[i], beta = skew Gaussian integer; n=M1*M2
    # degree-one primes pi | p, p=1 mod 4: Z[i]/pi = F_p via i -> r, r^2=-1 mod p. c_pi(P)=collision prob.
    P=sieve(200000)
    for (M1,M2,beta) in [(100,100,(0,1)),(400,25,(3,7)),(1000,10,(0,1)),(2000,5,(123,457)),(10000,1,(0,1))]:
        n=M1*M2
        for Yfrac in (0.01,0.1,1.0):
            Y=n*Yfrac; tot=0.0; mertens=0.0; worst=(0,0)
            for p in P:
                if p>Y: break
                if p%4!=1 or p<50: continue
                # sqrt(-1) mod p
                g=2
                while pow(g,(p-1)//2,p)!=p-1: g+=1
                r0=pow(g,(p-1)//4,p)
                for r in (r0,p-r0):
                    b=(beta[0]+beta[1]*r)%p
                    cnt={}
                    # residues x+y*b mod p: count via x-distribution and y shifts
                    full,rem=divmod(M1,p)
                    # distribution of x mod p: full + (1 if res<rem)
                    arr=[0]*p
                    for y in range(M2):
                        s=(y*b)%p
                        # add interval [s, s+rem) cyclic with +1, and full everywhere
                        if rem:
                            e=s+rem
                            if e<=p:
                                for t in range(s,e): arr[t]+=1
                            else:
                                for t in range(s,p): arr[t]+=1
                                for t in range(0,e-p): arr[t]+=1
                    c=sum((a+full*M2)**2 for a in arr)/n**2
                    tot+=abs(c-1/p); mertens+=1/p
                    if abs(c-1/p)*p>worst[0]: worst=(abs(c-1/p)*p,p)
            print(f"T6: M1={M1} M2={M2} beta={beta} Y={Yfrac}n: sum|c-1/p|={tot:.4f}  (sum 1/p={mertens:.3f}) worst p*|c-1/p|={worst[0]:.2f} at p={worst[1]}")

def T7():
    # rotations u=z/conj(z) of Q(i), z primitive Gaussian integer; Q(u)=N(z) (odd part conventions aside)
    for x in (4,6,8,10):
        lo,hi=exp(x),exp(x+1); us=set()
        R=int(hi**0.5)+1
        for a in range(0,R+1):
            for b in range(-R,R+1):
                N=a*a+b*b
                if N==0 or gcd(a,b)!=1: continue
                # u = (a+bi)^2/N ; denominator norm: N if N odd, N/2 if N even
                den = N if N%2 else N//2
                if lo<=den<hi:
                    num=(a*a-b*b,2*a*b); g=gcd(gcd(num[0],num[1]),N)
                    us.add((num[0]//g,num[1]//g,N//g))
        print(f"T7: Q(i) x={x}: #rotations with log Q in [x,x+1) = {len(us)}; ratio to e^x = {len(us)/exp(x):.3f}")

if __name__=="__main__":
    T4(); T5(); T2(); T3(); T7(); T1(); T6()
