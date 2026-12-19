#!/usr/bin/env python3
"""Reviewer, phase 4: independent brute-force test of Theorem S (a),(b) for Z[i] and Z[w].
For explicit S in a disc of radius R (centre arbitrary): for each z0 in O with 0<|z0|<=lam R find the least N(beta)
with beta z0 in S-S (set membership, no FFT), compare with G=4J^2; and compare D(S) with Q_G(lam^2 R^2).
Run: python3 p4_theoremS_test.py > p4_theoremS_test.log"""
import math, random, itertools
random.seed(4)
def isprime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True
def lpf(n):
    i=2
    while i*i<=n:
        if n%i==0: return i
        i+=1
    return n
# lattices: norm form and multiplication, embedding
LAT={'Zi':dict(N=lambda a,b:a*a+b*b, mul=lambda a,b,c,d:(a*c-b*d,a*d+b*c), emb=lambda a,b:(a,b), A=1.0, mu=1/math.sqrt(2)),
     'Zw':dict(N=lambda a,b:a*a-a*b+b*b, mul=lambda a,b,c,d:(a*c-b*d,a*d+b*c-b*d), emb=lambda a,b:(a-b/2,b*math.sqrt(3)/2), A=math.sqrt(3)/2, mu=1/math.sqrt(3))}
def run(lat,R,centre,name,pred,t):
    L=LAT[lat]; N=L['N']; mul=L['mul']; emb=L['emb']; A=L['A']; mu=L['mu']
    m=int(2*R)+3
    disc=[(a,b) for a in range(-m,m+1) for b in range(-m,m+1)
          if (emb(a,b)[0]-centre[0])**2+(emb(a,b)[1]-centre[1])**2<=R*R]
    S=[p for p in disc if pred(*p)]
    n=len(S); 
    if n<2: return
    delta=n*A/(math.pi*R*R); c=math.sqrt(math.pi*delta/A)
    lam=t*c; J=(1+mu*c+mu/R)/((1-t)*c)+1e-9; G=4*J*J
    diffs={(a-c_,b-d) for (a,b) in S for (c_,d) in S}
    D=len({N(a,b) for (a,b) in diffs})-1
    X=lam*lam*R*R
    normsX={N(a,b) for a in range(-int(2*math.sqrt(X))-2,int(2*math.sqrt(X))+3) for b in range(-int(2*math.sqrt(X))-2,int(2*math.sqrt(X))+3)}
    Q=sum(1 for v in normsX if 1<=v<=X and (v==1 or lpf(v)>G))
    jm=int(2*J*1.2)+2
    betas=sorted(((N(a,b),a,b) for a in range(-jm,jm+1) for b in range(-jm,jm+1) if 0<N(a,b)<=G))
    worst=0; fails=0; cnt=0; zm=int(2*lam*R)+2
    for x in range(-zm,zm+1):
        for y in range(-zm,zm+1):
            if not (0<N(x,y)<=X): continue
            cnt+=1
            for (nb,a,b) in betas:
                if mul(a,b,x,y) in diffs: worst=max(worst,nb); break
            else: fails+=1
    flag = "OK" if (fails==0 and D>=Q) else "*** VIOLATION ***"
    print(f"{lat} R={R:5.1f} t={t} {name:34s} n={n:5d} delta={delta:.3f} G={G:8.1f} z0:{cnt:5d} fails={fails} maxleastN(beta)={worst:4d}  Q_G={Q:4d} <= D={D:5d} {flag}")
for lat in ['Zi','Zw']:
    N=LAT[lat]['N']
    for R,centre in [(12,(0,0)),(20.3,(0.37,0.21)),(30,(0.5,0.5))]:
        r1=random.Random(1)
        fams={'full disc':lambda a,b:True,
              'random 0.5':lambda a,b:random.random()<0.5,
              'random 0.15':lambda a,b:random.random()<0.15,
              'random 0.04':lambda a,b:random.random()<0.04,
              'sublattice a=2b mod 5':lambda a,b:(a-2*b)%5==0,
              'sublattice 3|a (non-ideal)':lambda a,b:a%3==0,
              'sublattice 7|a,7|b':lambda a,b:a%7==0 and b%7==0,
              'sublattice a=5b mod 13':lambda a,b:(a-5*b)%13==0,
              'two classes mod 4':lambda a,b:(a%4,b%4) in ((0,0),(1,2)),
              'half disc':lambda a,b:a>=0,
              'N(z) = 0,1 mod 5':lambda a,b:N(a,b)%5 in (0,1),
              'z with N(z) prime':lambda a,b:isprime(N(a,b))}
        for name,pred in fams.items():
            for t in ([0.5] if R>12 else [0.3,0.5,0.8]):
                run(lat,R,centre,name,pred,t)
