# Referee phase 12: K=Q(zeta_8)=Q(sqrt2,i), g=2, F=Q(sqrt2) (unit 1+sqrt2 of infinite order).
# Exact D(S) for model sets of several shapes and for subsets; D(S)*sqrt(log|S|)/|S| compared.
import numpy as np, math, itertools
s2=math.sqrt(2)
def pts(R1,R2):
    L=int(max(R1,R2))+1
    r=np.arange(-L,L+1)
    a,b,c,d=np.meshgrid(r,r,r,r,indexing='ij')
    a=a.ravel();b=b.ravel();c=c.ravel();d=d.ravel()
    A=a*a+b*b+c*c+d*d; B=a*b+b*c+c*d-d*a
    ok=(A+B*s2<=R1*R1+1e-9)&(A-B*s2<=R2*R2+1e-9)
    return np.stack([a[ok],b[ok],c[ok],d[ok]],1)
def D(P):
    keys=set()
    n=len(P)
    for i in range(0,n,400):
        d=P[i:i+400,None,:]-P[None,:,:]
        a,b,c,e=d[...,0],d[...,1],d[...,2],d[...,3]
        A=a*a+b*b+c*c+e*e; B=a*b+b*c+c*e-e*a
        k=(A.astype(np.int64)<<20)+(B.astype(np.int64)+(1<<19))
        keys.update(np.unique(k).tolist())
    keys.discard((0<<20)+(1<<19))
    return len(keys)
def stat(name,P):
    n=len(P); d=D(P)
    print(f"{name:55s} n={n:6d} D={d:7d} D*sqrt(log n)/n={d*math.sqrt(math.log(n))/n:.4f}",flush=True)
    return d*math.sqrt(math.log(n))/n
rng=np.random.default_rng(0)
eps=1+s2
for (R1,R2) in [(5.5,5.5),(5.5*eps,5.5/eps),(5.5*eps**2,5.5/eps**2),(7,7),(7*eps,7/eps)]:
    P=pts(R1,R2)
    vol=(2*math.pi)**2*(R1*R2)**2/16
    print(f"--- R=({R1:.2f},{R2:.2f}), volume/covol={vol:.0f}")
    stat("model set",P)
    if len(P)>1500:
        a,b,c,d=P.T
        stat("  coset of ideal (1-zeta): a+b+c+d even",P[(a+b+c+d)%2==0])
        stat("  classes {0,1} mod 2",P[(b%2==0)&(c%2==0)&(d%2==0)])
        stat("  O_F+2O: b=-d mod 2... (a,c any; b,d even)",P[(b%2==0)&(d%2==0)])
        stat("  z not in (1-zeta)",P[(a+b+c+d)%2==1])
        stat("  random half",P[rng.random(len(P))<0.5])
        stat("  classes mod 3: a=0 mod 3",P[a%3==0])
        A=a*a+b*b+c*c+d*d; B=a*b+b*c+c*d-d*a
        t1=(A+B*s2)/R1**2; t2=(A-B*s2)/R2**2
        stat("  hyperbolic cross t1*t2<=0.1 (unit-orbit shaped)",P[t1*t2<=0.1])
        stat("  sub-polydisc (0.8R1,0.8R2)",P[(t1<=.64)&(t2<=.64)])
        stat("  thin sub-box (R1,0.5R2)",P[(t2<=.25)])
