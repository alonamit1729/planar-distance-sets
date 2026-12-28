#!/usr/bin/env python3
"""Exact finite checks. Python 3.10+, standard library only. Run without -O."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from math import gcd, pi
from itertools import product

def ball_constant():
    # t=acos(x), f=2/(3pi)*(3t - 2sin(2t) + sin(4t)/4).
    # Keys (m,k) encode t^m exp(i*k*t). Values are Gaussian rationals.
    def mult(z,w):
        a,b=z; c,d=w
        return a*c-b*d,a*d+b*c
    def mul(P,Q):
        acc=defaultdict(lambda:(0,0))
        for (i,j),z in P.items():
            for (k,l),w in Q.items():
                a,b=mult(z,w); c,d=acc[i+k,j+l]
                acc[i+k,j+l]=a+c,b+d
        return {k:v for k,v in acc.items() if v!=(0,0)}
    c={(0,1):(F(1,2),0),(0,-1):(F(1,2),0)}
    s={(0,1):(0,F(-1,2)),(0,-1):(0,F(1,2))}
    g={(1,0):(3,0),(0,2):(0,1),(0,-2):(0,-1),
       (0,4):(0,F(-1,8)),(0,-4):(0,F(1,8))}
    w=mul(mul(mul(c,c),mul(c,s)),mul(g,g))
    # integral t^m exp(ikt) on [0,pi/2] as polynomial in pi, k even.
    def integ(m,k):
        assert k%2==0
        if k==0: return {m+1:(F(1,(m+1)*2**(m+1)),0)}
        inv=(0,F(-1,k))
        sign=1 if (k//2)%2==0 else -1
        if m==0: return {0:mult((sign-1,0),inv)}
        d={j:mult(mult(v,inv),(-m,0)) for j,v in integ(m-1,k).items()}
        d[m]=mult((F(sign,2**m),0),inv)
        return d
    total=defaultdict(lambda:(0,0))
    for (m,k),z in w.items():
        for j,v in integ(m,k).items():
            a,b=total[j]; x,y=mult(mult(z,v),(F(256,9),0))
            total[j]=a+x,b+y
    assert {j:v for j,v in total.items() if v!=(0,0)}=={0:(F(-1024,135),0),2:(1,0)}
    print('e4 = 1 - 1024/(135 pi^2) =',1-1024/(135*pi*pi))

    # Phi4(4) times 3*pi/128 integrates c^3*s*g between pi/4 and pi/2.
    # All nonzero frequencies are even, hence exact Gaussian rational endpoints.
    def integral(m,k,den):
        if k==0: return {m+1:(F(1,(m+1)*den**(m+1)),0)}
        inv=(0,F(-1,k))
        z=[(1,0),(0,1),(-1,0),(0,-1)][(2*k//den)%4]
        if m==0: return {0:mult((z[0]-1,z[1]),inv)}
        d={j:mult(mult(v,inv),(-m,0)) for j,v in integral(m-1,k,den).items()}
        d[m]=mult(mult(z,(F(1,den**m),0)),inv)
        return d
    total.clear()
    for (m,k),z in mul(mul(mul(c,c),mul(c,s)),g).items():
        for den,sgn in [(2,1),(4,-1)]:
            assert (2*k)%den==0
            for j,v in integral(m,k,den).items():
                a,b=total[j]; x,y=mult(mult(z,v),(F(sgn*128,3),0))
                total[j]=a+x,b+y
    assert {j:v for j,v in total.items() if v!=(0,0)}=={0:(F(-16,3),0),1:(F(5,2),0)}
    print('Phi4(4) = 5/2 - 16/(3 pi) =',2.5-16/(3*pi))

def displacement(P):
    # Encode integer tuples by mixed radix injectively on signed differences.
    R=max(abs(x) for p in P for x in p)
    W=[sum(x*(4*R+1)**i for i,x in enumerate(p)) for p in P]
    C=Counter(x-y for x in W for y in W)
    return len(C),sum(v*v for v in C.values()),sum(sorted(C.values(), reverse=True)[:4*len(P)])

def tables(P,form):
    dist=[[form(tuple(a-b for a,b in zip(x,y))) for x in P] for y in P]
    rev=0
    for i,A in enumerate(dist):
        for j,B in enumerate(dist):
            if i==j: continue
            M=Counter(zip(A,B))
            rev+=sum(v*M.get((b,a),0) for (a,b),v in M.items())
    return rev

def rev_direct(P):
    # Independent geometric computation on the triangular lattice, scaled by two.
    P=set(P); t=0
    for x,y in P:
        for a,b in P:
            if (x,y)==(a,b): continue
            u,v=x-a,y-b
            den=u*u+u*v+v*v
            for h,k in P:
                if (x+a-h,y+b-k) in P: t+=1
                # reflection in the perpendicular bisector
                q=(2*h-x-a)*(2*u+v)+(2*k-y-b)*(u+2*v)
                if q*u%(2*den) or q*v%(2*den): continue
                r,s=h-q*u//(2*den),k-q*v//(2*den)
                if (r,s) in P and (x+a-h,y+b-k)!=(r,s): t+=1
    return t


def rigid_counts(P):
    # Direct motions in the triangular lattice chart, standard complex multiplication
    # with alpha=exp(i*pi/3) satisfying alpha^2=alpha-1.
    def sub(x,y): return (x[0]-y[0],x[1]-y[1])
    def mul(x,y):
        a,b=x; c,d=y
        return (a*c-b*d,a*d+b*c+b*d)
    def norm(x):
        a,b=x
        return a*a+a*b+b*b
    # A direct motion of overlap >= 90% maps at least one of any floor(n/10)+1
    # disjoint input pairs back into the set. Enumerate all such pairs of images.
    images=defaultdict(list)
    for a in P:
        for b in P:
            if a!=b: images[norm(sub(b,a))].append((a,b))
    motions=set(); n=len(P)
    for u,v in zip(P[0:2*(n//10+1):2],P[1:2*(n//10+1):2]):
        x,y=sub(v,u)
        D=norm((x,y))
        for a,b in images[D]:
            g=mul(sub(b,a),(x+y,-y))
            t=sub((a[0]*D,a[1]*D),mul(g,u))
            f=gcd(*g,*t,D)
            motions.add(tuple(k//f for k in (*g,*t,D)))
    hits=Counter()
    for a,b,c,d,q in motions:
        T={(q*x,q*y) for x,y in P}
        r=sum((x+c,y+d) in T for x,y in (mul((a,b),p) for p in P))
        if r*10>=9*n: hits[r]+=1
    # Every norm-one lattice rotation followed by a qualifying translation
    # contributes, and for these small discs they exhaust the direct motions.
    tr=Counter(sub(x,y) for x in P for y in P)
    expected=Counter(v for v in tr.values() if v*10>=9*n)
    assert hits==Counter({k:6*v for k,v in expected.items()})
    print('direct motions at >=90% overlap, n, {overlap: count}',n,dict(sorted(hits.items())))

def examples():
    tri=lambda z:z[0]**2+z[0]*z[1]+z[1]**2
    print('family R n displacements E E/n^3 reverse/n^3 top4-count top4-share')
    for name,R in [('tri',r) for r in (2,3,4,5,8,16,24)]+[('4ball',r) for r in (2,3,4,5)]:
        if name=='tri':
            P=[p for p in product(range(-2*R,2*R+1),repeat=2) if tri(p)<=R*R]
        else:
            P=[p for p in product(range(-R,R+1),repeat=4) if sum(x*x for x in p)<=R*R]
        n=len(P); D,E,top=displacement(P)
        rev='-'
        if name=='tri' and R<=5:
            r=tables(P,tri)
            assert r==rev_direct(P)
            rev=f'{r/n**3:.6f}'
        print(name,R,n,D,E,f'{E/n**3:.6f}',rev,top,f'{top/n**2:.6f}')

def val(x,p):
    assert x!=0
    r=0
    while x%p==0: x//=p; r+=1
    return r

def identities():
    n=0; gain=0
    for a,b,c in [(1,0,1),(2,1,2),(1,0,3),(3,1,2),(7,-2,4),(4,3,3)]:
        D=a*c-b*b
        groups=defaultdict(list)
        for x,y in product(range(-16,17),repeat=2):
            if x==y==0: continue
            N=a*x*x+2*b*x*y+c*y*y
            groups[N].append((x,y))
            if gcd(x,y)==1:
                g=gcd(a*x+b*y,b*x+c*y)
                assert D%g==0
        for N,G in groups.items():
            for x,y in G:
                for u,v in G:
                    z=x*v-y*u; B=a*x*u+b*(x*v+y*u)+c*y*v
                    assert B*B+D*z*z==N*N
                    n+=1
                    if not z: continue
                    for p in (2,3,5,7,11,13):
                        if x%p==y%p==0: continue
                        e=val(gcd(x-u,y-v),p)
                        if e>val(2*D,p):
                            assert val(z,p)-val(N,p)>=e-val(D,p)
                            gain+=1
    print('Metric identities and pin gains:',n,gain)

def rotations():
    # Q(x,y)=x^2+y^2, P=(I,w) with w=(q,1). Test (2) for (+90) rotation.
    print('N q B full graph and graph outside zero slice')
    for N in (4,8,12):
        for q in (N,2*N,4*N,10*N):
            A=Counter(); A1=Counter()
            for i,j,t in product(range(-N,N+1),repeat=3):
                A[i+t*q,j+t]+=1
                if t: A1[i+t*q,j+t]+=1
            cnt=sum(w*A[-b,a] for (a,b),w in A.items())
            cnt1=sum(w*A[-b,a] for (a,b),w in A1.items())
            # independently count by choosing both third parameters
            count=0; count1=0
            for t,u in product(range(-N,N+1),repeat=2):
                pairs=max(0,2*N+1-abs(t+q*u))*max(0,2*N+1-abs(q*t-u))
                count+=pairs
                if t: count1+=pairs
            assert (cnt,cnt1)==(count,count1)
            print(N,q,q//N,cnt,cnt1)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    ball_constant()
    examples()
    for R in (2,4,6,8):
        rigid_counts([(a,b) for a,b in product(range(-2*R,2*R+1),repeat=2)
                      if a*a+a*b+b*b<=R*R])
    identities()
    rotations()
    print('All finite checks passed.')
