#!/usr/bin/env python3
"""Exact checks for the note. Python 3.9+ standard library. Run without -O."""
from itertools import combinations, product
from math import isqrt
from collections import Counter
if not __debug__:
    raise SystemExit("Assertions required; run without -O.")

# Coordinates a+b*w, w^2+w+1=0.
def N(z):
    a,b=z
    return a*a-a*b+b*b
def sub(x,y):
    return x[0]-y[0],x[1]-y[1]
def add(x,y):
    return x[0]+y[0],x[1]+y[1]
def mul(x,y):
    a,b=x; c,d=y
    return a*c-b*d,a*d+b*c-b*d
def bar(z):
    a,b=z
    return a-b,-b
O=(0,0)
T=[O,(1,0),(1,1)]
def rows(B):
    # Row b is the inclusive interval of a satisfying (2a-b)^2+3b^2<=4B.
    h=isqrt(4*B//3)
    for b in range(-h,h+1):
        r=isqrt(4*B-3*b*b)
        lo,hi=(b-r+1)//2,(b+r)//2
        if lo<=hi:
            yield b,lo,hi
def disc(B):
    return {(a,b) for b,l,h in rows(B) for a in range(l,h+1)}
def differences(B):
    # Minkowski sum U+U = U-U. Merge intervals separately in each row.
    intervals={}
    R=list(rows(B))
    for (b,l,h),(c,p,q) in product(R,repeat=2):
        intervals.setdefault(b+c,[]).append((l+p,h+q))
    for b,parts in intervals.items():
        top=None
        for l,h in sorted(parts):
            if top is not None:
                l=max(l,top+1)
            if h>=l:
                for a in range(l,h+1):
                    yield a,b
                top=h
def counts(B):
    m=sum(h-l+1 for b,l,h in rows(B))
    ns=set(); size=fixed=0
    for a,b in differences(B):
        size+=1; fixed+=b==0; ns.add(N((a,b)))
    d0=len(ns)-1
    assert (size+fixed)%2==0
    d3=d0+(size+fixed)//2
    # Fixed by z -> -bar z iff 2a=b.
    ds=d0+(m+2*isqrt(B//3)+1)//2
    return m,size,d0,d3,ds
def small(B):
    U=disc(B); D={sub(x,y) for x,y in product(U,repeat=2)}
    assert D==set(differences(B))
    m,size,d0,d3,ds=counts(B)
    assert m==len(U) and size==len(D)
    assert d0==len({N(z) for z in D if z!=O})
    polys=set()
    for (x,v),(y,w) in combinations(product(U,T),2):
        a,b=sub(x,y),sub(v,w)
        h,k=mul(a,bar(b))
        polys.add((N(a),2*h-k,N(b)))
    assert d3==len(polys)
    assert ds==d0+len({(N((a,b)),b) for a,b in U})
    # Every transverse triangle x(v)=a+b*v. A turn requires the conjugate
    # slope to occur on another triangle. Count by the first two entries.
    slopes=Counter()
    for a,c in product(U,repeat=2):
        b=sub(c,a)
        if add(a,mul(b,T[2])) in U:
            slopes[b]+=1
    assert slopes[O]==m
    assert any(b!=bar(b) and slopes[bar(b)] for b in slopes)
    # Every triangle pair of conjugate nonreal slopes gives 3 direct maps.
    turns=3*sum(v*slopes[bar(b)] for b,v in slopes.items() if b!=bar(b))
    if B in (1,7):
        assert turns=={1:126,7:15888}[B]
        print(f'R^2={B}: transverse triangles={sum(slopes.values())}, turning 3-matches={turns}')
def nine():
    # x+t*i*v, with x,v in T. Middle coefficient divided by sqrt(3).
    c=set()
    for (x,v),(y,w) in combinations(product(T,T),2):
        a,b=sub(x,y),sub(v,w)
        c.add((N(a),mul(a,bar(b))[1],N(b)))
    assert len(c)==5
    print('Nine-point triples:',sorted(c))
def grid(m):
    # Ordered equal-length comparisons in one m by m integer grid.
    r=Counter()
    for a,b in product(range(1-m,m),repeat=2):
        if a or b:
            r[a*a+b*b]+=(m-abs(a))*(m-abs(b))
    assert sum(r.values())==m*m*(m*m-1)
    return sum(v*v for v in r.values())
def collision_demo(k):
    # Interpolate at q=i,2i,3i. Endpoints 0 and prod(t-q).
    # Other trajectories t-ji+c*prod(t-q), j in {1,2,3}, c=1..k.
    # Represent the three evaluations after dividing by i.
    vals=[(0,0,0),(0,0,0)]+[tuple(h-j for h in (1,2,3))
                             for j in (1,2,3) for _ in range(k)]
    blocks=[{i for i,row in enumerate(vals) if row[h]==0} for h in range(3)]
    assert all(len(b)==k+2 for b in blocks)
    assert all(a&b=={0,1} for a,b in combinations(blocks,2))
    for col in product((0,1),repeat=3):
        assert any(col[a]==col[b] and blocks[a]&blocks[b]=={0,1}
                   for a,b in combinations(range(3),2))
    print('Odd cycle example: block sizes', [len(b) for b in blocks])
def pole_intervals():
    # Enumerate all possible target orders (c,a+b-c) at conjugate roots.
    # Check the two source pole budgets separately, both orientations.
    checks=0
    for a,b in product(range(12),repeat=2):
        for l,r in product(range(a+1),range(b+1)):
            good=[c for c in range(a+b+1)
                  if max(0,a-c,c-b)<=l and max(0,c-a,b-c)<=r]
            formula=max(0,1+min(2*l-a+b,2*r+a-b))
            assert len(good)==formula
            checks+=1
    print('Conjugate order intervals checked:',checks)
if __name__=='__main__':
    pole_intervals()
    nine()
    for B in range(1,22):
        small(B)
    print('R^2 |U| |Delta| d(U) n3 d3 d_slider')
    for B,want in [(100,852),(1000,8271),(10000,81111),(100000,801225)]:
        m,size,d0,d3,ds=counts(B)
        print(B,m,size,d0,3*m,d3,ds)
        assert d3==want
    collision_demo(100)
    print('Grid side, ordered comparisons, comparisons/(side^6)')
    for m in (8,16,32,64,128):
        e=grid(m)
        print(m,e,round(e/m**6,5))
    print("All exact assertions passed.")
