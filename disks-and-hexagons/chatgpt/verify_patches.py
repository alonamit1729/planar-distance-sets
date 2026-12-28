"""Exact checks in the basis 1, exp(pi*i/3). Run with Python 3."""
from math import isqrt

def Q(a,b):
    return a*a+a*b+b*b

def hexagon(r,s):
    # Square [0,r+s]^2 clipped by r <= x+y <= 2r+s.
    return [(x,y) for x in range(r+s+1) for y in range(r+s+1)
            if r <= x+y <= 2*r+s]

def disk(M):
    # Q(3x-1,3y-1) <= M. Both coordinates of a vector of
    # norm <= M have absolute value <= sqrt(4M/3).
    B=(isqrt(4*M//3)+1)//3
    return [(x,y) for x in range(-B,B+1) for y in range(-B,B+1)
            if Q(3*x-1,3*y-1)<=M]

def check(name,P,n,k):
    d={Q(x-u,y-v) for i,(x,y) in enumerate(P) for u,v in P[:i]}
    if (len(P),len(d)) != (n,k) or 0 in d:
        raise ValueError((name,len(P),len(d)))
    print(name,len(P),len(d))

for r,s,n,k in [(10,11,363,118),(11,11,397,129),(11,12,432,138),(30,30,2791,776)]:
    check('hexagon(%d,%d)'%(r,s),hexagon(r,s),n,k)
check('disk(993)',disk(993),402,129)
check('disk(7041)',disk(7041),2826,774)
