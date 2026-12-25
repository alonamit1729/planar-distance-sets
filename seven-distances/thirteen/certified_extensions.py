"""Exact rational-core extension and conservative dyadic interval search.

No tolerance or approximate coincidence is used in a rejection decision.
The nonrational branch returns unresolved choices, not certified solutions.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
import sympy as sp
from flint import fmpz

# A multiquadratic real is a tuple (squarefree positive integer, rational).
def mq(x):
    x = Q(x)
    return ((1, x),) if x else ()

def normalize(d):
    return tuple(sorted((r, q) for r, q in d.items() if q))

def add(x, y):
    d = dict(x)
    for r, q in y: d[r] = d.get(r, Q(0)) + q
    return normalize(d)

def neg(x): return tuple((r, -q) for r, q in x)
def sub(x, y): return add(x, neg(y))
def scale(x, q): return tuple((r, a*q) for r, a in x if a*q)

def mul(x, y):
    d = {}
    for r, a in x:
        for s, b in y:
            g = gcd(r,s); t = (r//g)*(s//g)
            d[t] = d.get(t,Q(0)) + a*b*g
    return normalize(d)

@lru_cache(maxsize=None)
def radical(c):
    c = Q(c)
    if c <= 0:
        if c == 0: return ()
        raise ValueError("negative radical")
    n = c.numerator * c.denominator
    a, r = 1, 1
    for p,e in sp.factorint(n).items():
        # No probabilistic factorization acceptance is needed: factorint returns
        # prime factors; verify reconstruction and FLINT certified primality.
        if not fmpz(int(p)).is_prime(): raise ArithmeticError("nonprime factor")
        a *= int(p)**(int(e)//2)
        if e % 2: r *= int(p)
    if a*a*r != n: raise ArithmeticError("incorrect factorization")
    return ((r, Q(a,c.denominator)),)

def mq_point(p): return tuple(mq(x) for x in p)

def mq_d2(K, p, q):
    x,y = (sub(a,b) for a,b in zip(p,q))
    return add(add(scale(mul(x,x),K.A), scale(mul(x,y),2*K.C)),scale(mul(y,y),K.B))

def rational_choices(K,b,good,irr,need):
    base = tuple(map(mq_point,K.points)); old = {mq(x) for x in K.distances()}
    gp = {mq_point(p) for p in good}; ip = set()
    for f,nv,c in irr:
        if c <= 0: continue
        h = radical(Q(c))
        for e in (1,-1):
            ip.add(tuple(add(mq(x),scale(h,e*y)) for x,y in zip(f,nv)))
    ip.difference_update(base); ip.difference_update(gp)
    gp.difference_update(base)
    pts = sorted(ip)+sorted(gp); nirr=len(ip)
    new = [{mq_d2(K,p,q) for q in base}-old for p in pts]
    @lru_cache(maxsize=None)
    def pair(i,j): return mq_d2(K,pts[i],pts[j])
    out=[]
    def go(ch,start,v):
        if len(ch)==need:
            out.append(tuple(pts[i] for i in ch)); return
        stop = len(pts)-need+len(ch)+1
        for j in range(start,min(stop,nirr) if not ch else stop):
            w=v|new[j]
            if len(w)>b: continue
            w=w|({pair(i,j) for i in ch}-old)
            if len(w)<=b: go(ch+[j],j+1,w)
    if need: go([],0,set())
    return out

def rational_shape(K,ch,fd,ff):
    pts=tuple(map(mq_point,K.points))+tuple(ch)
    rs=sorted({r for p in pts for x in p for r,a in x if r!=1})
    if not rs:
        return ff.shape_key(K.with_points(tuple(dict(x).get(1,Q(0)) for x in p) for p in ch),0,None)
    if len(rs)==1:
        F=fd.NumberField([-rs[0],0,1])
        cv=lambda x: F.element([dict(x).get(1,Q(0)),dict(x).get(rs[0],Q(0))])
        root=1
    else:
        # Exact compositum only for surviving completions.
        alpha=sp.to_number_field(sum(sp.sqrt(r) for r in rs))
        poly=alpha.minpoly
        F=fd.NumberField([Q(x) for x in reversed(poly.all_coeffs())])
        expr=lambda x: sum(sp.Rational(a.numerator,a.denominator)*sp.sqrt(r) for r,a in x)
        cv=lambda x:F.element([Q(a) for a in reversed(sp.to_number_field(expr(x),alpha).coeffs())])
        # The primitive element is the sum of distinct positive radicals.
        # Identify its real root with outward dyadic bounds, not evalf.
        bits=64
        while True:
            D=Dyadic(bits); a=(0,0)
            for r in rs: a=D.add(a,D.sqrt(D.point(r)))
            L,H=Q(a[0],D.S),Q(a[1],D.S)
            roots=[i for i,(lo,hi) in enumerate(F.intervals) if lo<L and H<hi]
            if len(roots)==1: root=roots[0]; break
            bits*=2
    conf=fd.Configuration([tuple(cv(x) for x in p) for p in pts],F.one*K.A,F.one*K.B,F.one*K.C)
    return ff.shape_key(conf,root,F)

def diagnostic_hit(K,ch):
    import math
    cv=lambda x:sum(float(a)*math.sqrt(r) for r,a in x)
    return [tuple(map(float,p)) for p in K.points]+[tuple(cv(x) for x in p) for p in ch]+[(float(K.A),float(K.B),float(K.C))]

# Fixed-point intervals [lo/S,hi/S]; every endpoint operation rounds outwards.
class Dyadic:
    def __init__(self,bits): self.S=1<<bits
    def bounds(self,a,b):
        S=self.S; a,b=Q(a),Q(b)
        return (a.numerator*S//a.denominator,-((-b.numerator*S)//b.denominator))
    def point(self,a): return self.bounds(a,a)
    def add(self,a,b): return a[0]+b[0],a[1]+b[1]
    def sub(self,a,b): return a[0]-b[1],a[1]-b[0]
    def mul(self,a,b):
        z=[x*y for x in a for y in b]; S=self.S
        return min(z)//S,-((-max(z))//S)
    def square(self,a):
        l,h=a; S=self.S
        return (0 if l<=0<=h else min(l*l,h*h)//S),-((-max(l*l,h*h))//S)
    def sqrt(self,a):
        if a[1]<0: raise ArithmeticError("negative interval")
        l=isqrt(max(0,a[0])*self.S); t=a[1]*self.S; h=isqrt(t)
        return l,h+(h*h!=t)

def stabbing(intervals):
    """Minimum number of reals needed to hit closed intervals (exact integers)."""
    count=0; last=None
    for l,h in sorted(intervals,key=lambda x:x[1]):
        if last is None or l>last: count+=1; last=h
    return count

def interval_choices(K,b,F,root,good,irr,need,bits=128):
    D=Dyadic(bits)
    while F.intervals[root][1]-F.intervals[root][0]>Q(1,D.S):
        F._narrow(root)
    @lru_cache(maxsize=None)
    def E(x):
        if hasattr(x,'c'): return D.bounds(*F.enclose(x,root))
        return D.point(x)
    A,B,C=E(K.A),E(K.B),E(2*K.C)
    def d2(p,q):
        x,y=(D.sub(a,b) for a,b in zip(p,q))
        return D.add(D.add(D.mul(A,D.square(x)),D.mul(B,D.square(y))),D.mul(C,D.mul(x,y)))
    def enp(p): return tuple(E(x) for x in p)
    # Distinct radical points: square of displacement and orientation identify
    # the displacement vector, provided the radicand is positive.
    pts=[]; keys=set()
    for f,nv,c in irr:
        if F.sign(c,root)<=0: continue
        v=next(x for x in nv if x!=0); orient=F.sign(v,root)
        h=D.sqrt(E(c))
        for e in (1,-1):
            key=(f,c*nv[0]*nv[0],c*nv[0]*nv[1],c*nv[1]*nv[1],e*orient)
            if key in keys: continue
            keys.add(key)
            pts.append((tuple(D.add(E(x),D.mul(h,E(e*y))) for x,y in zip(f,nv)),(f,nv,c,e)))
    nirr=len(pts)
    if not nirr: return []
    pts.extend((enp(p),p) for p in good)
    P=list(map(enp,K.points)); old=[E(x) for x in K.distances()]
    # Do not discard a distance merely because its interval overlaps an old one.
    new=[[d2(p,q) for q in P] for p,_ in pts]; limit=len(old)+b
    @lru_cache(maxsize=None)
    def pair(i,j): return d2(pts[i][0],pts[j][0])
    out=[]
    def go(ch,start,v):
        if len(ch)==need:
            out.append(tuple(pts[i][1] for i in ch)); return
        stop=len(pts)-need+len(ch)+1
        for j in range(start,min(stop,nirr) if not ch else stop):
            w=v+new[j]+[pair(i,j) for i in ch]
            if stabbing(w)<=limit: go(ch+[j],j+1,w)
    if need: go([],0,old)
    return out

def certified_choices(K,b,F,root,good,irr,need):
    if not irr or not need: return []
    if F is None: return rational_choices(K,b,good,irr,need)
    for bits in (128,256,512,1024):
        out=interval_choices(K,b,F,root,good,irr,need,bits)
        if not out: return []
    return out
