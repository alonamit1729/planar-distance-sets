"""Families whose curve lives over a number field F = Q(y)/T: same algorithm, coefficients in F (PARI)."""
import sys,json,time
from params import *
pari('x;y')
class NF_:                                       # element of F(x)
    __slots__=('v','h')
    T=None
    def __init__(s,v): s.v,s.h=v,None
    @classmethod
    def of(c,x): return x if isinstance(x,NF_) else NF_(pari(f'Mod(1,{c.T})')*pari(str(Fraction(x))))
    @staticmethod
    def canon(v):
        n,d=pari.numerator(v),pari.denominator(v); g=pari.gcd(n,d); n,d=n/g,d/g; l=pari.pollead(d,'x') if pari.poldegree(d,'x')>0 else pari.polcoef(d,0,'x') if str(d.type())=='t_POL' and str(pari.variable(d))=='x' else d
        return n/l,d/l
    def __add__(s,o): return NF_(s.v+NF_.of(o).v)
    __radd__=__add__
    def __neg__(s): return NF_(-s.v)
    def __sub__(s,o): return NF_(s.v-NF_.of(o).v)
    def __rsub__(s,o): return NF_(NF_.of(o).v-s.v)
    def __mul__(s,o): return NF_(s.v*NF_.of(o).v)
    __rmul__=__mul__
    def __truediv__(s,o): return NF_(s.v/NF_.of(o).v)
    def __rtruediv__(s,o): return NF_(NF_.of(o).v/s.v)
    def __pow__(s,k): return NF_(s.v**k)
    def __eq__(s,o): return bool(s.v==NF_.of(o).v)
    def __bool__(s): return not bool(s.v==0)
    def key(s):
        if s.h is None: s.h=tuple(str(pari.simplify(pari.lift(q))) for q in NF_.canon(s.v))
        return s.h
    def __hash__(s): return hash(s.key())
    def __repr__(s): return '/'.join('(%s)'%q for q in s.key())
class NBackend:
    def __init__(b,T):
        b.fac=set(); b.nf=pari.nfinit(pari(T)); b.T=pari(T)
        p=2**61
        while True:
            p=int(pari.nextprime(p+1)); r=pari.polrootsmod(b.T,p)
            if len(r)==pari.poldegree(b.T): break
        b.p,b.r=p,int(pari.lift(r[0])); b.cache={}
    def num(b,x): return pari.numerator(NF_.canon(x.v)[0]) if x else None
    def coeffs(b,f):
        f=pari(f); f=f if str(f.type())=='t_POL' and str(pari.variable(f))=='x' else pari.Pol(f,'x')
        return [pari.lift(c) for c in pari.Vecrev(f)]
    def modp(b,f):
        k=str(f)
        if k not in b.cache:
            out=[]
            for c in b.coeffs(f):
                v=pari.subst(c,'y',pari.Mod(b.r,b.p)); out.append(int(pari.lift(v*pari.Mod(1,b.p))))
            b.cache[k]=nmod_poly(out,b.p)
        return b.cache[k]
    def add(b,f):
        if f is None or pari.poldegree(f,'x')<=0: return
        F=pari.nffactor(b.nf,f)
        for i in range(len(F[0])): b.fac.add(str(pari.lift(F[0][i]/pari.pollead(F[0][i]))))
    def cond(b,groups):
        groups=list(groups); g=None
        for G in groups:
            q=nmod_poly([1],b.p)
            for f in G: q*=b.modp(f)
            g=q if g is None else g.gcd(q)
            if g.degree()==0: return
        # exact: irreducible factors of the members of the first group that divide a member of every group
        one=pari(f'Mod(1,{b.T})')
        for f in groups[0]:
            if pari.poldegree(f,'x')<=0: continue
            F=pari.nffactor(b.nf,f)
            for i in range(len(F[0])):
                q=F[0][i]
                if all(any(pari.poldegree(h,'x')>0 and (h*one)%q==0 for h in G) for G in groups): b.fac.add(str(pari.lift(q/pari.pollead(q))))
def member(T,L,q,pattern):
    """The member at a root of q (irreducible over F), over the absolute field."""
    q=pari(q)*pari(f'Mod(1,{T})')
    if pari.poldegree(q,'x')==1: ab=pari(T); th=pari('y'); s0=-pari.polcoef(q,0,'x')/pari.polcoef(q,1,'x'); s0=pari.lift(s0); Tz=pari.subst(ab,'y','z')
    else:
        R_=pari.rnfequation(pari(T),q,1); P=R_[0]; al=pari.lift(R_[1]); k=int(R_[2]); Tz=pari.subst(P,'x','z')
        th=al; s0=pari('x')-k*al            # PARI: y = alpha, root of q = x - k alpha
        th,s0=pari.subst(th,'x','y'),pari.subst(pari.lift(s0),'x','y')
        # absolute root is a root of P in the variable y now
    Pz=Tz; Pl=pari.polredbest(Pz,1); P2=Pl[0]; root=pari.lift(Pl[1])        # root of Pz in terms of root of P2
    e=lambda w: pari.subst(pari.lift(w),'y',pari.Mod(root,P2))
    TH,S0=e(th),e(s0)
    assert pari.subst(pari(T),'y',TH)==0
    qq=sum(pari.subst(pari.lift(c),'y',TH)*S0**k for k,c in enumerate(pari.Vecrev(q))); assert qq==0
    c=[Fraction(str(a)) for a in pari.Vecrev(P2)]; F=fd.NumberField([a/c[-1] for a in c])
    def ev(w):
        v=0
        for a in reversed(list(pari.Vecrev(w if str(w.type())=='t_POL' and str(pari.variable(w))=='x' else pari.Pol(w,'x')))): v=v*S0+pari.subst(pari.lift(a),'y',TH)
        return v
    V=[]
    for x in L:
        n,d=NF_.canon(x.v); d=ev(d)
        if d==0: return None
        w=pari.lift(ev(n)/d); V.append(F.element([Fraction(str(a)) for a in pari.Vecrev(w)] if str(w.type())=='t_POL' else [Fraction(str(w))]))
    return None if any(x==0 for x in V) or len(set(V))<len(V) else fd.LengthSolution(pattern,V)
