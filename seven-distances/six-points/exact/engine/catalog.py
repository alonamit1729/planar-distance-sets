"""Root certification, exact similarity keys, and comparison with a decimal release."""
from algebra import *
from flint import ctx, fmpq_mat
from decimal import Decimal
from fractions import Fraction
from functools import lru_cache
from collections import Counter,defaultdict

VP=[tuple(E.index(tuple(sorted(e))) for e in it.combinations(v,2))
    for v in it.permutations(range(6))]
def word(q,order):
    w=bytes(order.index(int(i))+48 for i in q)
    return min(bytes(map(w.__getitem__,s)) for s in VP).decode()
def actions(q):
    idx=[q.index(c) for c in '0123456']
    actions=set()
    for v in VP:
        s=''.join(q[v[j]] for j in idx)
        if len(set(s))==7 and all(q[j]==s[int(a)] for a,j in zip(q,v)):
            actions.add(s)
    require(actions)
    return sorted(actions)
def sign(x):return int(x>0)-int(x<0)
def tarski(f,g):
    a,b=f,(f.derivative()*g)%f
    plus=[];minus=[]
    while a:
        s=sign(a.leading_coefficient())
        plus.append(s);minus.append(s*(-1)**a.degree())
        if not b:break
        a,b=b,-(a%b)
        if b:b=b/abs(b.leading_coefficient())
    def var(x):return sum(i!=j for i,j in zip(x,x[1:]))
    return var(minus)-var(plus)
def interval(g,a,b):
    # Outward rounding to a dyadic grid. Integer Horner on the numerator,
    # then divide by the positive common denominator.
    k=max(224,min(8192,int(a.denominator).bit_length()))
    D=1<<k
    x=(int(a.numerator)*D)//int(a.denominator)
    y=-((-int(b.numerator)*D)//int(b.denominator))
    l=r=0
    for v in reversed(g.numer().coeffs()):
        c=int(v)<<k
        u=l*x,l*y,r*x,r*y
        l,r=(min(u)>>k)+c,c-((-max(u))>>k)
    d=int(g.denom())
    return Q(l//d,D),Q(-((-r)//d),D)
class Root:
    # f squarefree. The closed bracket has exactly one root, strictly
    # inside, or has been collapsed to a rational singleton.
    def __init__(self,f,a,b):
        self.f=f;self.a=a;self.b=b;self.left=sign(f(a))
        require((a<b and f(a)*f(b)<0) or (a==b and not f(a)))
    def refine(self):
        x=(self.a+self.b)/2;s=sign(self.f(x))
        if not s:self.a=self.b=x
        elif s==self.left:self.a=x
        else:self.b=x
    def sgn(self,g):
        g=g%self.f
        if not g:return 0
        for step in range(4096):
            if self.a==self.b:return sign(g(self.a))
            l,r=interval(g,self.a,self.b)
            if l>0:return 1
            if r<0:return -1
            if step==0:
                d=g.gcd(self.f)
                if d(self.a)*d(self.b)<0:return 0
            self.refine()
        raise ValueError('sign cap')
def isolate(f):
    n=tarski(f,one)
    if not n:return []
    for bits in (192,384,768,1536,3072):
        with ctx.workprec(bits):
            boxes=[]
            for z,_ in f.complex_roots():
                if not z.imag.is_zero():continue
                a,b=z.real.lower().fmpq(),z.real.upper().fmpq()
                d=(1+abs(a))/Q(2**(bits-6))
                boxes.append((a-d,b+d))
        boxes.sort()
        if len(boxes)==n and all(a<b and f(a)*f(b)<0 for a,b in boxes) and all(
                r<l for (_,r),(l,_) in zip(boxes,boxes[1:])):
            return [Root(f,a,b) for a,b in boxes]
    raise ValueError('isolation cap')
def inv(u,f):
    d,v,_=u.xgcd(f)
    require(d==1 and (u*v)%f==1)
    return v
def compose(p,u,f):
    a=P([])
    for c in reversed(p.coeffs()):a=(a*u+c)%f
    return a
def primitive(u):
    v=u.numer()
    v=v//v.content()
    if v.leading_coefficient()<0:v=-v
    return tuple(int(x) for x in v.coeffs())
def number_key(F,u,R):
    # F is an irreducible factor at the chosen root. In Q[x]/F,
    # multiplication by u has characteristic polynomial minpoly(u)^e.
    d=F.degree()
    a=u%F;rows=[]
    for _ in range(d):
        rows.append([a[i] for i in range(d)])
        a=(a*t)%F
    h=fmpq_mat(rows).charpoly()
    h=h//h.gcd(h.derivative())
    require(not compose(h,u,F))
    # Thom signs distinguish the real roots even if their decimal
    # presentations agree. Evaluate derivatives on a rational box first.
    l,r=interval(u,R.a,R.b)
    sig='';v=h.derivative()
    while v.degree()>0:
        a,b=interval(v,l,r)
        s=1 if a>0 else -1 if b<0 else R.sgn(compose(v,u,F))
        require(s!=0)
        sig+='+' if s==1 else '-'
        v=v.derivative()
    return (primitive(h),sig)
def containing(factors,R):
    choices=[F for F in factors if F(R.a)*F(R.b)<=0]
    require(len(choices)==1)
    return choices[0]
@lru_cache(maxsize=8192)
def decimal_cell(s):
    d=Decimal(s);require(d.is_finite() and 0<d<=1)
    a=Fraction(d)
    # Closed outer half-unit in the last of 14 significant places.
    radius=Fraction(10)**(d.adjusted()-13)/2
    return tuple(Q(x.numerator,x.denominator) for x in (a-radius,a+radius))
def matches(item,row):
    w,key,R,U=item
    if row[7] not in ('-',w):return False
    if Fraction(row[6])!=1:return False
    for v,s in zip(U,row[:6],strict=True):
        a,b=decimal_cell(s)
        if R.sgn(v-a)<0 or R.sgn(v-b)>0:return False
    return True
def compare(items,rows):
    candidates=[[j for j,r in enumerate(rows) if matches(c,r)] for c in items]
    ok=(len(items)==len(rows) and all(len(l)==1 for l in candidates)
        and len({l[0] for l in candidates})==len(rows))
    return ok,candidates
def catalogue(q,m,f,W):
    if f.degree()==0:return [0]*6,[],[]
    H=validate(q,m,f,W)
    roots=isolate(f);counts=Counter();labels=[];items={};mass=Counter()
    cache={}
    factors=[z for z,_ in f.factor()[1]]
    for j,R in enumerate(roots):
        h=R.sgn(H)
        signs=[R.sgn(v) for v in W]
        require(0 not in signs)
        if h<0:
            counts['negative' if -1 in signs else 'indefinite']+=1
            labels.append([j,h,''.join('+' if s>0 else '-' for s in signs)])
            continue
        require(min(signs)==1)
        if not h:counts['collinear']+=1
        F=containing(factors,R)
        ranks=[0]*7
        for a,b in it.combinations(range(7),2):
            s=R.sgn(W[a]-W[b]);require(s)
            ranks[a if s>0 else b]+=1
        require(sorted(ranks)==list(range(7)))
        order=sorted(range(7),key=ranks.__getitem__)
        w=word(q,order)
        key=(primitive(F),order[-1])
        if key not in cache:
            z=inv(W[order[-1]],F)
            cache[key]=[(v*z)%F for v in W]
        U=[cache[key][i] for i in order[:-1]]
        K=tuple(number_key(F,v,R) for v in U)
        mass[w,K]+=1
        if (w,K) not in items:items[w,K]=(w,K,R,U)
        labels.append([j,h,''.join(map(str,ranks)),list(items).index((w,K))])
        counts['accepted']+=1
    # Independent signed query, including the trace-zero case.
    require(tarski(f,H)==2*counts['accepted']-counts['collinear']-len(roots))
    if items:
        g=len(actions(q))
        require(all(n==g for n in mass.values()),'orbit mass')
    return [f.degree(),len(roots),counts['negative'],counts['indefinite'],
            counts['collinear'],counts['accepted']],list(items.values()),labels

def fast(q,m,f,W):
    """Canonical section of the action on assignments. No factorization."""
    if not f.degree():return [0]*6,[],[]
    H=validate(q,m,f,W)
    roots=isolate(f)
    labels=[];items=[];negative=indef=zero=accepted=0
    G=actions(q)
    for j,R in enumerate(roots):
        h=R.sgn(H)
        signs=[R.sgn(v) for v in W]
        require(0 not in signs)
        if h<0:
            if -1 in signs:negative+=1
            else:indef+=1
            labels.append([j,h,''.join('+' if s>0 else '-' for s in signs)])
            continue
        require(min(signs)==1)
        zero+=int(h==0)
        accepted+=1
        rank=[0]*7
        for a,b in it.combinations(range(7),2):
            s=R.sgn(W[a]-W[b]);require(s)
            rank[a if s>0 else b]+=1
        require(sorted(rank)==list(range(7)))
        least=min(tuple(rank[int(i)] for i in perm) for perm in G)
        keep=tuple(rank)==least
        labels.append([j,h,''.join(map(str,rank)),int(keep)])
        if keep:
            order=sorted(range(7),key=rank.__getitem__)
            w=word(q,order)
            items.append((w,j,R,[W[i] for i in order]))
    require(len(items)*len(G)==accepted,'orbit mass')
    require(tarski(f,H)==2*accepted-zero-len(roots))
    return [f.degree(),len(roots),negative,indef,zero,accepted],items,labels

def fits(item,row):
    w,j,R,U=item
    if row[7] not in ('-',w) or Fraction(row[6])!=1:return False
    for v,s in zip(U[:6],row[:6],strict=True):
        a,b=decimal_cell(s)
        if R.sgn(v-a*U[-1])<0 or R.sgn(v-b*U[-1])>0:return False
    return True
def compare_fast(items,rows):
    candidates=[[j for j,r in enumerate(rows) if fits(c,r)] for c in items]
    return (len(items)==len(rows) and all(len(l)==1 for l in candidates)
        and len({l[0] for l in candidates})==len(rows)),candidates
