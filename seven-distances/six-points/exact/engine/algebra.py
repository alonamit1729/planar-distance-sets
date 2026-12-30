"""Exact ideal-membership replay for the open (6,7) chart. No CAS basis assumption."""
import itertools as it, json, subprocess
from pathlib import Path
from flint import fmpq as Q, fmpq_poly as P

E=list(it.combinations(range(6),2))
T=1<<56
X=[T-(1<<(8*i)) for i in range(6)]
one=P([1]); t=P([0,1])
def require(ok,why="invalid witness"):
    if not ok: raise ValueError(why)
def unpack(x): return (-x)%(T)
def degree(x): return (x+T-1)//T
def exps(x):
    h=unpack(x)
    return tuple((h>>(8*i))&255 for i in range(6))
def divides(x,y):
    # Each exponent <128, so all six component differences have their
    # high bit set after adding a bias of 128 iff there was no borrow.
    M=0x808080808080
    return ((unpack(y)+M-unpack(x))&M)==M
def lcm(x,y):return sum(a*max(i,j) for a,i,j in zip(X,exps(x),exps(y)))
def plus(f,g,k=1,d=0):
    for m,c in g.items():
        j=m+d
        a=f.get(j,0)+c*k
        if a:f[j]=a
        else:f.pop(j,None)
    return f
def times(f,g):
    out={}
    for d,k in g.items():plus(out,f,k,d)
    return out
def mat(p,S):
    D={e:S[int(i)] for e,i in zip(E,p,strict=True)}
    def get(i,j):return D[min(i,j),max(i,j)] if i!=j else 0
    return [[get(0,i)+get(0,j)-get(i,j) for j in range(1,6)]for i in range(1,6)]
def build(p):
    require(len(p)==15 and p[0]=='0' and set(p)==set('0123456'))
    D=dict(zip(E,[0 if i=='0' else X[int(i)-1] for i in p]))
    def c(i,j):
        a=plus({D[0,i]:1},{D[0,j]:1})
        return plus(a,{D[min(i,j),max(i,j)]:1},-1) if i!=j else a
    A=[[c(i,j) for j in range(1,6)] for i in range(1,6)]
    F=[]
    for I,J in it.combinations_with_replacement(it.combinations(range(5),3),2):
        a,b,h=(A[i] for i in I)
        v={}
        for j,k,l in (J,J[1:]+J[:1],J[2:]+J[:2]):
            plus(v,times(a[j],plus(times(b[k],h[l]),times(b[l],h[k]),-1)))
        if v:F.append(v)
    return F
def search(F,timeout):
    inp=['w 6 '+str(len(F))]
    for f in F:
        inp.append(str(len(f)))
        inp.extend(f'{a} {unpack(m)}' for m,a in f.items())
    return json.loads(subprocess.check_output([str(Path(__file__).with_name('search').resolve())],
                  input='\n'.join(inp)+'\n',text=True,timeout=timeout))
def monic(v):
    a=Q(v[max(v)])
    return {m:Q(x)/a for m,x in v.items()}
def reduce_poly(v,rule):
    if not v:return {}
    require(degree(max(v))<120,'monomial cap')
    out={}
    while v:
        m=max(v);a=v.pop(m)
        s=rule(m)
        if s is None:out[m]=a
        else:plus(v,s,-a)
    return out
def rules(G):
    table={}
    ordered=sorted([(max(g),g) for g in G],key=lambda z:len(z[1]))
    def rule(m):
        if m not in table:
            table[m]=next(({x+m-j:a for x,a in g.items() if x!=j}
                           for j,g in ordered if divides(j,m)),None)
        return table[m]
    return rule
def replay(F,proof):
    # All polynomials constructed here are in the input ideal. Missing
    # pairs can impede the search, never validate a false identity.
    G=[]
    for i,j in proof:
        if i==-1:
            require(0<=j<len(F))
            v=F[j].copy()
        else:
            require(0<=i<j<len(G))
            a,b=G[i],G[j];x,y=max(a),max(b)
            z=lcm(x,y);require(degree(z)<120)
            v=plus(plus({},a,1,z-x),b,-1,z-y)
        v=reduce_poly(v,rules(G))
        require(v,'spurious reduction')
        G.append(monic(v))
    # Interreduce only minimal leaders, exactly as a speed optimization.
    R=[]
    for i,g in enumerate(G):
        if any(divides(max(h),max(g)) for h in G if h is not g):continue
        R.append(reduce_poly(g.copy(),rules(G[:i]+G[i+1:])))
    return rules(R)
def krylov(h,rule,m,cap):
    A={}
    L={x:m**j for j,x in enumerate(X)}
    def elim(u,v):
        while u and max(u) in A:
            a,b=A[max(u)];c=Q(u[max(u)])
            plus(u,a,-c);v-=b*c
        return v
    u=h
    for i in range(cap+1):
        w=u.copy();v=elim(w,t**i)
        if not w:
            W=[one]
            for x in X:
                r=reduce_poly(times(h,{x:1}),rule)
                a=-elim(r,P([]))
                if r:return
                W.append(a)
            return v,W
        A[max(w)]=monic(w),v/Q(w[max(w)])
        u=reduce_poly(times(u,L),rule)
def open_support(g,W):
    require(g and g.degree()>0)
    f=g//g.gcd(g.derivative())
    for v in W[1:]+[a-b for a,b in it.combinations(W,2)]: f=f//f.gcd(v)
    return f,[v%f for v in W]
def eliminate(p,proof=None,recipe=None,timeout=8):
    F=build(p)
    if proof is None:proof=search(F,timeout)
    rule=replay(F,proof)
    fac=[{x:1} for x in X]+[{x:1,y:-1} for x,y in it.combinations([0]+X,2)]
    h={0:1}
    for k in range(1,5):
        for a in fac:
            h=reduce_poly(times(h,a),rule)
            if not h:return proof,[k,0,0],one,[]
        if recipe and recipe[0]!=k:continue
        for m in ([recipe[1]] if recipe else [2,3]):
            cap=recipe[2] if recipe else 48
            require(m in (2,3) and 0<=cap<=48)
            A=krylov(h,rule,m,cap)
            if A:
                g,W=A
                return proof,[k,m,g.degree()],*open_support(g,W)
    raise ValueError('no separating relation within cap')
def validate(p,m,f,W):
    require(f.degree()>0 and f.gcd(f.derivative())==1 and len(W)==7 and W[0]==one)
    require(all(f.gcd(v)==1 for v in W+[a-b for a,b in it.combinations(W,2)]))
    require(not (sum((v*m**i for i,v in enumerate(W[1:])),P([]))-t)%f)
    C=mat(p,W)
    require(C[0][0]==2)
    A=[[ (2*C[i][j]-C[0][i]*C[0][j])%f for j in range(1,5)] for i in range(1,5)]
    for (i,j),(a,b) in it.combinations_with_replacement(it.combinations(range(4),2),2):
        require(not (A[i][a]*A[j][b]-A[i][b]*A[j][a])%f,'rank')
    return sum((A[i][i] for i in range(4)),P([]))
