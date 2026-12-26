"""All colour patterns of n points on a line with at most DMAX distances, by adding the rightmost point.
A pattern: gaps g_1..g_{n-1} > 0 in a rational subspace; distances = interval sums; classes = equal on the subspace."""
import itertools, sys, pickle
from fractions import Fraction as F
from collections import Counter
import z3
def nullspace(rows,m):
    A=[list(map(F,r)) for r in rows]; piv=[]; r=0
    for c in range(m):
        p=next((i for i in range(r,len(A)) if A[i][c]),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; q=A[r][c]; A[r]=[x/q for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]:
                f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[r])]
        piv.append(c); r+=1
    B=[]
    for c in range(m):
        if c in piv: continue
        v=[F(0)]*m; v[c]=F(1)
        for i,p in enumerate(piv): v[p]=-A[i][c]
        B.append(v)
    return A[:r],B
def interior(B,m):
    """strictly positive vector in span(B), exact (z3 over the rationals), or None"""
    if not B: return None
    if len(B)==1:
        v=B[0]
        if all(x>0 for x in v): return v
        if all(x<0 for x in v): return [-x for x in v]
        return None
    t=z3.Reals(' '.join(f't{i}' for i in range(len(B)))); s=z3.Solver()
    for j in range(m): s.add(z3.Sum([t[i]*z3.Q(b[j].numerator,b[j].denominator) for i,b in enumerate(B)])>0)
    if s.check()!=z3.sat: return None
    M=s.model(); val=[(lambda q:F(q.numerator_as_long(),q.denominator_as_long()))(M.eval(x,model_completion=True)) for x in t]
    return [sum(val[i]*B[i][j] for i in range(len(B))) for j in range(m)]
def pairs(n): return list(itertools.combinations(range(n),2))
def form(i,j,m): return [1 if i<=k<j else 0 for k in range(m)]
def classes(B,n):
    d={}; out=[]
    for i,j in pairs(n):
        key=tuple(sum(b[i:j],F(0)) for b in B); out.append(d.setdefault(key,len(d)))
    return tuple(out),len(d)
def extend(level,n,DMAX):
    """level: dict colour-> (basis of relations rows, B, point) for n-1 points"""
    new={}
    m=n-1
    for col,(R,B,pt) in level.items():
        P=pairs(n-1); k=max(col)+1
        rep={c:P[col.index(c)] for c in range(k)}
        base=[list(r)+[F(0)] for r in R]
        # x-p_i for i=n-2 (gap) up to i=1: old class or new; x-p_0 is always new
        def rec(i,rows,news,used):
            if k+news+1+0>DMAX: return
            _,Bs=nullspace(rows,m)
            pt=interior(Bs,m)
            if pt is None: return
            if i==0:
                c2,dd=classes(Bs,n)
                # old pattern must stay exactly the same, and count must match
                if dd!=k+news+1: return
                new[c2]=(nullspace(rows,m)[0],Bs,pt); return
            rec(i-1,rows,news+1,used)
            for c in range(k):
                if c in used: continue
                a,b=rep[c]
                rec(i-1,rows+[[x-y for x,y in zip(form(i,n-1,m),form(a,b,m))]],news,used|{c})
        rec(n-2,base,0,frozenset())
    return new
def rev(col,n):
    P=pairs(n); ix={p:i for i,p in enumerate(P)}
    c=[col[ix[(n-1-j,n-1-i)]] for i,j in P]; d={}
    return tuple(d.setdefault(x,len(d)) for x in c)
if __name__=='__main__':
    D=int(sys.argv[1]); lev={(0,):([],[[F(1)]],[F(1)])}; allv={2:lev}
    for n in range(3,D+2):
        # n-1 points inside a D-distance n-set: at most D-1; further points each cost one more
        lev=extend({c:v for c,v in lev.items()},n,D)
        allv[n]={c:v for c,v in lev.items() if c<=rev(c,n)}
        cnt=Counter((max(c)+1,len(v[1])-1) for c,v in allv[n].items())
        print(n,'points: (d, dim on the line): count up to reversal',dict(sorted(cnt.items())),flush=True)
    pickle.dump(allv,open(f'lines{D}.pkl','wb'))
