"""Patches and class rigidity for the four lattice discs with n >= 2d + 2 of lattices.py (Theorem 16 of the note).

For k = 1, 2, 3, 4: the number of points covered by the largest patch of nondegenerate triangles with sides among
the k shortest distances, and whether the k shortest classes determine the set to first order (floating-point
rank, as in class_rigidity.py).   Run: python3 zoo_classes.py   (about two minutes; output zoo_classes.log)
"""
import numpy as np, itertools, math, collections
def find(par,x):
    while par[x]!=x: par[x]=par[par[x]]; x=par[x]
    return x
def form(a,b,c,T,cx=0,cy=0):
    e1=complex(math.sqrt(a),0); e2=complex(b/(2*math.sqrt(a)), math.sqrt(c-b*b/(4*a)))
    R=int(math.sqrt(T))+3
    return [x*e1+y*e2 for x in range(-R,R+1) for y in range(-R,R+1) if a*(2*x-cx)**2+b*(2*x-cx)*(2*y-cy)+c*(2*y-cy)**2<=T]
def honey():
    e2=complex(-0.5,math.sqrt(3)/2)
    return [x+y*e2 for x in range(-12,13) for y in range(-12,13) if 4*(x*x-x*y+y*y)<=208 and (x+y)%3!=0]
def rank(M):
    s=np.linalg.svd(M,compute_uv=False); return int((s>1e-7*s[0]).sum())
def test(name,pts):
    z=np.array(pts); n=len(z); D=np.abs(z[:,None]-z[None,:]); iu=np.triu_indices(n,1); v=np.unique(np.round(D[iu],7)); d=len(v)
    out=[]; det=[]
    for kk in (1,2,3,4):
        ok=(D<v[kk-1]+1e-6)&(D>0)
        nb=[np.nonzero(ok[i])[0] for i in range(n)]
        T=set()
        for i in range(n):
            for j in nb[i]:
                if j>i:
                    for k in nb[i]:
                        if k>j and ok[j,k] and abs(((z[j]-z[i]).conjugate()*(z[k]-z[i])).imag)>1e-6: T.add((i,j,k))
        T=sorted(T); par=list(range(len(T))); seen={}
        for k,t in enumerate(T):
            for e in itertools.combinations(t,2):
                if e in seen: par[find(par,k)]=find(par,seen[e])
                else: seen[e]=k
        cl=collections.defaultdict(set)
        for k,t in enumerate(T): cl[find(par,k)].update(t)
        out.append(max((len(c) for c in cl.values()),default=0))
        rows=[]
        for a in range(kk):
            I,J=np.nonzero(np.triu(np.abs(D-v[a])<1e-6,1))
            for i,j in zip(I,J):
                w=z[i]-z[j]; row=np.zeros(2*n+kk); row[2*i],row[2*i+1],row[2*j],row[2*j+1]=w.real,w.imag,-w.real,-w.imag; row[2*n+a]=-1; rows.append(row)
        det.append(rank(np.array(rows))==2*n+kk-4)
    print(name,'n',n,'d',d,'n-2d',n-2*d,'largest patch k=1,2,3,4:',out,'k shortest classes determine:',det,flush=True)
test('honeycomb disc',honey())
test('square lattice disc',form(1,0,1,130,1,1))
test('disc in the integers of Q(sqrt(-7))',form(1,1,2,1432))
test('disc in the rhombic lattice 2x^2+xy+2y^2',form(2,1,2,2280))
