"""Every collinear pattern bent onto a circle: same pattern (numerically), and the tangent dimension of its solution set there."""
import pickle, itertools, math
from fractions import Fraction as F
import numpy as np
from lines import pairs
def generic(col,B,pt,n):
    import random
    random.seed(5); k=max(col)+1; P=pairs(n)
    for den in (3,7,11,29,101,1009,10007):
        for _ in range(60):
            t=[F(random.randint(-den,den),den) for b in B]; p=[a+sum(c*b[j] for c,b in zip(t,B))*(max(pt)*F(1,2)) for j,a in enumerate(pt)]
            if min(p)>0 and len({sum(p[i:j]) for i,j in P})==k: return p
    raise SystemExit('no generic point')
allv=pickle.load(open('lines8.pkl','rb'))
for n in range(3,10):
    for c,(R,B,pt) in allv[n].items():
        d=max(c)+1; m=len(B)-1; p=generic(c,B,pt,n) if m else pt
        x=np.array([0]+list(itertools.accumulate(map(float,p)))); x/=x[-1]
        ok=[]
        for total in (0.7,1.9):   # total arc angle < pi: chord strictly increasing in arc
            P=np.array([[math.cos(t*total),math.sin(t*total)] for t in x]); E=pairs(n)
            D=[np.hypot(*(P[i]-P[j])) for i,j in E]
            same=max((abs(D[a]-D[b]) for a,b in itertools.combinations(range(len(E)),2) if c[a]==c[b]),default=0)
            diff=min((abs(D[a]-D[b]) for a,b in itertools.combinations(range(len(E)),2) if c[a]!=c[b]),default=1)
            J=np.zeros((len(E),2*n+d))
            for e,(i,j) in enumerate(E):
                v=2*(P[i]-P[j]); J[e,2*i:2*i+2]=v; J[e,2*j:2*j+2]=-v; J[e,2*n+c[e]]=-1
            dim=2*n+d-np.linalg.matrix_rank(J,tol=1e-9)-4; ok.append((same<1e-12<1e-6<diff,int(dim)))
        print((n,d),'arc family dim',m+1,'exact pattern, tangent dim:',ok, '' if ok[0][1]==m+1 else '<- tangent space bigger')
