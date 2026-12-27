"""Do the m shortest distance classes determine a set (Section 6 of the note), for lattice examples of Section 4?

Prints, for m = 1, 2, 3: (number of pairs in the m shortest classes, whether they determine the set to first order).
Run: python3 class_rigidity_examples.py   (about a minute; output class_rigidity_examples.log)
"""
import numpy as np, itertools, math
def rank(M):
    s=np.linalg.svd(M,compute_uv=False); return int((s>1e-7*s[0]).sum())
def test(name,pts):
    z=np.array(pts); n=len(z); z=z/np.abs(z[:,None]-z[None,:]).max()
    iu=np.triu_indices(n,1); D=np.abs(z[:,None]-z[None,:])[iu]
    vals=np.unique(np.round(D,9)); d=len(vals)
    res=[]
    for m in (1,2,3):
        rows=[];
        for a in range(m):
            idx=np.nonzero(np.abs(D-vals[a])<1e-8)[0]
            for r in idx:
                i,j=iu[0][r],iu[1][r]; v=z[i]-z[j]; row=np.zeros(2*n+m)
                row[2*i],row[2*i+1],row[2*j],row[2*j+1]=v.real,v.imag,-v.real,-v.imag; row[2*n+a]=-1; rows.append(row)
        M=np.array(rows); res.append((len(rows),rank(M)==2*n+m-4))
    print(name,'n',n,'d',d,'shortest m classes determine (pairs, yes/no):',res,flush=True)
def form(a,b,c,T,cond=lambda x,y:True):
    # points x*e1+y*e2 with Gram form a x^2+b xy+c y^2 <= T
    e1=complex(math.sqrt(a),0); e2=complex(b/(2*math.sqrt(a)), math.sqrt(c-b*b/(4*a)))
    R=int(math.sqrt(T))+3
    return [x*e1+y*e2 for x in range(-R,R+1) for y in range(-R,R+1) if a*x*x+b*x*y+c*y*y<=T and cond(x,y)]
test('square lattice disc',form(1,0,1,34))
test('honeycomb disc',form(1,-1,1,60,lambda x,y:(x+y)%3!=0))
test('honeycomb + centre',form(1,-1,1,60,lambda x,y:(x+y)%3!=0 or (x,y)==(0,0)))
test('triangular lattice without every third line',form(1,-1,1,60,lambda x,y:(x-y)%3!=0))
test('rhombic 2,1,2',form(2,1,2,300))
test('sqrt(-7) ring',form(1,1,2,150))
