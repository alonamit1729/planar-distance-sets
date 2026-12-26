"""The six families that the tracer of loops.py does not follow around. python3 special.py > special.log   (about 1 min)

Part 1, exact (sympy): formulas for the closed curves of cards (5,5) 393, (6,6) 44470, (6,7) 9 and (6,7) 2305. Checked: equal
distances of the card are equal along the curve, identically in the parameter t, and different ones are not; the set drawn on the
card is on the curve; the parameters where two points merge.
Part 2, floating point: on cards (6,7) 231 and (6,7) 265 both ends of the traced arc run into the same equilateral triangle, with all
six points at its corners, and there the curve has a cusp: with r the distance to the triangle, both ends are
T + r u + r^(3/2) c + ..., with the same u and opposite c."""
import itertools, numpy as np, sympy as sp
import warnings; warnings.simplefilter('ignore')
import loops, paths
from loops import families
t=sp.symbols('t',real=True); s3=sp.sqrt(3); cos=(1-t**2)/(1+t**2); sin=2*t/(1+t**2); cos2=cos**2-sin**2          # t = tan(theta/2)
def rot(p,c,s): return (p[0]*c-p[1]*s,p[0]*s+p[1]*c)
def card9(s):                                           # point 4 = e = (cos,sin); point 3 = e(1/2+is); point 2 = point 3 turned by -120 deg about c
    e=(cos,sin); x=(e[0]/2-s*e[1],e[1]/2+s*e[0]); c=(sp.Rational(1,2),s3/6); d=rot((x[0]-c[0],x[1]-c[1]),-sp.Rational(1,2),-s3/2)
    return [(0,0),(1,0),(c[0]+d[0],c[1]+d[1]),x,e,(sp.Rational(1,2),s3/2)]
sinpsi=sin*s3/2-cos/2                                   # sin(theta - 30 deg)
CURVES={'5,5,393':[[(-1,0),(1,0),(2*cos2-1,4*sin*cos),(0,1/t),(0,1/t-4*sin)]],
        '6,6,44470':[[(-1,0),(1,0),(1-2*cos2,4*sin*cos),(2*cos2-1,4*sin*cos),(0,4*sin-t),(0,-t)]],
        '6,7,9':[card9(s3/6),card9(-(2*sinpsi+sp.Rational(1,2))/s3)],
        '6,7,2305':[[(0,0),(1,0),(-1,0),(2,0),(sp.Rational(3,2),t),(-sp.Rational(3,2),t)]]}
def exact(k,v):
    n=v['n']; prs=list(itertools.combinations(range(n),2)); P0=paths.norm(np.array(v['P']))
    for z in CURVES[k]:
        d=[sp.factor(sp.together((z[i][0]-z[j][0])**2+(z[i][1]-z[j][1])**2),extension=s3) for i,j in prs]
        ok=all((sp.simplify(d[a]-d[b])==0)==(v['cls'][a]==v['cls'][b]) for a,b in itertools.combinations(range(len(d)),2))
        g=sp.lambdify(t,[x for p in z for x in p],'numpy'); at=lambda u:paths.norm(np.array(g(u),float).reshape(-1,2)); best=9
        for m in (1,-1):                                # nearest set of the curve to the drawing or its mirror image
            dist=lambda u:np.linalg.norm(loops.paths.rot(at(u),P0*np.array([1,m]))-P0*np.array([1,m]))
            U=np.tan(np.linspace(-1.5705,1.5705,4001)); u=min(U,key=dist); w=abs(u)*.01+.001
            for _ in range(60): u=min((u-w,u-w/3,u,u+w/3,u+w),key=dist); w/=1.7
            if dist(u)<best: best,ub=dist(u),u
        mg={}
        for e,x in zip(prs,d):
            for r in sp.real_roots(sp.Poly(sp.numer(x),t,extension=s3)) if x.has(t) and not x.has(s3) else [complex(q).real for q in sp.Poly(sp.numer(x),t).nroots(n=30,maxsteps=500) if abs(sp.im(q))<1e-9]:
                mg.setdefault(round(float(sp.N(r)),6),set()).add(e)
        q=at(1e7); inf=[e for e in prs if np.linalg.norm(q[e[0]]-q[e[1]])<1e-5]
        q=at(1e-7); zero=[e for e in prs if np.linalg.norm(q[e[0]]-q[e[1]])<1e-5]
        print(k,'pattern holds identically and no more:',ok,'  distance of the drawing from the curve: %.1e'%best,'(t = %.6f)'%ub)
        print('   mergers at t =',{a:sorted(b) for a,b in sorted(mg.items()) if a},'  t -> 0:',zero,'  t -> infinity:',inf)
def cusp(k,v):
    f=paths.Fam(v['n'],v['cls']); P=f.fix(np.array(v['P'])); out=[]
    for s in (1,-1):
        p,st=paths.trace(f,P,s,0.005); q=p[-1]; n=len(q); lab=[min(j for j in range(n) if np.hypot(*(q[i]-q[j]))<1e-2) for i in range(n)]; L=sorted(set(lab)); assert len(L)==3
        z=q[:,0]+1j*q[:,1]; o=np.sign(((z[L[1]]-z[L[0]]).conjugate()*(z[L[2]]-z[L[0]])).imag); w=[0,1,np.exp(1j*o*np.pi/3)]
        T=np.array([w[L.index(x)] for x in lab]); T=paths.norm(np.stack([T.real,T.imag],1)); r=np.array([np.linalg.norm(paths.rot(x,T)-T) for x in p])
        A=[];B=[]
        for i in np.nonzero((r<.04)&(r>.002))[0]: A.append([1,r[i]**.5,r[i],r[i]**1.5]); B.append(((paths.rot(p[i],T)-T)/r[i]).ravel())
        c=np.linalg.lstsq(np.array(A),np.array(B),rcond=None); out.append((lab,o,c[0][0],c[0][1],paths.length(p))); print(k,'end',s,'corners',lab,'orientation',int(o),'length %.4f'%paths.length(p),'fit residual %.1e'%np.abs(np.array(A)@c[0]-np.array(B)).max())
    a,b=out; cs=lambda x,y:x@y/np.linalg.norm(x)/np.linalg.norm(y)
    print('   same triangle:',a[:2]==b[:2],'  |u| %.4f %.4f, cosine of the two u %.6f;  |c| %.4f %.4f, cosine of the two c %.6f'%(np.linalg.norm(a[2]),np.linalg.norm(b[2]),cs(a[2],b[2]),np.linalg.norm(a[3]),np.linalg.norm(b[3]),cs(a[3],b[3])))
if __name__=='__main__':
    J=families()
    for k in loops.EXACT: exact(k,J[k])
    for k in loops.CUSP: cusp(k,J[k])
