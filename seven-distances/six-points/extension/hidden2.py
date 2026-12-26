"""Tangency candidates: compute the point P, keep those with exactly seven distances and no equality beyond the two imposed,
and find the sign of the second-order term of Delta along the base curve (negative: the set is isolated)."""
import json,itertools
import mpmath as mp, sympy as sp
from fam34 import row,norm; from pat import canp
from fractions import Fraction
mp.mp.dps=60; E5=list(itertools.combinations(range(5),2)); s1,s2,s3=V=sp.symbols('s1:4')
B={r[0]:r for r in json.load(open('flexbase.json'))}; out=[]; from collections import Counter; C=Counter()
for idx,ci,dl,where,vh,v,X_,Y_ in json.load(open('hidden_raw.json')):
    col=B[idx][1]; s=[mp.mpf(Fraction(x).numerator)/Fraction(x).denominator for x in vh]; e={x:s[c] for x,c in zip(E5,col)}
    d=lambda i,j: mp.mpf(0) if i==j else e[min(i,j),max(i,j)]
    X=[mp.mpf(0),mp.mpf(1)]+[(d(0,i)-d(1,i)+1)/2 for i in (2,3,4)]; Y2=[mp.mpf(0)]*2+[d(0,i)-X[i]**2 for i in (2,3,4)]
    b=max((2,3,4),key=lambda i:Y2[i])
    if Y2[b]<mp.mpf(10)**-20: C['collinear base']+=1; continue
    yb=mp.sqrt(Y2[b]); Y=[mp.mpf(0)]*2+[((d(0,i)+d(0,b)-d(i,b))/2-X[i]*X[b])/yb for i in (2,3,4)]
    # sign of Delta along the curve
    g=[sp.sympify(x.replace('^','**'),locals={'s1':s1,'s2':s2,'s3':s3}) for x in B[idx][2][ci]]; D=sp.sympify(dl,locals={'s1':s1,'s2':s2,'s3':s3})
    gf=[sp.lambdify(V,q,'mpmath') for q in g]; Jf=[[sp.lambdify(V,sp.diff(q,z),'mpmath') for z in V] for q in g]; Df=sp.lambdify(V,D,'mpmath')
    p0=mp.matrix(s[1:]); J=mp.matrix([[f(*p0) for f in r] for r in Jf]); U,S,Vt=mp.svd_r(J.T*J); 
    assert S[1]>1e-8 and S[2]<1e-20,(idx,S); t=Vt[2,:].T
    vals=[]
    for h in (mp.mpf(10)**-6,-mp.mpf(10)**-6):
        q=p0+h*t
        for _ in range(6):
            F=mp.matrix([f(*q) for f in gf]+[(t.T*(q-p0))[0]-h]); JJ=mp.matrix([[f(*q) for f in r] for r in Jf]+[list(t)])
            q=q-mp.lu_solve(JJ.T*JJ,JJ.T*F)
        vals.append(Df(*q)/h**2)
    sg=[('+' if x>1e-4 else '-' if x<-1e-4 else '0') for x in vals]
    for w in where:
        if w[0]=='cc':
            i,c,j,c2=w[1:]; Dij=d(i,j); m=(s[c]-s[c2]+Dij)/(2*Dij); P=(X[i]+m*(X[j]-X[i]),Y[i]+m*(Y[j]-Y[i])); eq=[(i,c),(j,c2)]; lab=[None]*5; lab[i]=c; lab[j]=c2
        else:
            i,c,j,k=w[1:]; L=d(j,k); m=(d(i,k)-d(i,j))/(2*L) # move from p_i along p_k-p_j ... to the bisector
            m=(d(i,k)-d(i,j))/(2*L); P=(X[i]-0,Y[i]-0); ux,uy=X[k]-X[j],Y[k]-Y[j]; r=((X[j]+X[k])/2-X[i])*ux+((Y[j]+Y[k])/2-Y[i])*uy; P=(X[i]+r/L*ux,Y[i]+r/L*uy)
            lab=[None]*5; lab[i]=c
            if i in (j,k): lab[j]=lab[k]=c
            else: lab[j]=lab[k]=10
        ds=[(P[0]-X[i])**2+(P[1]-Y[i])**2 for i in range(5)]
        for i in range(5):
            if lab[i] is None: lab[i]=20+i
        lab=norm(tuple(lab),4); val=dict(enumerate(s)); ok=True
        for l,x in zip(lab,ds): 
            if l in val: assert abs(val[l]-x)<mp.mpf(10)**-25,(idx,w,l)
            val[l]=x
        z=sorted(val.values()); n=1+sum(b-a>mp.mpf(10)**-20 for a,b in zip(z,z[1:]))
        if z[0]<mp.mpf(10)**-20: C['P on a base point']+=1; continue
        if len(set(lab)|set(range(4)))!=7: C['pattern not 7']+=1; continue
        if n<7: C[f'only {n} distances']+=1; continue
        C['7 distances, sign '+''.join(sg)]+=1
        out.append((idx,ci,dl,w,lab,''.join(sg),canp(row(col,lab)),[mp.nstr(x,30) for x in z],[(mp.nstr(a,30),mp.nstr(b,30)) for a,b in list(zip(X,Y))+[P]]))
print(C); json.dump(out,open('hidden_sets.json','w'))
k={}
for o in out:
    if '-' in o[5] : k.setdefault((tuple(o[6]),tuple(mp.nstr(mp.mpf(x)/mp.mpf(o[7][0]),15) for x in o[7])),[]).append(o)
print('isolated sets (pattern, ratios):',len(k))
for a,o in list(k.items())[:12]: print(o[0][0],o[0][3],o[0][4],o[0][5],a[1])
