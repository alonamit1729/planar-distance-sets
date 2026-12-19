"""Sanity checks for the audit R-phase2 (no manuscript code is run).
1. A_{3b/2} = (b+1) A_{2b}  (=> c_u(w0) = sqrt(b+1) and the Grassmannian model satisfies (3.12)).
2. int int k d omega d omega = 1/(b+1) by Monte Carlo on P^1(K).
3. Example R3: U=(1,1)/sqrt2 fixed, Y Gaussian, variance lam^2 along L_U, 1 across (beta=1):
   2s-h(Y) = 2 log lam ; I(X;C) = -log(4 lam^2/(lam^2+1)^2); difference -> 2 log 2.
4. Translation repair in Lemma 3.2: P(c+t x) has t-degree exactly 2 for rank-one x (symbolic).
"""
import numpy as np, sympy as sp
from mpmath import gamma, pi, mpf
A = lambda t,b: pi**b*gamma(t-b)/gamma(t)
for b in (1,2):
    print("beta",b,"A_{3b/2}/A_{2b} =",A(mpf(3*b)/2,b)/A(2*b,b))
rng=np.random.default_rng(0)
for b in (1,2):
    N=400000
    if b==1:
        u=rng.normal(size=(N,2)); v=rng.normal(size=(N,2))
    else:
        u=rng.normal(size=(N,2))+1j*rng.normal(size=(N,2)); v=rng.normal(size=(N,2))+1j*rng.normal(size=(N,2))
    u/=np.linalg.norm(u,axis=1)[:,None]; v/=np.linalg.norm(v,axis=1)[:,None]
    k=np.abs(u[:,0]*v[:,1]-u[:,1]*v[:,0])**(2*b)
    print("beta",b,"E k =",k.mean()," 1/(b+1) =",1/(b+1))
for lam in (10.,1e3,1e6):
    lhs=2*np.log(lam); r2=((lam**2-1)/(lam**2+1))**2; I=-np.log(1-r2)
    print("lam",lam,"2s-h =",lhs,"I =",I,"diff =",lhs-I,"2log2 =",2*np.log(2))
t=sp.symbols('t',real=True); c=sp.Matrix(2,2,sp.symbols('c0:4',real=True))
a1,a2,b1,b2=sp.symbols('a1 a2 b1 b2',real=True); x=sp.Matrix([a1,a2])*sp.Matrix([[b1,b2]])
Z=c+t*x; P=sp.expand((sp.eye(2)+Z*Z.T).det()); p=sp.Poly(P,t)
print("deg_t P(c+t x), x rank one:",p.degree(),"; t^2 coeff - (|x|^2+tr(adj(c)x)^2) =",
      sp.simplify(p.coeff_monomial(t**2)-((a1**2+a2**2)*(b1**2+b2**2)+(c.adjugate()*x).trace()**2)))
