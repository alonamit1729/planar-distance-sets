#!/usr/bin/env python3
"""R phase 8, test 3: Lemma R_CM (4.3)-(4.4) in K=Q(zeta_12): sifted exponential sum over O_K in a polydisc
against the prediction V_Q J(eta,Y)/covol(O) (q=1 major arc), J = product of two Bessel factors.
Q = the 4 primes of F=Q(sqrt3) above 13 and 37 (all split in K): rho_Q(y)=1 iff gcd(N_{F/Q}(N_{K/F} y), 13*37)=1.
Pairing <eta,y> = sum_j 2 Re(eta_j conj(sigma_j y)); covol(O_K) = sqrt(144)/4 = 3."""
import numpy as np, math, sys
from scipy.special import j1
R1=float(sys.argv[1]); R2=float(sys.argv[2])
z1=np.exp(1j*math.pi/6)**np.arange(4); z2=np.exp(5j*math.pi/6)**np.arange(4)
B=int(max(R1,R2))+2; r=np.arange(-B,B+1)
A=np.array(np.meshgrid(r,r,r,r,indexing='ij')).reshape(4,-1).T
w1=A@z1; w2=A@z2; keep=(np.abs(w1)<=R1)&(np.abs(w2)<=R2); A=A[keep]; w1=w1[keep]; w2=w2[keep]
a0,a1,a2,a3=A.T; p=a0*a0+a1*a1+a2*a2+a3*a3+a0*a2+a1*a3; q=a0*a1+a1*a2+a2*a3; nn=p*p-3*q*q
rho=((nn%13)!=0)&((nn%37)!=0)
V=(1-1/13)**4*(1-1/37)**4; vol=math.pi**2*R1**2*R2**2
print(f"radii {R1},{R2}: lattice points {len(A)} (vol/covol {vol/3:.0f}); sifted {rho.sum()} = {rho.sum()/len(A):.4f} of all; V_Q = {V:.4f}")
def J(e,R): 
    return math.pi*R*R if e==0 else R*j1(4*math.pi*abs(e)*R)/(2*abs(e))
print("  eta1*R1  eta2*R2 | sifted sum / (V_Q vol/covol) | predicted J/vol | unsifted sum/(vol/covol)")
for t1,t2 in [(0,0),(0.05,0.05),(0.3,0),(0,0.3),(0.3,0.3),(1.5,0),(0,1.5),(1.5,0.05),(0.05,1.5),(1.5,1.5),(5,0),(0,5),(5,5)]:
    e1=t1/R1*np.exp(0.7j); e2=t2/R2*np.exp(2.1j)
    ph=np.exp(2j*math.pi*(2*(e1*np.conj(w1)).real+2*(e2*np.conj(w2)).real))
    s=(ph*rho).sum().real; s0=ph.sum().real
    print(f"  {t1:6.2f}  {t2:6.2f}  | {s/(V*vol/3):+.4f} | {J(abs(e1),R1)*J(abs(e2),R2)/vol:+.4f} | {s0/(vol/3):+.4f}")
