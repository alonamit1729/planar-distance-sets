"""Check c_u(w) for w = c*det(1+YY^T)^(-3/2) on R^{2x2} (beta=1): expect sqrt(2); OT(Haar)=log 2."""
import numpy as np
from scipy import integrate
# normalisation int det^-2 dY, Y rows x,b in R^2 ; use formula det = (1+|x|^2)(1+|b|^2)-(x.b)^2
def det(x1,x2,b1,b2): return (1+x1*x1+x2*x2)*(1+b1*b1+b2*b2)-(x1*b1+x2*b2)**2
def rho_unnorm(b1,b2):
    return integrate.dblquad(lambda x2,x1: det(x1,x2,b1,b2)**-1.5, -np.inf,np.inf,-np.inf,np.inf)[0]
def inner4(b1,b2):
    return integrate.dblquad(lambda x2,x1: det(x1,x2,b1,b2)**-2.0, -np.inf,np.inf,-np.inf,np.inf)[0]
# radial in b by O(2) symmetry
N = integrate.quad(lambda r: 2*np.pi*r*inner4(r,0.0),0,np.inf)[0]
C = integrate.quad(lambda r: 2*np.pi*r*rho_unnorm(r,0.0)**2,0,np.inf)[0]
print("int det^-2 =",N," (2 pi^2 =",2*np.pi**2,")")
print("c_u =",C/N**1.5," sqrt2 =",2**.5, " gaussian:",32/27)
