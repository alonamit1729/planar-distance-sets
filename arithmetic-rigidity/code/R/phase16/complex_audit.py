# R phase 16: tests of Theorem 15.2 (N-phase15):  area{(z1-z1')(z2-z2')} >= (6/pi) min(|W|,|W'|), W,W' in C^2.
import numpy as np, sys
rng=np.random.default_rng(162)
pi=np.pi
# (1) Reinhardt down-sets: W={(|z1|,|z2|) in G}, G a down-set.  |W| = 4 pi^2 int_G r1 r2, image = disc of radius
#     max (r1+r1')(r2+r2')  =>  ratio = pi*max^2 / min(vol).   Exact for staircases.
def stair_vol(xs,f):      # G = union of [0,xs[i]] x [0,f[i]] (f decreasing as xs increases)
    v=0; prev=0
    for x,h in zip(xs,f):
        v+= (x*x-prev*prev)/2*(h*h)/2; prev=x
    return 4*pi*pi*v
def stair_max(xs,f,xs2,f2):
    X=np.asarray(xs)[:,None]+np.asarray(xs2)[None,:]; Y=np.asarray(f)[:,None]+np.asarray(f2)[None,:]
    return (X*Y).max()
def ratio(xs,f,xs2,f2,gm=False):
    a=stair_vol(xs,f); b=stair_vol(xs2,f2); m=stair_max(xs,f,xs2,f2)
    return pi*m*m/(np.sqrt(a*b) if gm else min(a,b))
print("target constant 6/pi = %.6f"%(6/pi))
print("(1) named Reinhardt sets (staircase approximations from inside, n steps)")
def profile(fun,n,xmax):
    xs=np.arange(1,n+1)*xmax/n; return xs, np.array([max(fun(x),0) for x in xs])
for n in (10,100,1000,5000):
    xs,f=profile(lambda x:1-x,n,1.0); print("  diamond |z1|+|z2|<=1, n=%d: ratio %.5f"%(n,ratio(xs,f,xs,f)))
xs,f=profile(lambda x:np.sqrt(max(1-x*x,0)),4000,1.0); print("  unit ball: %.5f  (8/pi=%.5f)"%(ratio(xs,f,xs,f),8/pi))
print("  bidisc: %.5f  (16/pi=%.5f)"%(ratio([1.],[1.],[1.],[1.]),16/pi))
for p in (0.5,0.7,1.5,3):
    xs,f=profile(lambda x:(1-x**p)**(1/p),4000,1.0); print("  |z1|^p+|z2|^p<=1, p=%g: %.5f"%(p,ratio(xs,f,xs,f)))
for T in (2,5,20):
    xs,f=profile(lambda x:min(T,1/x),4000,float(T)); print("  {|z1 z2|<=1, |z_i|<=%g}: %.3f"%(T,ratio(xs,f,xs,f)))
for eps in (0.3,0.05):
    print("  near the axes: {|z1|<=1,|z2|<=%g} u {|z1|<=%g,|z2|<=1}: %.3f"%(eps,eps,ratio([eps,1.],[1.,eps],[eps,1.],[1.,eps])))
xs,f=profile(lambda x:1-x,4000,1.0)
for lam in (0.5,0.8,1.25,3): print("  diamond vs %g*diamond: min-ratio %.5f  gm-ratio %.5f"%(lam,ratio(xs,f,lam*xs,lam*f),ratio(xs,f,lam*xs,lam*f,True)))
for a in (1.3,2,5): print("  diamond vs squeezed diamond (|z1|*%g,|z2|/%g): min-ratio %.5f"%(a,a,ratio(xs,f,a*xs,f/a)))
for a in (2,10): print("  squeezed diamond with itself a=%g [invariance]: %.5f"%(a,ratio(a*xs,f/a,a*xs,f/a)))
# product of annuli (Reinhardt, not a down-set): {1<=|z1|<=1+d} x {1<=|z2|<=1+d}; image is the disc of radius (2+2d)^2
for d in (1.0,0.1,0.01):
    vol=(pi*((1+d)**2-1))**2; print("  product of annuli, width %g: ratio %.2f"%(d,pi*(2+2*d)**4/vol))
# (2) optimiser over pairs of staircases (the planar relaxed problem), log-parametrised widths/heights
from scipy.optimize import minimize
def unpack(v,n):
    xs=np.cumsum(np.exp(v[:n])); f=np.cumsum(np.exp(v[n:2*n]))[::-1].copy(); return xs,f
print("(2) optimiser over pairs of staircase down-sets (n steps each)")
for gm in (False,True):
    for n in (2,4,8,16):
        best=1e9
        for t in range(25):
            v0=rng.normal(size=4*n)-np.log(n)
            fobj=lambda v: ratio(*unpack(v[:2*n],n),*unpack(v[2*n:],n),gm)
            r=minimize(fobj,v0,method="Powell",options=dict(maxiter=20000,xtol=1e-8,ftol=1e-12))
            best=min(best,r.fun)
        # staircase with n steps inscribed in the triangle cannot reach 6/pi; report the value
        print("  %s n=%d: smallest ratio found %.5f"%("gm " if gm else "min",n,best)); sys.stdout.flush()
# (3) non-Reinhardt sets, image area by rasterisation.  For product pieces A x B, A' x B' (discs / ellipses)
#     the image is the product set (A-A')(B-B') in C.
def raster_area(sets,R,N=1400):
    # sets: list of (pts1, pts2 generator) -> mark all products z*w ; here we pass explicit point clouds
    grid=np.zeros((N,N),bool); h=2*R/N
    for P,Qb in sets:
        for z in P:
            w=z*Qb
            i=np.floor((w.real+R)/h).astype(int); j=np.floor((w.imag+R)/h).astype(int)
            ok=(i>=0)&(i<N)&(j>=0)&(j<N); grid[i[ok],j[ok]]=True
    return grid.sum()*h*h
def ellipse_pts(a,b,n,theta=0.0,c=0j,fill=True):
    if fill:
        r=np.sqrt(np.linspace(0,1,n))[:,None]; t=np.linspace(0,2*pi,3*n,endpoint=False)[None,:]
        z=(a*r*np.cos(t)+1j*b*r*np.sin(t)).ravel()
    else:
        t=np.linspace(0,2*pi,n,endpoint=False); z=a*np.cos(t)+1j*b*np.sin(t)
    return z*np.exp(1j*theta)+c
print("(3) non-Reinhardt product sets E1 x E2 (ellipses), W=W': image = (2E1)(2E2); raster estimate (slight overcount)")
for (a,b,th) in ((1,1,0),(1,0.5,0),(1,0.2,0),(1,0.2,pi/4),(1,0.05,0)):
    P=ellipse_pts(2,2*b,60); Q=ellipse_pts(2,2*b,500,theta=th)
    ar=raster_area([(P,Q)],4.2)
    vol=(pi*a*b)**2
    print("  semi-axes (1,%g), second rotated by %.2f: area %.3f, |W| %.4f, ratio %.3f"%(b,th,ar,vol,ar/vol))
print("  two bidiscs W = D^2 u (D^2+(c,c)) : pieces of the difference set are discs centred 0,+-c, radius 2")
for c in (1.0,3.0,6.0):
    R=(2+c)**2+0.5
    cl=[(ellipse_pts(2,2,50,c=u),ellipse_pts(2,2,600,c=v)) for u in (0,c,-c) for v in (0,c,-c) if (u==0)==(v==0)]
    ar=raster_area(cl,R,N=1600); vol=(2 if c>=2 else np.nan)*pi*pi
    if c<2:
        # overlapping bidiscs: volume by Monte Carlo
        z=rng.uniform(-1,1+c,size=(2000000,4)); in1=(z[:,0]**2+z[:,1]**2<=1)&(z[:,2]**2+z[:,3]**2<=1)
        in2=((z[:,0]-c)**2+z[:,1]**2<=1)&((z[:,2]-c)**2+z[:,3]**2<=1); vol=(in1|in2).mean()*(2+c)**4
    print("   c=%g: area %.2f, |W| %.3f, ratio %.3f"%(c,ar,vol,ar/vol))
