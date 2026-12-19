# R phase 16: non-Reinhardt, non-product, disconnected W = D^2 u (D^2 + (c,c)) in C^2, W = W'.
# W - W = union over (u,v) in {(0,0),(c,c),(-c,-c)} of D(u,2) x D(v,2);  image = union of product sets D(u,2)*D(v,2).
# Raster estimate of the area (pixel overcount at the boundary, a few per cent at most).
import numpy as np
pi=np.pi
def disc(c,n):
    r=2*np.sqrt((np.arange(n)+0.5)/n)[:,None]; t=np.linspace(0,2*pi,4*n,endpoint=False)[None,:]
    return (r*np.exp(1j*t)).ravel()+c
for c in (2.0,3.0,6.0,20.0):
    R=(2+c)**2+0.5; N=1500; h=2*R/N; grid=np.zeros((N,N),bool)
    for u in (0,c,-c):
        P=disc(u,40); Q=disc(u,160)          # centres (u,u)
        for z in P:
            w=z*Q; i=np.floor((w.real+R)/h).astype(int); j=np.floor((w.imag+R)/h).astype(int)
            ok=(i>=0)&(i<N)&(j>=0)&(j<N); grid[i[ok],j[ok]]=True
    ar=grid.sum()*h*h; vol=2*pi*pi
    print("c=%g: image area ~ %.1f, |W| = %.3f, ratio ~ %.2f   (6/pi = 1.91)"%(c,ar,vol,ar/vol))
