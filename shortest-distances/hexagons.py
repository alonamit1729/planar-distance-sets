"""Hexagons against discs in the triangular lattice (Section 5.6 of the note).

For the regular hexagons H_k (side k) and the equiangular hexagons H_{k,k+1} (sides alternating k, k+1) the program
counts points n and distinct distances d, and finds the largest lattice disc (centre a lattice point, a triangle
centre or an edge midpoint, any radius) with at most d distances. Distances are counted exactly through an
autocorrelation (FFT in float64, rounded; the counts are small integers). The first hexagon that loses is H_11:
397 points and 129 distances, against 402 points and 129 distances for the disc of squared radius 331/3 about a
triangle centre; the last lines check this pair by brute force.

Also printed: edges of the shortest-distance graph of lattice discs against Harborth's bound h(n).

Run: python3 hexagons.py 30 > hexagons.log   (about 2 minutes)
"""
import numpy as np, math, sys
def norm(a,b): return a*a+a*b+b*b
def dcount(mask):
    # number of distinct nonzero norms among differences, via FFT autocorrelation
    m=mask.astype(np.float64); s=m.shape[0]
    F=np.fft.rfft2(m,(2*s,2*s)); ac=np.fft.irfft2(F*np.conj(F),(2*s,2*s))
    ac=np.rint(ac)
    idx=np.argwhere(ac>0)
    a=idx[:,0]; b=idx[:,1]
    a=np.where(a>=s,a-2*s,a); b=np.where(b>=s,b-2*s,b)
    nu=np.unique(a*a+a*b+b*b)
    return len(nu)-1
def hexagon(k,l=None):
    # equiangular hexagon with sides alternating k,l : points a,b>=0? use cube coords
    if l is None: l=k
    s=k+l+1; M=np.zeros((s+2,s+2),bool)
    for a in range(0,k+l+1):
        for b in range(0,k+l+1):
            # triangle of side k+2l cut? use region: 0<=a<=k+l,0<=b<=k+l, l<=a+b<=k+2l  (sides k,l alternate)
            if l<=a+b<=k+2*l: M[a,b]=True
    return M
def discs(maxR2, centre):
    # centre in thirds: points (3a+ca,3b+cb)/3 ; returns sorted list of (r2*9, cumulative count), mask builder
    ca,cb=centre
    R=int(math.sqrt(maxR2))*2+3
    a,b=np.meshgrid(np.arange(-R,R+1),np.arange(-R,R+1),indexing='ij')
    q=norm(3*a-ca,3*b-cb)
    return q
kmax=int(sys.argv[1])
shapes=[]
for k in range(1,kmax+1):
    shapes.append((f"H{k}",hexagon(k)))
    shapes.append((f"H{k},{k+1}",hexagon(k,k+1)))
# disc table: for each centre, radii -> (n,d)
disc=[]
maxR2=int(1.6*kmax*kmax)+10
for cname,c in (("pt",(0,0)),("tri",(1,1)),("mid",(1.5,0))):
    q=discs(maxR2,c)
    vals=np.unique(q[q<=9*maxR2])
    prev=-1
    for v in vals:
        mask=q<=v
        n=int(mask.sum())
        if n<7: continue
        # crop
        rows=np.any(mask,1); cols=np.any(mask,0)
        mm=mask[np.ix_(rows,cols)]
        s=max(mm.shape); M=np.zeros((s,s),bool); M[:mm.shape[0],:mm.shape[1]]=mm
        disc.append((dcount(M),n,cname,v/9))
disc.sort()
import bisect
best={}  # d -> best n with <= d
cur=(0,None)
bd=[]
for d,n,cn,v in disc:
    if n>cur[0]: cur=(n,(cn,v))
    bd.append((d,cur[0],cur[1]))
def bestdisc(d):
    r=(0,None)
    for dd,n,w in bd:
        if dd<=d: r=(n,w)
        else: break
    return r
print("shape      n      d    n/d   best disc n (<=d)   disc/hex")
for name,M in shapes:
    n=int(M.sum()); s=max(M.shape); 
    d=dcount(M)
    bn,w=bestdisc(d)
    print(f"{name:8s} {n:6d} {d:6d} {n/d:6.3f}  {bn:6d} {str(w):22s} {bn/n:6.3f}")

def brute(P):
    return len({norm(a-c,b-e) for i,(a,b) in enumerate(P) for (c,e) in P[:i]})
H=[(a,b) for a in range(23) for b in range(23) if 11<=a+b<=33]
T=[(a,b) for a in range(-40,40) for b in range(-40,40) if norm(3*a-1,3*b-1)<=993]
print("brute force: H11 has", len(H), "points and", brute(H), "distances; the disc has", len(T), "points and", brute(T), "distances")
print("\nlattice discs of squared radius R2: n, edges e, Harborth h(n), h(n)-e, (h(n)-e)/sqrt(n)")
for R2 in (25,100,400,2500,10000,40000):
    m=int(2*math.sqrt(R2)/math.sqrt(3))+2
    a,b=np.meshgrid(np.arange(-m,m+1),np.arange(-m,m+1),indexing='ij')
    S=(a*a-a*b+b*b<=R2)
    n=int(S.sum())
    e=int((S[1:,:]&S[:-1,:]).sum()+(S[:,1:]&S[:,:-1]).sum()+(S[1:,1:]&S[:-1,:-1]).sum())
    h=math.floor(3*n-math.sqrt(12*n-3))
    print(R2,n,e,h,h-e,round((h-e)/math.sqrt(n),3))
