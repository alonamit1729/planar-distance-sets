"""A search for cheap savings at the first level beyond a split prime: q = 7, classes modulo p^2 * pbar.

The classes are pairs (x mod 49, y mod 7) in Z_7 x Z_7 with norm xy (343 classes).  For a set Y of classes,
mu(Y - Y) is the measure of the norms of the lattice vectors in the classes of Y - Y, the hull of Y is the least
coset of an ideal that contains it, and rho = |Y| / |hull|.  Always mu(Y - Y) <= measure of the hull, so
mu / density <= 1 / rho, with equality for sets whose differences realise every norm of the hull.  A saving would
be a set with mu / density well below 1 / rho.  Simulated annealing minimises mu / density over sets with
rho <= CAP; the proposition of the note at level q suggests the answer 1 / CAP.  This is a search, not a proof.

Run: python3 split_level_49.py      (2 minutes; output split_level_49.log)
"""
import random, math, sys
q=7
def typ(u,v):
    u%=49; v%=7
    if v:
        if u%7: return (u*v)%7-1          # U_c: 0..5
        if u: return 6+((u//7)*v)%7-1     # V_c: 6..11
        return 13                          # W2
    if u%7: return 12                      # W1
    if u: return 13                        # W2
    return 14                              # W3
T=[[typ(u,v) for v in range(7)] for u in range(49)]
def mu(cnt):
    m=sum(1 for c in range(6) if cnt[c])/7
    if cnt[12]: return m+1/7
    m+=sum(1 for c in range(6,12) if cnt[c])/49
    return m+(1/49 if cnt[13] else 1/343)
def hull(Y):
    Y=list(Y); x0,y0=Y[0]
    i=2
    for x,y in Y:
        d=(x-x0)%49
        if d%7: i=0; break
        if d: i=min(i,1)
    j=1 if all(y==y0 for x,y in Y) else 0
    return 7.0**(-i-j)
def ratio_rho(Y,cnt):
    d=len(Y)/343; return mu(cnt)/d, d/hull(Y)
def run(seed,steps=40000,cap=0.7):
    rnd=random.Random(seed)
    allp=[(x,y) for x in range(49) for y in range(7)]
    Y=set(rnd.sample(allp,rnd.randint(10,200)))
    cnt=[0]*15
    for a in Y:
        for b in Y: cnt[T[(a[0]-b[0])%49][(a[1]-b[1])%7]]+=1
    def score(Y,cnt):
        r,rho=ratio_rho(Y,cnt); return r+ (50*(rho-cap) if rho>cap else 0)
    cur=score(Y,cnt); best=(9,None)
    for t in range(steps):
        temp=0.3*(1-t/steps)+0.005
        p=rnd.choice(allp)
        if p in Y:
            if len(Y)<=2: continue
            Y.remove(p); sgn=-1
        else:
            Y.add(p); sgn=1
        delta=[0]*15
        for b in Y:
            if b!=p:
                delta[T[(p[0]-b[0])%49][(p[1]-b[1])%7]]+=2
        delta[14]+=1
        for k in range(15): cnt[k]+=sgn*delta[k]
        new=score(Y,cnt)
        if new<=cur or rnd.random()<math.exp((cur-new)/temp):
            cur=new
            r,rho=ratio_rho(Y,cnt)
            if rho<=cap and r<best[0]: best=(r,(len(Y),rho,mu(cnt)))
        else:
            for k in range(15): cnt[k]-=sgn*delta[k]
            if sgn==1: Y.remove(p)
            else: Y.add(p)
    return best
for cap in (0.7, 0.5, 0.3):
    res = sorted(run(s, cap=cap) for s in range(8))
    r, (size, rho, m) = res[0]
    print(f"rho <= {cap}: least mu/density found in 8 runs: {r:.4f} (1/cap = {1/cap:.4f}), "
          f"for a set of {size} classes with rho = {rho:.4f} and mu = {m:.4f}", flush=True)
