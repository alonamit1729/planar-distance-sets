# Sanity test of the Lorentzian two-set inequality with constant 1:
#   Leb{(x-x')(y-y')} >= min(|W|,|W'|)  for W, W' finite unions of rectangles (exact interval arithmetic on unions).
import random, itertools
def union_len(iv):
    iv=sorted(iv); tot=0; cur=None
    for a,b in iv:
        if cur is None: cur=[a,b]
        elif a<=cur[1]: cur[1]=max(cur[1],b)
        else: tot+=cur[1]-cur[0]; cur=[a,b]
    if cur: tot+=cur[1]-cur[0]
    return tot
def area(rects):   # rectangles on a common grid, disjoint by construction
    return sum((b-a)*(d-c) for a,b,c,d in rects)
def image(R1,R2):
    iv=[]
    for a,b,c,d in R1:
        for a2,b2,c2,d2 in R2:
            xs=(a-b2,b-a2); ys=(c-d2,d-c2)
            # product of two intervals (connected set) = interval between min and max of corner products,
            pr=[x*y for x in xs for y in ys]
            lo,hi=min(pr),max(pr)
            if xs[0]<0<xs[1] or ys[0]<0<ys[1]: lo=min(lo,0); hi=max(hi,0)
            iv.append((lo,hi))
    return union_len(iv)
def randset(n,m):
    xs=sorted(random.uniform(0,3) for _ in range(n+1)); ys=sorted(random.uniform(0,3) for _ in range(n+1))
    cells=random.sample([(i,j) for i in range(n) for j in range(n)],m)
    return [(xs[i],xs[i+1],ys[j],ys[j+1]) for i,j in cells]
random.seed(7); worst=9
for trial in range(200000):
    n=random.randint(1,5)
    W=randset(n,random.randint(1,n*n)); n2=random.randint(1,5); W2=randset(n2,random.randint(1,n2*n2))
    if random.random()<0.3: W2=W
    r=image(W,W2)/min(area(W),area(W2))
    if r<worst: worst=r; print(trial,'ratio',r,flush=True)
print('worst ratio',worst,'(claim: >= 1; staircase approximations of the diamond approach 1)')
