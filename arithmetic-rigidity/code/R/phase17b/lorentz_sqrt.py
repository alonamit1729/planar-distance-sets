"""Exploratory only (item 4 of the phase 17 report): the geometric-mean two-set form at a
Lorentzian place.  X, Y unions of unit cells of an n x n grid in R^2, N(x,y) = xy.
N(X-Y) is a union of intervals (product of two intervals of length 2), measured exactly.
Search for small Leb(N(X-Y)) / sqrt(|X||Y|) and Leb/min(|X|,|Y|).  Anisotropic scalings
(x,y)->(lx,y/l) preserve the ratio, so a fixed grid is not a restriction of shape scale."""
import random, itertools, math
random.seed(5)
def prodint(a, b):   # [a,a+2] * [b,b+2]
    c = [a*b, a*(b+2), (a+2)*b, (a+2)*(b+2)]
    return (min(c), max(c))
def meas(X, Y):
    ds = set((x[0]-y[0], x[1]-y[1]) for x in X for y in Y)
    iv = sorted(prodint(d[0]-1, d[1]-1) for d in ds)
    tot = 0; cur_l, cur_r = iv[0]
    for l, r in iv[1:]:
        if l > cur_r: tot += cur_r-cur_l; cur_l, cur_r = l, r
        else: cur_r = max(cur_r, r)
    return tot + cur_r - cur_l
def search(n, starts, steps, same=False):
    cells = [(i, j) for i in range(n) for j in range(n)]
    best = (9, None)
    for s in range(starts):
        X = set(random.sample(cells, random.randint(1, len(cells))))
        Y = X if same else set(random.sample(cells, random.randint(1, len(cells))))
        f = lambda: meas(X, Y)/math.sqrt(len(X)*len(Y))
        cur = f()
        for it in range(steps):
            Z = X if (same or random.random() < .5) else Y
            c = random.choice(cells)
            if c in Z and len(Z) == 1: continue
            Z ^= {c}
            v = f()
            if v <= cur: cur = v
            else: Z ^= {c}
        if cur < best[0]: best = (cur, (sorted(X), sorted(Y)))
    return best
for n in (3, 4, 5, 6):
    b = search(n, 30, 1500)
    print("n=%d two sets: min Leb/sqrt(|X||Y|) found = %.4f  |X|=%d |Y|=%d  (Leb/min = %.4f)" %
          (n, b[0], len(b[1][0]), len(b[1][1]), b[0]*math.sqrt(len(b[1][0])*len(b[1][1]))/min(len(b[1][0]), len(b[1][1]))))
    if n <= 4: print("    X =", b[1][0], "\n    Y =", b[1][1])
    b = search(n, 20, 1000, same=True)
    print("n=%d one set : min Leb/|X| found = %.4f  |X|=%d" % (n, b[0], len(b[1][0])))
