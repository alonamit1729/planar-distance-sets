# D*sqrt(log 2n)/n for discs in Z[i] and Z[omega]; finite-n behaviour of the hypothesis D <= n/sqrt(L).
import numpy as np, math
def run(form, X):
    # distances^2 of disc radius R: all represented values <= 4R^2 = X ; n = #points with form <= X/4
    m = int(math.isqrt(X))+2
    rep = np.zeros(X+1, dtype=bool); n = 0
    for x in range(-2*m, 2*m+1):
        y = np.arange(-2*m, 2*m+1)
        v = form(x, y); v = v[(v>=0)&(v<=X)]
        rep[v] = True
        n += int(np.count_nonzero(v <= X//4))
    D = int(rep[1:].sum()); L = math.log(2*n)
    return n, D, D*math.sqrt(L)/n
for name, form in (("Z[i]", lambda x,y: x*x+y*y), ("Z[w]", lambda x,y: x*x+x*y+y*y)):
    for X in (10**3,10**4,10**5,10**6,10**7):
        print(name, "X=%d n=%d D=%d  D*sqrt(L)/n=%.4f" % ((X,)+run(form,X)))
