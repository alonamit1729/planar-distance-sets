import json,sympy as sp
from itertools import product
D=json.load(open('famsol.json')); x=sp.symbols('x1:6')
for i,j in (('567',0),('502',0),('4516',0),('4408',1)):
    B=[sp.sympify(b.replace('^','**'),locals={str(a):a for a in x}) for b in D[i][j][1]]
    g=[b for b in B if b.free_symbols<={x[3],x[4]}][0]
    f=sp.Poly(g,x[3],x[4]); pts=[]
    for den in range(1,13):
        for num in range(-40,41):
            if sp.gcd(num,den)!=1: continue
            q=sp.Rational(num,den); u=sp.Poly(g.subs(x[4],q),x[3])
            for r in u.ground_roots(): 
                smooth=any(sp.diff(g,v).subs({x[3]:r,x[4]:q})!=0 for v in (x[3],x[4]))
                pts.append((str(r),str(q),smooth))
    print(i,j,sp.factor_list(g)[1][0][1],len(pts),[p for p in pts if p[2]][:12])
