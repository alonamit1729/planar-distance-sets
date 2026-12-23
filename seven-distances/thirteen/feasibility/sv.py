"""special_values with the parallel case of (iii b1) done symbolically: y = f +- h nv, h^2 = c in Q(s)."""
import inspect
from ext7 import fo,fd,ff
from itertools import combinations
src=inspect.getsource(fo.special_values)
old=src[src.index("                assert d != 0, \"case (iii b1)"):src.index("                polys.append(_numerator(d))\n                for rho, sig")]
new='''                if d == 0:
                    e = (v[0] - u[0], v[1] - u[1])
                    a0, b0, c0 = bis[ab]
                    t = (c0 - a0 * u[0] - b0 * u[1]) / (a0 * e[0] + b0 * e[1])
                    f = (u[0] + t * e[0], u[1] + t * e[1])
                    nv = normal(K, e)
                    for rho in vals:
                        IR.add((f, nv, (rho - K.d2(f, u)) / K.dot(nv, nv)))
                    continue
'''
assert old in src
src=src.replace(old,new).replace("    ys = [fd._locate","    IR = set()\n    ys = [fd._locate",1).replace("    generic = []\n","    generic = []\n    irr_polys(K, IR, old, vals, b, polys)\n",1)
STAT={}
def irr_polys(K,IR,old,vals,b,polys):
    gen=0
    for f,nv,c in IR:
        if c==0: continue
        polys.append(ff._numerator(c)); new=set()
        for p in K.points:
            w=(f[0]-p[0],f[1]-p[1]); a,bb=K.dot(w,w)+c*K.dot(nv,nv),2*K.dot(nv,w)
            if not(bb==0 and a in old): new.add((a,bb))
        if len(new)<=b: gen+=1; continue
        N=lambda x,y: ff._numerator((x[0]-y[0])**2-c*(x[1]-y[1])**2)
        g=None; ov=[(v,v-v) for v in vals]
        for grp in combinations(sorted(new,key=str),b+1):
            q=None
            for x,y in list(combinations(grp,2))+[(x,o) for x in grp for o in ov]:
                e=N(x,y)
                if e is None: q=None; break
                q=e if q is None else q*e
            if q is None: continue
            g=q if g is None else g.gcd(q)
            if g.degree()==0: break
        polys.append(g)
    STAT['irr']=len(IR); STAT['irrgen']=gen
ns=dict(fo.__dict__); ns['irr_polys']=irr_polys; exec(src,ns); fo.special_values=ns['special_values']
