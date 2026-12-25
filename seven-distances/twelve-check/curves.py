"""Plane projections of the solution curves of the flexible seven-point patterns, with Macaulay2.
Usage: python3 curves.py FAM.txt OUT.txt [jobs]    lines of FAM.txt: index pattern
For every irreducible component (over Q) of the solutions with distinct nonzero squared distances, x_0 = 1, one block:
  comp INDEX PATTERN DIM T      T = colour of a coordinate that is not constant on the component (-1 if DIM = 0)
  poly I  c a b  c a b ...      relation sum c x_T^a x_I^b = 0 for every other colour I
"""
import sys, subprocess, re
from multiprocessing import Pool
import solve
solve.NW = 1
def job(a):
    i, line = a; pat = [int(c) for c in line]; k = max(pat)+1
    kk, nw, eqs = solve.equations(pat, 7)
    names = ["x_%d" % t for t in range(1, k)]
    minors = [p for p in eqs[:-1]]
    sh = lambda p: solve.show({m[:k-1]: c for m, c in p.items()}, names)
    facs = names+["%s-1" % n for n in names]+["%s-%s" % (names[u], names[v]) for u in range(k-1) for v in range(u)]
    src = "R=QQ[x_1..x_%d];\nI=ideal(%s);\n" % (k-1, ",".join(map(sh, minors)))
    src += "scan({%s},f->(I=saturate(I,f)));\n" % ",".join(facs)
    src += """L=decompose I;
scan(L,J->(d:=dim J;
 t:=-1; if d==1 then t=position(gens R,v->eliminate(delete(v,gens R),J)==0);
 << "comp %d %s " << d << " " << (if d==0 then -1 else t+1) << endl;
 scan(#gens R,j->if j!=t then (E:=eliminate(select(gens R,v->index v!=j and index v!=t),J);
   g:=flatten entries gens E; g=select(g,h->h!=0); g=sort(g,h->(degree h)#0); if #g=!=1 then << "MANY " << #g << endl;
   f:=g#0; f=f*lcm(apply(flatten entries last coefficients f,c->denominator lift(c,QQ)));
   << "poly " << j+1; scan(terms f,m->(e:=(exponents m)#0; << "  " << lift(leadCoefficient m,ZZ) << " " << (if t==-1 then 0 else e#t) << " " << e#j)); << endl))));
""" % (i, line)
    r = subprocess.run(["M2", "--script", "/dev/stdin"], input=src, capture_output=True, text=True)
    if r.returncode or "comp" not in r.stdout: return "ERROR %d %s\n%s" % (i, r.stdout[-500:], r.stderr[-800:])
    return r.stdout
if __name__ == "__main__":
    L = [l.split() for l in open(sys.argv[1])]
    with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 4) as p, open(sys.argv[2], "w") as f:
        for s in p.imap(job, [(int(a), b) for a, b in L]): f.write(s); f.flush()
