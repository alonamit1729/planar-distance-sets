comp(f1, f2) = polredbest(polcompositum(f1, f2)[1]);
rootin(f, g) = lift(nfroots(nfinit(f), subst(g, y, x))[1]);
doit(f, dfun, name, cert=0, NB=1) = iferr(proc(f, dfun(f), name, cert, NB), E, print(name, " ERROR ", E));
{
my(f, c3 = [y^3-2, y^3-y-1, y^3-3, y^3+y-1]);
for (i=1, #c3, f = comp(y^2-5, c3[i]);
  doit(f, f -> -(5+rootin(f, y^2-5))/2, Str("Q(zeta5)*", c3[i]), 1));
doit(comp(y^2-5, y^4-y-1), f -> -(5+rootin(f, y^2-5))/2, "Q(zeta5)*(x4-x-1)", 0);
doit(comp(y^2-5, y^4-2), f -> -(5+rootin(f, y^2-5))/2, "Q(zeta5)*(x4-2)", 0);
doit(comp(y^2-5, y^5-y-1), f -> -(5+rootin(f, y^2-5))/2, "Q(zeta5)*(x5-x-1) deg 20", 0);
\\ degree 24: zeta_24 (w=24), zeta_15 (w=30), zeta_16 (w=16), zeta_20 (w=20) with 2^(1/3) or x3-x-1
doit(comp(y^4-4*y^2+1, y^3-y-1), f -> -1, "Q(zeta24)*(x3-x-1) deg 24", 0); 
doit(comp(y^4-y^3-4*y^2+4*y+1, y^3-y-1), f -> -3, "Q(zeta15)*(x3-x-1) deg 24", 0);
doit(comp(y^4-4*y^2+2, y^3-y-1), f -> -1, "Q(zeta16)*(x3-x-1) deg 24", 0);
doit(comp(y^4-5*y^2+5, y^3-y-1), f -> -1, "Q(zeta20)*(x3-x-1) deg 24", 0);
}
