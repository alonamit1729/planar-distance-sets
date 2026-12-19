\\ fields with large w_K. F = compositum of a totally real abelian field and a non-totally-real field; d as given.
comp(f1, f2) = polredbest(polcompositum(f1, f2)[1]);
\\ express a root of g (poly in y) inside Q[y]/f : returns a polynomial in y
rootin(f, g) = lift(nfroots(nfinit(f), g)[1]);
doit(f, dfun, name, cert=0, NB=1) = iferr(proc(f, dfun(f), name, cert, NB), E, print(name, " ERROR ", E));
{
my(f, c3 = [y^3-2, y^3-y-1, y^3-3, y^3+y-1]);
\\ zeta_5: F = Q(sqrt5, cubic), d = -(5+sqrt5)/2, w = 10
for (i=1, #c3, f = comp(y^2-5, c3[i]);
  doit(f, f -> -(5+rootin(f, y^2-5))/2, Str("Q(zeta5)*", c3[i]), 1);
  doit(f, f -> -3, Str("Q(sqrt5,w)*", c3[i]), 0);
  doit(f, f -> -1, Str("Q(sqrt5,i)*", c3[i]), 0));
\\ zeta_12, zeta_8: w = 12, 8
for (i=1, #c3, doit(comp(y^2-3, c3[i]), f -> -1, Str("Q(zeta12)*", c3[i]), 1);
               doit(comp(y^2-2, c3[i]), f -> -1, Str("Q(zeta8)*", c3[i]), 1));
\\ zeta_7 (w=14), zeta_9 (w=18): F of degree 9
for (i=1, 2, doit(comp(y^3+y^2-2*y-1, c3[i]), f -> -7, Str("Q(zeta7)*", c3[i]), 0);
             doit(comp(y^3-3*y+1, c3[i]), f -> -3, Str("Q(zeta9)*", c3[i]), 0));
\\ zeta_5 with quartic (2,1) and quintic (1,2)
doit(comp(y^2-5, y^4-y-1), f -> -(5+rootin(f, y^2-5))/2, "Q(zeta5)*(x4-x-1)", 0);
doit(comp(y^2-5, y^4-2), f -> -(5+rootin(f, y^2-5))/2, "Q(zeta5)*(x4-2)", 0);
doit(comp(y^2-3, y^4-y-1), f -> -1, "Q(zeta12)*(x4-x-1)", 0);
doit(comp(y^2-2, y^4-y-1), f -> -1, "Q(zeta8)*(x4-x-1)", 0);
}
