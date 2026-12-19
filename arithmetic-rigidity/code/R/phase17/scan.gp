\\ scan: all complex cubic fields from small polynomials, and quartic (2,1), with several d; report smallest ratios
{
my(seen = Map(), res = List(), f, D, ds, v);
for (a=-2, 2, for (b=-4, 4, for (c=-4, 4,
  f = y^3 + a*y^2 + b*y + c; if (!polisirreducible(f) || poldisc(f) > 0, next);
  f = polredabs(f); if (mapisdefined(seen, f), next); mapput(seen, f, 1);
  D = nfdisc(f); ds = Set([-1, -2, -3, -7, -11, -15, coredisc(D), -y^2-1, -y^2-y-1]);
  for (i=1, #ds, iferr(v = proc(f, ds[i], Str(f, " ; ", ds[i]), 0, 3); listput(res, concat(v, [Str(f, " ; ", ds[i])])), E, print("ERR ", f, " ", ds[i], " ", E))))));
for (a=-2, 2, for (b=-3, 3, for (c=-3, 3, for (dd=-2, 2,
  f = y^4 + a*y^3 + b*y^2 + c*y + dd; if (!polisirreducible(f) || polsturm(f) != 2, next);
  f = polredabs(f); if (mapisdefined(seen, f), next); mapput(seen, f, 1);
  ds = [-1, -3, -2, -7];
  for (i=1, #ds, iferr(v = proc(f, ds[i], Str(f, " ; ", ds[i]), 0, 2); listput(res, concat(v, [Str(f, " ; ", ds[i])])), E, print("ERR ", f, " ", ds[i], " ", E)))))));
print("SUMMARY n=", #res);
print("min covol ratio: ", vecsort(Vec(res), 5)[1..5]);
print("min Phi: ", vecmin(apply(t->t[6], Vec(res))));
print("min (2.3) ratio: ", vecsort(Vec(res), 7)[1..3]);
print("min Psi ratio: ", vecsort(Vec(res), 8)[1..2]);
print("min kap2/b16.2: ", vecsort(Vec(res), 9)[1..5]);
}
