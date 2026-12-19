\\ Investigator C, phase 2: (1) more sextic / mixed-signature fields, (2) exact-formula scan of quartic CM fields
\\ K = Q(sqrt(-(a +- sqrt(a^2-4b))/2)), pol x^4 + a x^2 + b, 1 <= a <= 40, plus biquadratic/cyclotomic.
\\ Euler product truncated at B = 400 (truncation only LOWERS E by < 1%).  Run: gp -q -s 400000000 cK_scan.gp > cK_scan.log
read("cK_core.gp");
{
print("--- sextic and mixed-signature fields (B=2000)");
my(L = [["Q(z7)+: F(sqrt-3)=Q(z21)^?", polcompositum(x^3+x^2-2*x-1, x^2+x+1)[1]],
        ["F49(i)", polcompositum(x^3+x^2-2*x-1, x^2+1)[1]],
        ["F81(i)", polcompositum(x^3-3*x-1, x^2+1)[1]],
        ["F81(sqrt-7)", polcompositum(x^3-3*x-1, x^2+x+2)[1]],
        ["F169(sqrt-3)", polcompositum(x^3-x^2-4*x-1, x^2+x+1)[1]],
        ["F169(i)", polcompositum(x^3-x^2-4*x-1, x^2+1)[1]],
        ["F361(sqrt-3) d=-9747", polcompositum(x^3-x^2-6*x+7, x^2+x+1)[1]],
        ["F148(sqrt-3)", polcompositum(x^3-x^2-3*x+1, x^2+x+1)[1]],
        ["F148(i)", polcompositum(x^3-x^2-3*x+1, x^2+1)[1]],
        ["F229(sqrt-3)", polcompositum(x^3-4*x-1, x^2+x+1)[1]],
        ["split(x^3-2) s=1", polcompositum(x^3-2, x^2+x+1)[1]],
        ["split(x^3-x-1) s=1", polcompositum(x^3-x-1, x^2+x+6)[1]],
        ["split(x^3-3) s=1? ", polcompositum(x^3-3, x^2+x+1)[1]]]);
for (i = 1, #L, iferr(show(L[i][1], polredbest(L[i][2]), 2000), E, print(L[i][1], ": skipped (", E, ")")));
print("--- quartic CM scan, x^4 + a x^2 + b (B=400); fields listed once, sorted by c_K, first 25");
my(seen = Map(), res = List());
for (a = 1, 40, for (b = 1, a^2\4, my(D = a^2 - 4*b); if (D <= 0 || issquare(D), next);
   my(pol = x^4 + a*x^2 + b); if (!polisirreducible(pol), next);
   my(pr = polredabs(pol)); if (mapisdefined(seen, pr), next); mapput(seen, pr, 1);
   iferr(my(v = cKdata(pr, 400)); listput(res, [v[12], v[2], v[3], v[10], v[4], pr]), E, )));
res = vecsort(Vec(res));
print(#res, " distinct quartic CM fields scanned");
for (i = 1, min(25, #res), printf("c_K>=%.4f  dK=%d dF=%d w=%d r=%d  %s\n", res[i][1], res[i][2], res[i][3], res[i][4], res[i][5], res[i][6]));
}
quit
