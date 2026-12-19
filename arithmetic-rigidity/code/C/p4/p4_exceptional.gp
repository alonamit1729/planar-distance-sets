\\ Phase 4, Theorem C (comparison): the exceptional fields (those with many roots of unity), certified.
\\ Run: gp -q p4_exceptional.gp > p4_exceptional.log
\\ Prints a rigorous LOWER bound for c_K (Euler product over inert primes truncated at p <= 20000; every factor is > 1;
\\ class numbers and regulators certified by bnfcertify), and checks the identity  c_K^2 = lb2 * Einert.
read("p4_core.gp");
realsub(n) = { my(v = polsubcyclo(n, eulerphi(n)/2, y)); if (type(v) != "t_VEC", v = [v]);
  for (i = 1, #v, if (polsturm(v[i]) == poldegree(v[i]), return(v[i]))); error("no real subfield"); }
row(name, polF, alpha) = { my(v = cmdata(polF, alpha, 20000, 1));
  printf("%-10s g=%d dF=%-6d Ndisc=%-4d r=%d hK=%d hF=%d w=%-2d Q=%d  T'=%.4f  c_K >= %.5f  c_K^2 >= %.5f  [check c_K^2/(lb2*Einert) = %.12f]\n",
    name, v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[12], sqrt(v[11]), v[11], v[11]/(v[13]*v[10])); }
{
row("Q(sqrt-3)", y, 3);
row("Q(i)", y, 1);
row("Q(sqrt-7)", y, 7);
row("Q(zeta8)", y^2-2, 1);
row("Q(zeta5)", y^2-y-1, (y+2)*1);          \\ zeta5: Q(sqrt5)(sqrt(-(5+sqrt5)/2)); alpha = y+2 with y=(1+sqrt5)/2 : (5+sqrt5)/2 = y+2
row("Q(zeta12)", y^2-3, 1);
row("Q(zeta7)", y^3+y^2-2*y-1, 7);           \\ Q(zeta7) = F(sqrt-7)
row("Q(zeta9)", y^3-3*y+1, 3);               \\ Q(zeta9) = F(sqrt-3)
row("Q(zeta15)", realsub(15), 3);    \\ F = Q(zeta15)^+, K = F(sqrt-3)
row("Q(zeta16)", realsub(16), 1);
row("Q(zeta20)", realsub(20), 1);
row("Q(zeta24)", realsub(24), 1);
row("Q(zeta11)", realsub(11), 11);
}
quit
