\\ Phase 4, numerical audit of the inequalities used in Theorem C (not part of the proof; the proof is by hand).
\\ Run: gp -q p4_scan.gp > p4_scan.log     (about 5 minutes)
\\ For many CM fields K = F(sqrt(-alpha)) of degree 4 and 6 checks
\\   (G)  h^- >= 2^(r-1)                       (Chevalley's ambiguous class number formula)
\\   (T)  T' = 4^(1-r) h^- sqrt(N disc) E_ram >= min(4, 2*1.299^r) >= 2.598
\\   (I)  c_K^2 = lb2 * E_inert,  lb2 = T'/(Q w) (8/pi)^g/pi sqrt(d_F)/rho_F     (identity, checked to 1e-9)
\\   (L)  rho_F <= (e log d_F/(2(g-1)))^(g-1)  (Louboutin), and for g=2: rho_F <= (log d_F + 0.0462)/2
\\ and records the smallest c_K met (Euler product truncated at 300: lower bounds).
read("p4_core.gp");
seen = Map(); cnt = [0,0,0]; viol = 0; best = [10^9, 10^9, 10^9]; bestf = [0,0,0]; minT = 10^9; maxL = 0; maxL2 = -10; nerr = 0;
dotest(polF, alpha) = { my(v, key, g);
   iferr(v = cmdata(polF, alpha, 300, 0), E, nerr++; return(0));
   g = v[1]; key = [v[2]^2*v[3], v[5], v[7], round(v[11]*10^6)]; if (mapisdefined(seen, key), return(0)); mapput(seen, key, 1);
   cnt[g]++;
   if (v[5]/v[6] < 2^(v[4]-1), viol++; print("VIOLATION (G): ", polF, " ", alpha, " ", v));
   if (v[12] < min(4, 2*1.2990381^v[4]) - 1e-9, viol++; print("VIOLATION (T): ", polF, " ", alpha, " ", v));
   if (abs(v[11]/(v[13]*v[10]) - 1) > 1e-9, viol++; print("VIOLATION (I): ", polF, " ", alpha, " ", v));
   minT = min(minT, v[12]);
   if (v[11] < best[g], best[g] = v[11]; bestf[g] = [polF, alpha, v]);
   1; }
{
\\ quartic: real quadratic F with d <= 400, alpha = m (m <= 40 squarefree) and alpha = totally positive a + b*theta of small size
forstep (d = 5, 400, 1, if (!isfundamental(d), next);
  my(polF = if (d%4 == 1, y^2 - y - (d-1)/4, y^2 - d/4), bF = bnfinit(polF), rho = resid(bF));
  maxL2 = max(maxL2, rho - (log(d) + 0.0462)/2); maxL = max(maxL, rho/(exp(1)*log(d)/2));
  for (m = 1, 40, if (issquarefree(m), dotest(polF, m)));
  if (d <= 150, for (a = 1, 12, for (b = -6, 6, if (b == 0, next); my(al = a + b*y, rt = polroots(polF));
     if (real(subst(al, y, rt[1])) > 0 && real(subst(al, y, rt[2])) > 0, dotest(polF, al))))));
\\ sextic: all totally real cubic fields with d_F <= 3000 (nflist, complete lists), alpha = m <= 30 and small totally positive elements
my(cub = concat(nflist("C3", [1, 3000]), nflist("S3", [1, 3000], 0)));
print("totally real cubic fields with d_F <= 3000: ", #cub);
for (i = 1, #cub, my(polF = subst(polredbest(cub[i]), x, y), bF = bnfinit(polF), rho = resid(bF), d = abs(bF.nf.disc), rt = polroots(polF));
  maxL = max(maxL, rho/(exp(1)*log(d)/4)^2);
  for (m = 1, 30, if (issquarefree(m), dotest(polF, m)));
  if (d <= 1000, for (a = 1, 6, for (b = -3, 3, for (c = -2, 2, if (b == 0 && c == 0, next); my(al = a + b*y + c*y^2, ok = 1);
     for (j = 1, 3, if (real(subst(al, y, rt[j])) <= 0, ok = 0)); if (ok, dotest(polF, al)))))));
print("fields tested: quartic ", cnt[2], ", sextic ", cnt[3], ";  violations: ", viol, ";  inputs skipped (not a CM field / error): ", nerr);
printf("min T' = %.5f   max rho_F/Louboutin bound = %.4f   max (L(1,chi_d) - (log d + 0.0462)/2) over d <= 400: %.4f\n", minT, maxL, maxL2);
for (g = 2, 3, my(v = bestf[g][3]); printf("smallest c_K, g=%d: c_K >= %.4f  F: %Ps  alpha = %Ps  [dF=%d Ndisc=%d r=%d hK=%d hF=%d w=%d Q=%d]\n", g, sqrt(v[11]), bestf[g][1], bestf[g][2], v[2], v[3], v[4], v[5], v[6], v[7], v[8]));
}
quit
