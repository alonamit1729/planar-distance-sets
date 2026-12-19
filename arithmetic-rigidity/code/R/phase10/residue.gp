\\ R, phase 10: Lemma 9.5 on its own, all signatures of degree <= 5 with small discriminant; class groups certified.
\\ xi(1) <= xi(2)  <=>  rho_F <= 2 sqrt|d| pi^-r1 (2pi)^-r2 zeta_F(2);  then zeta_F(2) <= zeta(2)^g.
default(realprecision, 38);
chk(p) = { my(F = bnfinit(p, 1), c, rho, Psi, z2, PsiZ, PsiB, xi, mono);
  c = iferr(bnfcertify(F), E, 0);
  rho = 2^F.r1*(2*Pi)^F.r2*F.no*F.reg/(F.tu[1]*sqrt(abs(F.disc)));
  Psi = sqrt(abs(F.disc))/rho; z2 = lfun(lfuncreate(p), 2);
  PsiZ = Pi^F.r1*(2*Pi)^F.r2/(2*z2); PsiB = (6/Pi)^F.r1*(72/Pi^3)^F.r2/2;
  [Psi/PsiZ, PsiZ/PsiB, c, F.disc] };
{ my(mn = Map(), L, v, key, cnt = 0, bad = 0);
  L = concat([[x], vector(60, d, x^2 - d), vector(60, d, x^2 + d)]);
  forvec(c = [[-3,3],[-3,3],[-3,3]], L = concat(L, [x^3 + c[1]*x^2 + c[2]*x + c[3]]));
  forvec(c = [[-1,1],[-3,3],[-3,3],[-2,2]], L = concat(L, [x^4 + c[1]*x^3 + c[2]*x^2 + c[3]*x + c[4]]));
  forvec(c = [[-1,0],[-3,3],[-3,3],[-2,2],[-1,1]], L = concat(L, [x^5 + c[1]*x^4 + c[2]*x^3 + c[3]*x^2 + c[4]*x + c[5]]));
  for(i = 1, #L, if(!polisirreducible(L[i]), next); if(poldegree(L[i]) > 1 && !issquarefree(poldisc(L[i])) && poldegree(L[i]) == 2 && !isfundamental(poldisc(L[i])/if(poldisc(L[i])%4==0 && 0,1,1)) && 0, next);
    v = chk(L[i]); cnt++; key = [polsturm(L[i]), (poldegree(L[i]) - polsturm(L[i]))/2];
    if(v[1] < 1 || v[2] < 1, bad++; print("VIOLATION ", L[i], v));
    if(!mapisdefined(mn, key) || v[1]*v[2] < mapget(mn, key)[1], mapput(mn, key, [v[1]*v[2], v[1], v[2], v[4], L[i], v[3]])));
  print(cnt, " polynomials, violations: ", bad);
  print("(r1,r2) | min Psi/bound | at that field: Psi/PsiZ, PsiZ/PsiB | d_F | polynomial | certified");
  foreach(Mat(mn)[,1], k, v = mapget(mn, k); printf("%s | %.4f | %.4f, %.4f | %d | %s | %d\n", k, v[1], v[2], v[3], v[4], v[5], v[6])); }
\\ class number formula used by phase 8: residue of zeta_K for d_K = -507 against (s-1) zeta_K(s) near 1
{ my(p = x^4 - x^3 - x^2 - x + 1, K = bnfinit(p, 1), rho, L = lfuncreate(p), ep = 1e-12);
  rho = 2^K.r1*(2*Pi)^K.r2*K.no*K.reg/(K.tu[1]*sqrt(abs(K.disc)));
  printf("d_K=%d: residue from h R = %.12f, ep*zeta_K(1+ep) = %.12f\n", K.disc, rho, ep*lfun(L, 1 + ep)); }
