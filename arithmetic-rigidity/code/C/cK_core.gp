\\ Investigator C, phase 2.  Model-set constant c_K from the Euler-product / class-number formula.
\\ Run:  gp -q cK_formula.gp > cK_formula.log
\\ c_K = 2^(1-r) (2/pi)^(1+a) 2^l (8/pi)^s sqrt(|d_K|/|d_F|) * b/rho_F,
\\ b = sqrt(rho_K * E / pi),  E = prod_{ram}(1-1/Np)^-1 prod_{inert}(1-1/Np^2)^-1   (primes p of F)
\\ r = number of finite primes of F ramified in K; 1+a = CM-type real places of F (incl. the physical one),
\\ l = Lorentzian real places of F, s = complex places of F.
default(realprecision, 30);
resid(bnf) = { my(nf=bnf.nf); 2^nf.r1*(2*Pi)^nf.r2*bnf.no*bnf.reg/(bnf.tu[1]*sqrt(abs(nf.disc))); }
cKdata(pol, B=5000) = {
  my(bK, K, auts, rts, th, c, t, polF, bF, F, fa, relpol, rnf, dfac, r, E, l, a, s, cK, g, cands, ok);
  bK = bnfinit(pol, 1); K = bK.nf; g = poldegree(pol)/2;
  auts = nfgaloisconj(K); rts = polroots(pol); c = 0;
  for (i = 1, #rts, if (abs(imag(rts[i])) > 1e-9,
     for (j = 1, #auts, if (abs(subst(lift(auts[j]), x, rts[i]) - conj(rts[i])) < 1e-9, c = auts[j]; th = rts[i]; break(2)))));
  if (c === 0, error("field not conjugation-stable"));
  cands = [x + c, x*c, (x+1)*subst(c, x, x)+ (x), (x^2+x+1)*0 + (x+2)*(c+2)];
  polF = 0; cands = [Mod(x,pol)+Mod(c,pol), Mod(x,pol)*Mod(c,pol), (Mod(x,pol)+1)*(Mod(c,pol)+1), (Mod(x,pol)^2+Mod(x,pol))*(Mod(c,pol)^2+Mod(c,pol)), Mod(x,pol)^2+Mod(c,pol)^2, Mod(x,pol)^3+Mod(c,pol)^3];
  for (i = 1, #cands, t = minpoly(cands[i]); if (poldegree(t) == g, polF = t; break));
  if (polF === 0, error("no generator for F"));
  if (g == 1, polF = y; bF = bnfinit(y, 1), polF = subst(polredbest(polF), x, y); bF = bnfinit(polF, 1));
  F = bF.nf;
  fa = nffactor(F, pol)[, 1]; relpol = 0;
  for (i = 1, #fa, if (poldegree(fa[i]) == 2, relpol = fa[i]; break));
  rnf = rnfinit(F, relpol);
  dfac = idealfactor(F, rnf.disc[1]); r = #dfac[, 1];
  E = 1.;
  forprime (p = 2, B, my(prs = idealprimedec(F, p));
    for (i = 1, #prs, my(pr = prs[i], dec = rnfidealprimedec(rnf, pr), N = idealnorm(F, pr));
      if (#dec == 1, if (dec[1].e == pr.e, E *= 1/(1 - 1./N^2), E *= 1/(1 - 1./N)))));
  l = K.r1/2; a = F.r1 - 1 - l; s = F.r2;
  cK = 2.^(1-r) * (2/Pi)^(1+a) * 2^l * (8/Pi)^s * sqrt(abs(K.disc)/abs(F.disc)) * sqrt(resid(bK)*E/Pi) / resid(bF);
  [2*g, K.disc, F.disc, r, a, l, s, bK.no, bF.no, bK.tu[1], E, cK];
}
show(name, pol, B=5000) = { my(v = cKdata(pol, B));
  printf("%-22s deg %d dK %-12d dF %-7d r=%d (a,l,s)=(%d,%d,%d) hK=%d hF=%d w=%-2d E=%.5f  c_K=%.4f  ratio=%.3f\n",
    name, v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12], v[12]/0.70451); }
