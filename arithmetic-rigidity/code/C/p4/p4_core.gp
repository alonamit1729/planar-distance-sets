\\ Investigator C, phase 4.  Shared functions.  K = F(sqrt(-alpha)) CM, F = Q[y]/(polF) totally real.
default(realprecision, 38);
resid(bnf) = { my(nf=bnf.nf); 2^nf.r1*(2*Pi)^nf.r2*bnf.no*bnf.reg/(bnf.tu[1]*sqrt(abs(nf.disc))); }
\\ returns [g, dF, NrelDisc, r, hK, hF, w, Q, Eram, Einert(truncated at primes p<=B: a LOWER bound), cK2 (lower bound, from the same truncation), Tprime, lowerbound2]
\\ cert=1: bnfcertify both fields.
cmdata(polF, alpha, B=2000, cert=0) = {
  my(bF, F, rel, rnf, polK, bK, g, dF, ND, fa, r, w, Q, Eram, Einert, rhoF, rhoK, cK2, hm, Tp, lb2);
  bF = bnfinit(polF, 1); F = bF.nf; g = poldegree(polF);
  if (F.r1 != g, error("F not totally real"));
  rel = x^2 + Mod(alpha, polF);
  rnf = rnfinit(F, rel); polK = rnf.polabs;
  if (#polroots(polK) != 2*g || polsturm(polK) != 0, error("K not totally imaginary"));
  bK = bnfinit(polK, 1);
  if (cert, if (!bnfcertify(bF) || !bnfcertify(bK), error("certify failed")));
  dF = abs(F.disc); ND = idealnorm(F, rnf.disc[1]);
  if (abs(bK.nf.disc) != dF^2*ND, error("disc relation"));
  fa = idealfactor(F, rnf.disc[1]); r = #fa[,1];
  w = bK.tu[1]; rhoF = resid(bF); rhoK = resid(bK);
  Q = round(2^(g-1)*bF.reg/bK.reg);
  if (abs(2^(g-1)*bF.reg/bK.reg - Q) > 1e-9 || (Q != 1 && Q != 2), error("unit index"));
  Eram = prod(i = 1, r, 1/(1 - 1./idealnorm(F, fa[i,1])));
  Einert = 1.;
  forprime (p = 2, B, my(prs = idealprimedec(F, p));
    for (i = 1, #prs, my(pr = prs[i], dec = rnfidealprimedec(rnf, pr));
      if (#dec == 1 && dec[1].e == pr.e, Einert *= 1/(1 - 1./idealnorm(F, pr)^2))));
  hm = bK.no/bF.no;
  cK2 = 4.^(1-r) * (2/Pi)^(2*g) * dF*ND * (rhoK/rhoF)*Eram*Einert/(Pi*rhoF);
  Tp = 4.^(1-r)*hm*sqrt(ND)*Eram;
  lb2 = Tp/(Q*w) * (8/Pi)^g/Pi * sqrt(dF)/rhoF;
  [g, dF, ND, r, bK.no, bF.no, w, Q, Eram, Einert, cK2, Tp, lb2];
}
