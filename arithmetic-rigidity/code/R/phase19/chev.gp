\\ Phase 19 referee: Chevalley's formula (Ch), Lemma reg, Lemma chev, Prop 23, Lemma residue, Thm kappa
\\ usage: gp -q chev.gp < /dev/null
default(realprecision, 38);
PB = 3000;   \\ bound for the Euler product over inert primes (truncation: E is under-estimated)
B0(e,s) = my(b=asinh(2^(-1-e/(2*s)))); (1/Pi)*(24/Pi^2)^e*(1296*b^2/Pi^4)^s;
res(bnf) = my(nf=bnf.nf); 2^nf.r1*(2*Pi)^nf.r2*bnf.no*bnf.reg/(bnf.tu[1]*sqrt(abs(nf.disc)));
\\ returns 0 if skipped, else a vector of data
one(Fpol, dpol, certify=0) = {
  my(bF, nF, d, rts, e=0, l=0, s, k, rnf, pa, bK, nK, r, Nd, fa, th, rel, tau, cyc, gens, n, T, amb, G, cnt, idx, t,
     chevrhs, okch, iota, Mn, tv, v, oklem, E, w, rhoF, rhoK, m2, kap2, bnd, pt, Kb, odd, Lf, A, gram, reg1, m2cnf, rhs23, PsiF, resb, zF, xiok, c0, kb, u, q, pr, dec, mp, dm);
  bF = bnfinit(Fpol, 1); nF = bF.nf; d = Mod(dpol, Fpol);
  if (#nfroots(nF, x^2 - d) > 0, return(0));
  rts = nF.roots; for (i = 1, nF.r1, if (real(subst(dpol, y, rts[i])) < 0, e++, l++));
  s = nF.r2; k = l + s; if (e == 0 || k == 0, return(0));
  rnf = rnfinit(nF, x^2 - d); pa = rnf.polabs;
  bK = bnfinit(pa, 1); nK = bK.nf;
  if (certify, bnfcertify(bK); bnfcertify(bF));
  fa = idealfactor(nF, rnf.disc[1]); r = #fa[,1]; Nd = idealnorm(nF, rnf.disc[1]);
  pt = prod(i = 1, r, my(q = idealnorm(nF, fa[i,1])); sqrt(q^fa[i,2])/(2*(1 - 1/q)));
  \\ tau
  rel = rnfeltabstorel(rnf, Mod(x, pa));
  tau = lift(rnfeltreltoabs(rnf, subst(lift(rel), x, -x)));
  if (subst(pa, x, Mod(tau, pa)) != 0, error("tau"));
  \\ ambiguous classes: fixed points of tau on Cl_K
  cyc = bK.cyc; gens = bK.gen; n = #cyc;
  if (n == 0, amb = 1,
    T = matrix(n, n); for (j = 1, n, v = bnfisprincipal(bK, nfgaloisapply(nK, tau, gens[j]), 0); for (i = 1, n, T[i,j] = v[i]));
    amb = abs(matdet(mathnf(concat(T - matid(n), matdiagonal(cyc))))));
  \\ unit norm index [E_F : E_F cap N(K^*)] by the global Hilbert symbol
  G = concat([bF.tu[2]], bF.fu); cnt = 0;
  forvec(a = vector(#G, i, [0,1]), u = prod(i = 1, #G, G[i]^a[i]); if (nfhilbert(nF, u, d) == 1, cnt++));
  idx = 2^#G/cnt; t = r + e;
  chevrhs = bF.no*2^t/(2*idx); okch = (amb == chevrhs);
  \\ iota = [N(O_K^*) : (O_F^*)^2]
  G = concat([bK.tu[2]], bK.fu);
  Mn = matrix(#bF.fu + 1, #G, i, j, 0);
  for (j = 1, #G, v = bnfisunit(bF, rnfeltnorm(rnf, rnfeltabstorel(rnf, G[j]))); for (i = 1, #v, Mn[i,j] = v[i]));
  if (Mn[,1] != 0, error("norm of root of unity not 1"));
  iota = 2^matrank(Mod(Mn, 2));
  oklem = (bK.no/bF.no >= iota*2^(r-1-k));
  \\ U^1 modulo roots of unity, Reg^1
  if (#bK.fu != e + 2*k - 1, error("rank"));
  my(Mf = matrix(#bF.fu, #bK.fu, i, j, Mn[i, j+1]), tors = vector(#bK.fu, j, Mn[#bF.fu+1, j+1]));
  Kb = if (#bF.fu == 0, matid(#bK.fu), matkerint(Mf)); if (#Kb != k, error("rank U1"));
  odd = 0; for (j = 1, k, if ((tors*Kb[,j]) % 2, if (odd, Kb[,j] -= Kb[,odd], odd = j)));
  if (odd, Kb[,odd] *= 2);
  Lf = real(bK[3]);   \\ rows: places of K, entries n_sigma log|sigma(fu_j)| (checked against bK.reg)
  if (abs(abs(matdet(Lf[1..#bK.fu, ]))/bK.reg - 1) > 1e-20, error("log matrix normalisation"));
  A = Lf*Kb; gram = mattranspose(A)*A; reg1 = sqrt(matdet(gram)/2^k);
  \\ E: ramified and inert Euler factors
  E = prod(i = 1, r, 1/(1 - 1/idealnorm(nF, fa[i,1])));
  forprime(p = 2, PB, dec = idealprimedec(nF, p);
    for (i = 1, #dec, pr = dec[i]; q = idealnorm(nF, pr);
      if (idealval(nF, rnf.disc[1], pr) > 0, next);
      if (p == 2 || nfeltval(nF, d, pr) != 0,
        if (#rnfidealprimedec(rnf, pr) == 1, E *= 1/(1 - 1/q^2)),
        mp = nfmodprinit(nF, pr); dm = nfmodpr(nF, d, mp);
        if (!issquare(dm), E *= 1/(1 - 1/q^2)))));
  w = bK.tu[1]; rhoF = res(bF); rhoK = res(bK);
  \\ m_K^2 from the definition (1.1): beta^2 = 4^(1-r) L(1,chi) E/(pi rho_F), L(1,chi) = rho_K/rho_F
  m2 = 4^(1-r)*(rhoK/rhoF)*E/(Pi*rhoF) * (2/Pi)^(2*e)*(1/4)^l*(1/(2*Pi))^(2*s)*abs(nF.disc)*Nd;
  if (abs(nK.disc) != nF.disc^2*Nd, error("disc"));
  kap2 = 4^l*36^s*m2;
  PsiF = sqrt(abs(nF.disc))/rhoF;
  \\ (cnf1): m2 = 1/(pi w) (8/pi)^e pi^-s (A/iota) PsiF Reg1, A = 4^(1-r) E sqrt(Nd) hK/hF
  m2cnf = 1/(Pi*w)*(8/Pi)^e*Pi^(-s)*(4^(1-r)*E*sqrt(Nd)*bK.no/bF.no/iota)*PsiF*reg1;
  rhs23 = 2/(Pi*w)*(8/Pi)^e*2^(-l)*(2*Pi)^(-s)*pt*PsiF*reg1;
  resb = (1/2)*(6/Pi)^(e+l)*(72/Pi^3)^s;
  zF = if (poldegree(Fpol) == 1, zeta(2), lfun(lfuncreate(Fpol), 2));
  xiok = (rhoF <= 2*sqrt(abs(nF.disc))*zF/(Pi^(e+l)*(2*Pi)^s));
  bnd = if (l >= 1, 0.1344*2.4317^e*4^l*5.733^s, pt*B0(e, s));
  \\ packing / covol bound check
  my(cov = reg1/2^s, pk);
  pk = if (l == 0, my(b = asinh(2^(-1-e/(2*s)))); cov/(w*2^(-e)*(b^2/2)^s),
                   my(c = 3/2, X = (1/2)*(2^(-e)*(2*cosh(c/2))^(-2*s))^(1/l)); reg1/(2*(2*c)^s*(l*asinh(X))^l/l!));
  [e, l, s, nK.disc, bF.no, bK.no, r, t, idx, amb, chevrhs, okch, iota, oklem, w, kap2, bnd, kap2/bnd, m2/m2cnf, m2/rhs23, PsiF/resb, xiok, bK.no/bF.no/(iota*2^(r-1-k)), pk, pt];
}
