\\ R, phase 10: independent check of every link of the proof of Theorem N9.2 (N-phase9-non-cm.md).
\\ Run: gp -q -s 2G chain.gp < /dev/null
default(realprecision, 38);
CERT = 1;            \\ try bnfcertify on K when deg K <= 6
PB = 5000;           \\ Euler product truncation for E
\\ Prop 9.7 bound (general s), sup over c on a grid
RegB(l, s, kap) = { my(best = 0., v, x); if(l == 0, return(0.));
  if(s == 0, return((l*asinh(kap^(1./l)/2))^l/l!));
  forstep(c = 0.02, 4, 0.02, x = (kap*(2*cosh(c))^(-2*s))^(1./l)/2; v = (2*c)^s/l!*(l*asinh(x))^l; if(v > best, best = v)); best };
doit(pf, qq) = { my(F, rnf, pk, K, g, e, l, s, sgn, D, ND, fa, r, tp, hF, RF, hK, RK, w, rhoF, rhoK, EE, dec, P, S, m2, Psi, zF2, PsiZ, PsiB,
   fu, nF, M, M2, v, iota, ker, kt, plc, a, A, Reg1, lemma11, chev, rhs23, rhsPsi, rhsReg, Bfin, kap, rb, ok, cert, minl96, uu, lhs, mid, th, zz, nv, yv, typ, Lm, zroots, aK, links);
  F = bnfinit(pf, 1); g = poldegree(pf); s = F.r2;
  sgn = vector(F.r1, i, sign(subst(lift(qq), y, F.roots[i])));
  e = sum(i=1, F.r1, sgn[i] > 0); l = F.r1 - e;
  if(e == 0 || l + s == 0, return(2));
  rnf = rnfinit(F, x^2 + qq); pk = rnf.polabs; K = bnfinit(pk, 1);
  if(K.r1 != 2*l || K.r2 != e + 2*s, error("signature"));
  cert = "GRH"; if(CERT && poldegree(pk) <= 6, cert = if(iferr(bnfcertify(K), E, 0), "cert", "GRH"));
  D = rnf.disc[1]; ND = idealnorm(F, D); fa = idealfactor(F, D); r = matsize(fa)[1];
  tp = prod(i=1, r, idealnorm(F, fa[i,1])^(fa[i,2]/2.)/(2*(1 - 1./idealnorm(F, fa[i,1]))));
  if(abs(K.disc) != F.disc^2*ND, error("disc"));
  hF = F.no; RF = F.reg; hK = K.no; RK = K.reg; w = K.tu[1];
  rhoF = 2^F.r1*(2*Pi)^s*hF*RF/(2*sqrt(abs(F.disc)));
  \\ E (truncated: a lower bound for E, so m2 is slightly under-estimated; conservative)
  EE = 1.; forprime(p = 2, PB, dec = idealprimedec(F, p); for(i = 1, #dec, P = dec[i]; S = rnfidealprimedec(rnf, P);
     if(#S == 1, if(idealval(F, D, P) > 0, EE /= (1 - idealnorm(F, P)^(-1.)), EE /= (1 - idealnorm(F, P)^(-2.))))));
  m2 = 4^(1-r)*EE*sqrt(ND)/Pi*(8/Pi)^e*hK*RK/(w*rhoF^2);            \\ phase 8 (1.2), second form
  \\ iota = [O_K^* : O_F^* U^1] = order of image of N in O_F^*/squares, computed directly (F_2-rank)
  fu = K.fu; nF = #F.fu;
  M = matrix(nF + 1, #fu, i, j, v = bnfisunit(F, rnfeltnorm(rnf, fu[j])); lift(v[i]));  \\ last row: torsion exponent
  M2 = M % 2; iota = 2^matrank(M2*Mod(1, 2));    \\ torsion units of K have norm 1
  \\ U^1 modulo torsion: exponent vectors with N = 1 (N(u) torsion in F and positive at a Euclidean place => 1)
  ker = matkerint(M[1..nF, ]); if(#ker != l + s, error("rank U1"));
  \\ places: for each non-Euclidean place rho of F pick one root of pk above it
  aK = rnfeltreltoabs(rnf, Mod(y, pf)); zroots = K.roots; plc = List();
  for(i = 1, F.r1 + F.r2, if(i <= F.r1 && sgn[i] > 0, next);
    for(j = 1, #zroots, yv = subst(lift(aK), x, zroots[j]);
      if(abs(yv - F.roots[i]) < 1e-15 || abs(conj(yv) - F.roots[i]) < 1e-15, listput(plc, [j, if(i <= F.r1, 1, 2)]); break)));
  if(#plc != l + s, error("places"));
  uu = vector(l + s, k, prod(j = 1, #fu, Mod(lift(fu[j]), pk)^ker[j, k]));
  Lm = matrix(l + s, l + s, i, k, log(abs(subst(lift(uu[k]), x, zroots[plc[i][1]]))));   \\ a_rho(u_k), no weights
  Reg1 = abs(matdet(matrix(l + s, l + s, i, k, plc[i][2]*Lm[i, k])));
  \\ Lemma 9.6 on the basis and on short combinations
  minl96 = 1e100; kap = sqrt(ND)/2^e;
  forvec(c = vector(l + s, i, [-2, 2]), if(c == vector(l + s), next);
    a = Lm*c~; lhs = prod(i = 1, l + s, if(plc[i][2] == 1, 2*sinh(abs(a[i])), (2*cosh(a[i]))^2));
    if(lhs/kap < minl96, minl96 = lhs/kap));
  \\ links
  lemma11 = (RK/RF)/(2^(e-1+l+s)*Reg1/iota);                         \\ should be 1
  chev = (hK/hF)/(iota*2^(r-1-l-s));                                 \\ should be >= 1
  rhs23 = 2/(Pi*w)*(8/Pi)^e*2^(-l)*(2*Pi)^(-s)*tp*(sqrt(abs(F.disc))/rhoF)*Reg1;     \\ (2.3)
  Psi = sqrt(abs(F.disc))/rhoF; zF2 = lfun(lfuncreate(pf), 2);
  PsiZ = Pi^F.r1*(2*Pi)^s/(2*zF2); PsiB = (6/Pi)^F.r1*(72/Pi^3)^s/2;
  rb = RegB(l, s, kap);
  Bfin = if(l >= 1 && w == 2, 1/(2*Pi)*(48/Pi^2)^e*(3/Pi)^l*(36/Pi^4)^s*RegB(l, s, 2.^(-e)), 0);
  links = [abs(lemma11 - 1) < 1e-9, chev >= 1 - 1e-12, rhs23 <= m2*(1 + 1e-9), Psi >= PsiZ, PsiZ >= PsiB, if(l >= 1, Reg1 >= rb*(1 - 1e-12), 1), if(l >= 1, minl96 >= 1 - 1e-12, 1), if(l >= 1, m2 >= Bfin, 1)];
  ok = (vecmin(links) == 1);
  printf("%s|%s|%d,%d,%d|dF=%d|Nd=%d|r=%d|w=%d|hF=%d|hK=%d|iota=%d|L1.1=%.9f|chev=%.3f|m2=%.5f|(2.3)/m2=%.4f|Psi=%.4f|PsiZ=%.4f|PsiB=%.4f|Reg1=%.5f|RegB=%.5f|L9.6min=%.3f|B=%.5f|m2/B=%.3f|%s|%s%s\n",
    pf, lift(qq), e, l, s, F.disc, ND, r, w, hF, hK, iota, lemma11, chev, m2, rhs23/m2, Psi, PsiZ, PsiB, Reg1, rb, minl96, Bfin, if(Bfin > 0, m2/Bfin, 0), cert, if(ok, "OK", "FAIL"), if(ok, "", Str(links)));
  ok };
run(L, cmax, lim) = { my(pf, al, qq, g, res, cnt, seen, key, nf);
  for(i = 1, #L, pf = L[i]; g = poldegree(pf); al = Mod(y, pf); nf = nfinit(pf); cnt = 0;
    forvec(c = vector(g, j, [-cmax, cmax]),
      if(cnt >= lim, break);
      qq = sum(j = 1, g, c[j]*al^(j-1));
      if(qq == 0, next);
      if(#nfroots(nf, x^2 + qq) > 0, next);
      res = iferr(doit(pf, qq), E, print("  skipped ", pf, " ", lift(qq), " ", E); -1);
      if(res != 2, cnt++); if(res == 1, OKC++); if(res == -1, SKIP++); if(res == 0, FAILC++)));
}
