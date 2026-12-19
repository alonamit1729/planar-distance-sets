\\ N, phase 9: check on examples (i) identity (*), (ii) the sharpened Chevalley bound h_K/h_F >= iota 2^(r-1-l-s),
\\ (iii) inequality (***), (iv) the residue bound Psi_F >= (1/2)(6/pi)^(e+l) (72/pi^3)^s, (v) the elementary bound for Reg^1 (s=0).
default(realprecision, 38);
Ein(F, K, rnf, B) = { my(pr=1.0, dec, P, S);
  forprime(p=2, B, dec = idealprimedec(F, p);
    for(i=1, #dec, P = dec[i]; S = rnfidealprimedec(rnf, P);
      if(#S==1 && S[1].e==P.e, pr *= 1/(1 - idealnorm(F,P)^(-2.)));
      if(#S==1 && S[1].e==2*P.e, pr *= 1/(1 - idealnorm(F,P)^(-1.))))); pr };
doit(pf, qq) = { my(F, rnf, eq, pk, K, a, k, e, l, s, g, r1F, rts, qv, D, fa, r, tt, ND, hF, RF, hK, RK, w, rhoF, rhoK, L1, EE, m2, tau, fu, M, ker, lg, emb, G, Reg1, iota, rhs, Psi, PsiB, RegB, kap, A, star, v, nK1, nK2, ok);
  F = bnfinit(pf, 1); g = poldegree(pf); r1F = F.r1; s = F.r2;
  rnf = rnfinit(F, x^2 + lift(qq)); eq = rnfequation(F, x^2 + lift(qq), 1); pk = eq[1]; a = eq[2]; k = eq[3];
  K = bnfinit(pk, 1);
  rts = F.roots; e = 0; l = 0;
  for(i=1, r1F, qv = subst(lift(qq), y, rts[i]); if(qv > 0, e++, l++));
  if(e == 0 || l + s == 0, return(0));
  D = rnfdisc(F, x^2 + lift(qq))[1]; ND = idealnorm(F, D); fa = idealfactor(F, D); r = matsize(fa)[1];
  tt = prod(i=1, r, idealnorm(F, fa[i,1])^(fa[i,2]/2.) / (2*(1 - 1./idealnorm(F, fa[i,1]))));
  hF = F.no; RF = F.reg; hK = K.no; RK = K.reg; w = K.tu[1];
  rhoF = 2^r1F*(2*Pi)^s*hF*RF/(2*sqrt(abs(F.disc))); rhoK = 2^K.r1*(2*Pi)^K.r2*hK*RK/(w*sqrt(abs(K.disc)));
  L1 = rhoK/rhoF; EE = Ein(F, K, rnf, 3000);
  m2 = 4^(1-r)*L1*EE/(Pi*rhoF) * (2/Pi)^(2*e)*4^(-l)*(2*Pi)^(-2*s)*abs(F.disc)*ND;      \\ (1.1) squared
  A = 4^(1-r)*EE*sqrt(ND)*hK/hF; Psi = sqrt(abs(F.disc))/rhoF;
  star = 2/(Pi*w)*(4/Pi)^e*2^(-l)*(2*Pi)^(-s)*A*Psi*RK/RF;                               \\ (*)
  \\ U^1: theta = sqrt(-q) + k alpha (rnfequation convention: check below), tau(theta) = 2 k a(theta) - theta
  tau = Mod(2*k*lift(a) - x, pk); if(subst(pk, x, tau) != 0, tau = Mod(-2*k*lift(a) - x, pk)); if(subst(pk, x, tau) != 0, error("tau")); fu = K.fu; nK1 = K.r1; nK2 = K.r2;
  M = matrix(#fu, #fu, i, j, v = bnfisunit(K, fu[j]*subst(lift(fu[j]), x, tau)); v[i]);
  ker = matkerint(M);
  if(#ker != l + s, error("rank"));
  emb = matrix(nK1+nK2, #fu, i, j, if(i<=nK1,1,2)*log(abs(subst(lift(fu[j]), x, K.roots[i]))));
  lg = emb*ker; G = lg~*lg; Reg1 = sqrt(matdet(G))/2^((l+s)/2.);
  iota = 2^(e-1+l+s)*Reg1/(RK/RF);
  rhs = 2/(Pi*w)*(8/Pi)^e*2^(-l)*(2*Pi)^(-s)*tt*Psi*Reg1;                                \\ (***) without E_in
  PsiB = (6/Pi)^(e+l)*(72/Pi^3)^s/2;
  kap = sqrt(ND)/2^e; RegB = if(s==0, (l*asinh(kap^(1./l)/2))^l/l!, 0);
  ok = (abs(star/m2-1) < 1e-6) && (hK/hF >= round(iota)*2^(r-1-l-s) - 1e-9) && (rhs <= m2*(1+1e-9)) && (Psi >= PsiB) && (Reg1 >= RegB*(1-1e-9)) && abs(iota-round(iota))<1e-6;
  printf("%s q=%s (e,l,s)=(%d,%d,%d) dF=%d Nd=%d r=%d w=%d hK/hF=%d iota=%.3f | m_K=%.4f (*)/m^2=%.6f rhs(***)/m^2=%.3f | Psi=%.3f>=%.3f | Reg1=%.4f>=%.4f | %s\n", pf, qq, e, l, s, F.disc, ND, r, w, hK/hF, iota, sqrt(m2), star/m2, rhs/m2, Psi, PsiB, Reg1, RegB, if(ok, "OK", "FAIL"));
  ok };
{ my(L, cnt=0, pf, al, res, qq);
  L = [y^2-y-3, y^2-5, y^2-2, y^3-y^2-2*y+1, y^3-3*y-1, y^3-y^2-3*y+1, y^3+y^2-1, y^3-y-1, y^3-2, y^4-y^3-3*y^2+y+1, y^4-4*y^2+2, y^4-y^3-4*y^2+4*y+1, y^4-y-1, y^5-y^4-4*y^3+3*y^2+3*y-1, y^5-5*y^3+4*y-1];
  for(i=1, #L, pf = L[i]; al = Mod(y, pf);
    forvec(c=[[-2,2],[-2,2],[0,1]],
      qq = c[1] + c[2]*al + c[3]*al^2;
      if(poldegree(pf)==2 && c[3], next);
      if(poldegree(minpoly(qq)) < poldegree(pf), next);
      if(#nfroots(nfinit(pf), x^2 + qq) > 0, next);
      res = iferr(doit(pf, qq), E, print("  skipped ", pf, " ", qq, " ", E); -1);
      if(res == 1, cnt++)));
  print("done; OK count = ", cnt); }
