\\ R phase 14c: test of the intermediate inequalities of N phase 13 on explicit non-CM K = F(sqrt(-q)), F totally real.
default(realprecision, 38);
SP = Map(); mapput(SP,[2,1],0.306657); mapput(SP,[2,2],1.060186); mapput(SP,[2,3],1.997679); mapput(SP,[2,4],2.960766);
mapput(SP,[1,1],0.530093); mapput(SP,[1,2],1.480383); mapput(SP,[1,3],2.481042); mapput(SP,[1,4],3.497290); mapput(SP,[1,5],4.543503); mapput(SP,[1,6],5.608406);
S1 = Map(); mapput(S1,[1,4,3],3.894004); mapput(S1,[1,4,5],4.103131); mapput(S1,[1,4,7],4.248104); mapput(S1,[1,5,3],4.951547); mapput(S1,[1,5,5],5.148120);
CL = Map(); mapput(CL,[2,1],1.1024); mapput(CL,[2,2],0.9646); mapput(CL,[2,3],1.0889); mapput(CL,[2,4],1.2529); mapput(CL,[1,3],1.372); mapput(CL,[1,4],0.9726); mapput(CL,[1,5],0.956); mapput(CL,[1,6],1.030);
mapput(CL,[1,1],1.3780^2); mapput(CL,[1,2],1.1549^2);
PSI = [0,0,0,16.38,18.968,26.71];
Ein(F, rnf, B) = { my(pr=1.0, dec, P, S);
  forprime(p=2, B, dec = idealprimedec(F, p);
    for(i=1, #dec, P = dec[i]; S = rnfidealprimedec(rnf, P);
      if(#S==1 && S[1].e==P.e, pr *= 1/(1 - idealnorm(F,P)^(-2.)));
      if(#S==1 && S[1].e==2*P.e, pr *= 1/(1 - idealnorm(F,P)^(-1.))))); pr };
doit(pf, qq) = { my(F, rnf, eq, pk, K, a, k, e, l, g, rts, qv, D, fa, r, tt, ND, hF, RF, hK, RK, w, rhoF, rhoK, L1, EE, m2, tau, fu, M, ker, U, nK1, lg, Reg1, rhs, Psi, sg, mn, mn1, mn2, best, vv, sv, nrm, B, S, cl, ok, flags, tel, isone, Np, PF, lgr, T);
  F = bnfinit(pf, 1); g = poldegree(pf);
  eq = rnfequation(F, x^2 + lift(qq), 1); pk = eq[1]; a = eq[2]; k = eq[3];
  rnf = rnfinit(F, x^2 + lift(qq));
  rts = F.roots; e = 0; l = 0;
  for(i=1, g, qv = subst(lift(qq), y, rts[i]); if(qv > 0, e++, l++));
  if(e == 0 || l == 0, return(0));
  K = bnfinit(pk, 1);
  D = rnfdisc(F, x^2 + lift(qq))[1]; ND = idealnorm(F, D); fa = idealfactor(F, D); r = matsize(fa)[1];
  tt = prod(i=1, r, idealnorm(F, fa[i,1])^(fa[i,2]/2.) / (2*(1 - 1./idealnorm(F, fa[i,1]))));
  hF = F.no; RF = F.reg; hK = K.no; RK = K.reg; w = K.tu[1];
  rhoF = 2^g*hF*RF/(2*sqrt(abs(F.disc))); rhoK = 2^K.r1*(2*Pi)^K.r2*hK*RK/(w*sqrt(abs(K.disc)));
  L1 = rhoK/rhoF; EE = Ein(F, rnf, 2000);
  m2 = 4^(1-r)*L1*EE/(Pi*rhoF) * (2/Pi)^(2*e)*4^(-l)*abs(F.disc)*ND;
  Psi = sqrt(abs(F.disc))/rhoF;
  tau = Mod(2*k*lift(a) - x, pk); if(subst(pk, x, tau) != 0, tau = Mod(-2*k*lift(a) - x, pk)); if(subst(pk, x, tau) != 0, error("tau"));
  fu = K.fu; nK1 = K.r1; if(nK1 != 2*l, error("r1"));
  M = matrix(#fu, #fu, i, j, vv = bnfisunit(K, fu[j]*subst(lift(fu[j]), x, tau)); vv[i]);
  ker = matkerint(M); if(#ker != l, error("rank"));
  U = vector(l, j, my(u = Mod(1,pk)); for(i=1,#fu, u *= fu[i]^ker[i,j]); u);
  \\ fix norm: u*tau(u) may be -1?  (kernel is for exponents; the torsion part of the norm must be checked)
  for(j=1,l, my(n=U[j]*subst(lift(U[j]),x,tau)); if(n != 1, error("norm not 1: ", n)));
  lg = matrix(nK1, l, i, j, log(abs(subst(lift(U[j]), x, K.roots[i]))));
  Reg1 = sqrt(matdet(lg~*lg))/2^(l/2.);
  T = qflllgram(lg~*lg); U = vector(l, j, my(u = Mod(1,pk)); for(i=1,l, u *= U[i]^T[i,j]); u);
  lg = matrix(nK1, l, i, j, log(abs(subst(lift(U[j]), x, K.roots[i]))));
  sg = matrix(nK1, l, i, j, subst(lift(U[j]), x, K.roots[i]) < 0);
  \\ coset data: single ramified prime of odd norm
  Np = 0; if(r == 1 && idealnorm(F, fa[1,1]) % 2, PF = fa[1,1]; Np = idealnorm(F, PF));
  B = if(l<=3, 4, if(l==4, 3, 2));
  mn = 10.^9; mn1 = 10.^9; mn2 = 10.^9;
  forvec(c = vector(l, i, [-B, B]),
    if(c == vector(l), next);
    sv = (sg*c~) % 2; if(vecmin(sv) != vecmax(sv), next);
    nrm = normlp(lg*c~, 1)/2;
    if(nrm < mn, mn = nrm);
    if(Np, my(u = prod(i=1,l, U[i]^c[i])*(-1)^sv[1], t, tF);
       t = u + subst(lift(u), x, tau); tF = rnfeltdown(rnf, rnfeltabstorel(rnf, t));
       if(nfeltval(F, tF - 2, PF) >= 1, mn1 = min(mn1, nrm), if(nfeltval(F, tF + 2, PF) < 1, error("u not +-1 mod P")); mn2 = min(mn2, nrm))));
  S = mapget(SP, [e,l]);
  rhs = 2/(Pi*w)*(8/Pi)^e*2^(-l)*tt*Psi*Reg1;
  cl = if(mapisdefined(CL,[e,l]), mapget(CL,[e,l]), 0.9467);
  flags = "";
  if(mn < S, flags = concat(flags, " FAIL:S+"));
  if(Reg1 < 2*(S/2)^l/l!, flags = concat(flags, " FAIL:Reg"));
  if(rhs > m2*(1+1e-4), flags = concat(flags, " FAIL:(2.3)"));
  if(m2 < cl, flags = concat(flags, " FAIL:claim"));
  if(e % 2 && r == 0, flags = concat(flags, " FAIL:LemmaC"));
  if(g >= 4 && Psi < PSI[g], flags = concat(flags, " FAIL:Psi"));
  if(Np && mapisdefined(S1,[e,l,Np]) && mn1 < mapget(S1,[e,l,Np]), flags = concat(flags, " FAIL:S1"));
  if(w != 2, flags = concat(flags, " w!=2"));
  printf("%s q=%s (e,l)=(%d,%d) dF=%d Nd=%d r=%d Np=%d | m2=%.4f claim %.4f ratio %.3f | (2.3)/m2=%.3f | Psi=%.2f | Reg1=%.4f >= %.4f | minS+=%.4f >= %.4f (ratio %.3f) | coset1 %.4f coset-1 %.4f |%s\n", pf, lift(qq), e, l, F.disc, ND, r, Np, m2, cl, m2/cl, rhs/m2, Psi, Reg1, 2*(S/2)^l/l!, mn, S, mn/S, mn1, mn2, if(flags=="", " OK", flags));
  [e, l, m2/cl, mn/S] };
\\ driver: for each F, scan small q, keep for each (e,l) the NQ candidates of smallest |N(q)| (distinct fields not checked)
run(pf, NQ, targets) = { my(nf = nfinit(pf), g = poldegree(pf), al = Mod(y, pf), cand = List(), rts = nf.roots, v);
  forvec(c = vector(min(g,3), i, [-3, 3]),
    my(qq = sum(i=1, #c, c[i]*al^(i-1)), e = 0, l = 0);
    if(qq == 0, next);
    for(i=1, g, if(subst(lift(qq), y, rts[i]) > 0, e++, l++));
    if(!setsearch(Set(targets), [e,l]), next);
    listput(cand, [idealnorm(nf, rnfdisc(nf, x^2 + lift(qq))[1]), e, l, qq]));
  v = vecsort(Vec(cand), 1);
  foreach(targets, t, my(n = 0, seen = List());
    for(i=1, #v, if(v[i][2] == t[1] && v[i][3] == t[2] && n < NQ,
       my(dd = rnfdisc(nf, x^2 + lift(v[i][4]))[1], key = [idealnorm(nf, dd), idealhnf(nf, dd)]);
       if(setsearch(Set(Vec(seen)), key), next); listput(seen, key);
       iferr(doit(pf, v[i][4]), E, print("  skipped ", pf, " ", v[i][4], " ", E)); n++))); }
