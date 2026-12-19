\\ N phase 8: NC-C for sextic non-CM fields, all three types, with a target TARGET for m_K^2 (set LO, HI, TARGET, KIND before loading).
\\ KIND = 1: F complex cubic, type (e,l,s) = (1,0,1):  m_K^2 >= 0.0693  log|lambda_K| X / w_K  (w_K <= 6; w_K > 2 only for F(sqrt-3), F(i))
\\ KIND = 0: F totally real cubic (S3 and C3):
\\     type (2,1,0): m_K^2 >= 0.1088  log(lambda_K) X          (lambda_K: the conjugate > 1 of a generator of U^1; w_K = 2)
\\     type (1,2,0): m_K^2 >= 0.02402 lambda_1(K)^2 X           (lambda_1: shortest vector of Log U^1 in R^2; Hermite: Reg^1 >= (sqrt3/2) lambda_1^2)
\\ X = |d_F|/(h_F R_F).  Units u of U^1 correspond to t = u + 1/u in O_F \ Z with |t_rho| < 2 at Euclidean and |t_rho| > 2 at Lorentzian places.
\\ For each F: lower bounds via all such t in O_F; if a bound is < TARGET, the exact m_K is computed for every K = F(u_t) that could
\\ violate it (and for F(sqrt-3), F(i) when KIND = 1).  Journal N section 3.3 explains why this covers every K.
default(realprecision, 30); default(parisize, 2000000000);
resid(bnf) = { my(nf=bnf.nf); 2^nf.r1*(2*Pi)^nf.r2*bnf.no*bnf.reg/(bnf.tu[1]*sqrt(abs(nf.disc))); }
Efac(F, rnf, B) = { my(E=1.); forprime(p=2,B, my(prs=idealprimedec(F,p)); for(i=1,#prs, my(pr=prs[i], dec=rnfidealprimedec(rnf,pr), N=idealnorm(F,pr));
   if(#dec==1, if(dec[1].e==pr.e, E*=1/(1-1./N^2), E*=1/(1-1./N))))); E; }
\\ exact m_K for K = F[x]/(relpol); e, l, s read off from the signature
exact(bF, relpol) = { my(F=bF.nf, rnf=rnfinit(F, relpol), abspol=polredbest(rnf.polabs), bK=bnfinit(abspol,1), r, E, beta, l, e, s); if(bnfcertify(bK) != 1, print("SEXTIC NOT CERTIFIED ", abspol));
  r = #idealfactor(F, rnf.disc[1])[,1]; E = Efac(F, rnf, 400);
  l = bK.nf.r1/2; e = F.r1 - l; s = F.r2;
  beta = 2.^(1-r)*sqrt(resid(bK)*E/Pi)/resid(bF);
  [beta*(2/Pi)^e*2.^(-l)*(2*Pi)^(-s)*sqrt(abs(bK.nf.disc)/abs(F.disc)), abspol, bK.nf.disc, bK.tu[1], [e,l,s]]; }
acosh2(t) = my(a=abs(t)); log((a+sqrt(a^2-4))/2);
{ my(L, nA=0, nB=0, nex=0, best=[10.^9], bad=0);
  if(KIND==1, L = nflist("S3", [LO, HI], 1), L = concat(nflist("S3", [LO, HI], 0), nflist("C3", [LO, HI])));
  for(i=1, #L, my(pol=subst(L[i], x, y), bF=bnfinit(pol,1), F=bF.nf, d=abs(F.disc), X=d/(bF.no*bF.reg), Mm=F[5][1], G=F.t2, V, v, cands=List(), ok=1);
    if(KIND==1,
      my(Tmax=6., lmin=Tmax-1, thr=2*TARGET/(0.0693*X));
      if(thr >= log(Tmax-1), bad++; print("TMAX TOO SMALL dF=-", d));
      V = qfminim(G, 4 + 2*Tmax^2 + 0.001, , 2)[3];
      for(c=1, #V, my(tv=V[,c], e=Mm*tv, t1=real(e[1]), tc=e[2], lam, la);
         if(abs(t1) >= 2 || abs(imag(tc)) < 1e-15, next);
         lam = (tc + sqrt(tc^2-4))/2; la = abs(lam); if(la < 1, la = 1/la);
         if(la < lmin, lmin = la); if(log(la) < thr, listput(cands, tv)));
      if(0.0693*log(lmin)*X/6 >= TARGET, nA++; next);
      nB++;
      foreach([x^2+3, x^2+1], rp, v = exact(bF, rp); nex++; if(v[1] < best[1], best = concat(v, [d]));
         if(v[1]^2 < TARGET, printf("dF=-%d X=%.2f K=F(sqrt(-%d)) w=%d type %s m_K=%.4f dK=%d %s\n", d, X, polcoef(rp,0), v[4], v[5], v[1], v[3], v[2])));
    ,
      \\ totally real: thresholds for the two types
      \\ enumeration: T2(t) <= 8 + Tmax^2.  Not enumerated => type (2,1,0): |t_3| > Tmax, log(lambda) > log(Tmax-1);
      \\ type (1,2,0): t_2^2 + t_3^2 > 4 + Tmax^2, so max |t_j| > sqrt((4+Tmax^2)/2) =: Tm and a_2^2 + a_3^2 > acosh2(Tm)^2.
      my(thr1=TARGET/(0.1088*X), thr2=TARGET/(0.02402*X), Tmax=max(6., sqrt(2)*(exp(sqrt(thr2))+1)+1), lmin1=log(Tmax-1), lmin2sq=acosh2(sqrt((4+Tmax^2)/2))^2);
      if(thr1 >= lmin1 || thr2 >= lmin2sq, bad++; print("TMAX TOO SMALL dF=", d));
      V = qfminim(G, 8 + Tmax^2 + 0.001, , 2)[3];
      for(c=1, #V, my(tv=V[,c], e=real(Mm*tv), small=sum(j=1,3, abs(e[j]) < 2), big=sum(j=1,3, abs(e[j]) > 2), a, q);
         if(small + big < 3 || (abs(e[1]-e[2]) < 1e-15 && abs(e[2]-e[3]) < 1e-15), next);   \\ a conjugate equal to +-2, or t rational
         if(small == 2, for(j=1,3, if(abs(e[j]) > 2, a = acosh2(e[j]))); if(a < lmin1, lmin1 = a); if(a < thr1, listput(cands, tv)));
         if(small == 1, q = 0; for(j=1,3, if(abs(e[j]) > 2, q += acosh2(e[j])^2)); if(q < lmin2sq, lmin2sq = q); if(q < thr2, listput(cands, tv))));
      if(0.1088*lmin1*X >= TARGET && 0.02402*lmin2sq*X >= TARGET, nA++; next);
      nB++;
    );
    for(c=1, #cands, my(t=nfbasistoalg(F, cands[c])); v = exact(bF, x^2 - t*x + 1); nex++; if(v[1] < best[1], best = concat(v, [d]));
       if(v[1]^2 < TARGET, printf("dF=%d X=%.2f K=F(u), t=%s, w=%d type %s m_K=%.4f dK=%d %s\n", d, X, lift(t), v[4], v[5], v[1], v[3], v[2]))));
  printf("# KIND=%d TARGET=%.4f range [%d,%d]: %d cubic fields; %d pass the lower-bound test; %d need exact values (%d sextic fields computed); smallest exact m_K = %.4f (|dF|=%d, dK=%d); Tmax failures: %d\n", KIND, TARGET, LO, HI, #L, nA, nB, nex, best[1], if(#best>1,best[6],0), if(#best>1,best[3],0), bad); }
quit
