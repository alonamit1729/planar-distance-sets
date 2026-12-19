\\ N phase 8: the minimum of m_K over ALL non-CM conjugation-stable quartic fields.
\\ By quad_hR.log, m_K >= 1.40 unless d_F in {5,8,12,13,17}; for these, m_K^2 >= 1.6875 log(lambda_K) X(F)/Pi^2, so m_K < 1.40 forces
\\ lambda_K < exp(1.96 Pi^2/(1.6875 X(F))) =: Lmax(F); K = Q(lambda_K) and t = lambda_K + 1/lambda_K is in O_F with |t'| < 2.
\\ Enumerate all such t, build K = Q[x]/(x^4 - p x^3 + (n+2) x^2 - p x + 1), p = t+t', n = t t', and compute m_K exactly (formula).
default(realprecision, 30);
resid(bnf) = { my(nf=bnf.nf); 2^nf.r1*(2*Pi)^nf.r2*bnf.no*bnf.reg/(bnf.tu[1]*sqrt(abs(nf.disc))); }
Efac(F, rnf, B) = { my(E=1.); forprime(p=2,B, my(prs=idealprimedec(F,p)); for(i=1,#prs, my(pr=prs[i], dec=rnfidealprimedec(rnf,pr), N=idealnorm(F,pr));
   if(#dec==1, if(dec[1].e==pr.e, E*=1/(1-1./N^2), E*=1/(1-1./N))))); E; }
mK4(pol) = { my(bK=bnfinit(pol,1), sub=nfsubfields(pol,2), polF, bF, F, fa, relpol, rnf, r, E);
  polF = subst(sub[1][1], x, y); bF = bnfinit(polF,1); F = bF.nf;
  fa = nffactor(F, pol)[,1]; relpol = fa[1]; rnf = rnfinit(F, relpol);
  r = #idealfactor(F, rnf.disc[1])[,1]; E = Efac(F, rnf, 20000);
  [2.^(1-r)*sqrt(resid(bK)*E/Pi)/resid(bF)*(2/Pi)*(1/2)*sqrt(abs(bK.nf.disc)/F.disc), bK.nf.disc, F.disc, r, bK.no, bK.reg, E]; }
{ my(seen=Map());
  foreach([5,8,12,13,17], d, my(q=quadclassunit(d), X=d/(q.no*q.reg), Lmax=exp(1.96*Pi^2/(1.6875*X)), tmax=Lmax+1/Lmax, s=sqrt(d));
    printf("# d_F=%d X=%.4f Lmax=%.4f tmax=%.4f\n", d, X, Lmax, tmax);
    for(f=1, 6, for(p=-20, 20, if(d%4==1 && (p-f)%2, next); if(d%4==0 && p%2, next);
      my(t=(p+f*s)/2, tc=(p-f*s)/2); if(t<=2 || t>=tmax || abs(tc)>=2, next);
      my(n=(p^2-f^2*d)/4, pol=x^4-p*x^3+(n+2)*x^2-p*x+1, key, v);
      if(!polisirreducible(pol), next); key=polredabs(pol); if(mapisdefined(seen,key), next); mapput(seen,key,1);
      v=mK4(key); printf("d_F=%d t=(%d+%d sqrt d)/2 lambda=%.4f  K: %s  dK=%d r=%d hK=%d RK=%.4f E=%.4f  m_K=%.4f\n", d, p, f, (t+sqrt(t^2-4))/2, key, v[2], v[4], v[5], v[6], v[7], v[1])))); }
quit
