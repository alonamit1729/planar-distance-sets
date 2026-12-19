\\ N phase 8: NC-C for sextic fields of type (e,l,s) = (1,0,1): K = F(sqrt(-q)), F complex cubic, q > 0 at the real place.
\\ Inequality (journal N, section 3.3):  m_K^2 >= 0.0693 * log|lambda_K| * X'(F) / w_K,   X' = |d_F|/(h_F R_F),
\\ lambda_K >= lambda_min(F) = min |lambda(t)| over t in O_F \ Z with |t_1| < 2 (real embedding), lambda + 1/lambda = t_c.
\\ For each F with LO <= |d_F| <= HI:
\\   test A: 0.0693 log(lambda_min) X'/6 >= 0.6241  -> every K over F has m_K >= 0.79;
\\   else:  exact m_K for K = F(sqrt(-3)), F(i) (the only K with w_K > 2) and for every K = F(u), u^2 - t u + 1 = 0,
\\          with log|lambda(t)| < 18.02/X'  (all other K have w_K = 2 and m_K^2 >= 0.0693 log|lambda_K| X'/2 >= 0.6241).
\\ Output: number of fields, number passing test A, the smallest exact m_K met, and every exact value < 1.3.
\\ Usage: gp -q sextic_proof.gp  with LO, HI set by:  echo "LO=1;HI=5000;" | cat - sextic_proof.gp | gp -q
default(realprecision, 30); default(parisize, 2000000000);
resid(bnf) = { my(nf=bnf.nf); 2^nf.r1*(2*Pi)^nf.r2*bnf.no*bnf.reg/(bnf.tu[1]*sqrt(abs(nf.disc))); }
Efac(F, rnf, B) = { my(E=1.); forprime(p=2,B, my(prs=idealprimedec(F,p)); for(i=1,#prs, my(pr=prs[i], dec=rnfidealprimedec(rnf,pr), N=idealnorm(F,pr));
   if(#dec==1, if(dec[1].e==pr.e, E*=1/(1-1./N^2), E*=1/(1-1./N))))); E; }
exact(bF, relpol) = { my(F=bF.nf, rnf=rnfinit(F, relpol), abspol=polredbest(rnf.polabs), bK=bnfinit(abspol,1), r, E, beta);
  r = #idealfactor(F, rnf.disc[1])[,1]; E = Efac(F, rnf, 400);
  beta = 2.^(1-r)*sqrt(resid(bK)*E/Pi)/resid(bF);
  [beta*(2/Pi)/(2*Pi)*sqrt(abs(bK.nf.disc)/abs(F.disc)), abspol, bK.nf.disc, bK.tu[1]]; }
{ my(L = nflist("S3", [LO, HI], 1), nA=0, nB=0, nex=0, best=[10.^9], Tmax=6.);
  for(i=1, #L, my(pol=subst(L[i], x, y), bF=bnfinit(pol,1), F=bF.nf, d=abs(F.disc), Xp=d/(bF.no*bF.reg), Mm=F[5][1], G=F.t2, V, lmin=Tmax-1, cands=List(), thr=18.02/Xp, v);
    \\ F.r1 = 1: row 1 of Mm is the real embedding, row 2 the complex one; T2(t) = t_1^2 + 2|t_c|^2
    V = qfminim(G, 4 + 2*Tmax^2 + 0.001, , 2)[3];
    for(c=1, #V, my(tv=V[,c], e=Mm*tv, t1=real(e[1]), tc=e[2], lam, la);
       if(abs(t1) >= 2 || abs(imag(tc)) < 1e-15, next);
       lam = (tc + sqrt(tc^2-4))/2; la = abs(lam); if(la < 1, la = 1/la);
       if(la < lmin, lmin = la); if(log(la) < thr, listput(cands, tv)));
    if(0.0693*log(lmin)*Xp/6 >= 0.6241, nA++; next);
    nB++;
    foreach([x^2+3, x^2+1], rp, v = exact(bF, rp); nex++; if(v[1] < best[1], best = concat(v, [d]));
       if(v[1] < 1.3, printf("dF=-%d Xp=%.2f lmin=%.4f  K=F(sqrt(-%d)) w=%d m_K=%.4f dK=%d %s\n", d, Xp, lmin, polcoef(rp,0), v[4], v[1], v[3], v[2])));
    for(c=1, #cands, my(t=nfbasistoalg(F, cands[c])); v = exact(bF, x^2 - t*x + 1); nex++; if(v[1] < best[1], best = concat(v, [d]));
       if(v[1] < 1.3, printf("dF=-%d Xp=%.2f lmin=%.4f  K=F(u), t=%s, w=%d m_K=%.4f dK=%d %s\n", d, Xp, lmin, lift(t), v[4], v[1], v[3], v[2]))));
  printf("# range [%d,%d]: %d complex cubic fields; %d pass test A; %d need exact values (%d sextic fields computed); smallest exact m_K = %.4f (dF=-%d, dK=%d)\n", LO, HI, #L, nA, nB, nex, best[1], if(#best>1,best[5],0), if(#best>1,best[3],0)); }
quit
