\\ end_to_end.gp: l = 0 fields K = F(sqrt(-q)). kappa_K^2 = 36^s m_K^2 with m_K^2 from the L-value formula (phase 8 (1.1),
\\ as in phase9/check_ineq.gp; E_in truncated at p <= 3000, which only lowers the computed value), against Theorem 16.2:
\\   kappa^2 >= (t'/pi) (24/pi^2)^e (1296 r^2/pi^4)^s,  r = asinh(2^(-1-e/(2s))).   bnfinit not certified.
default(realprecision, 38);
Ein(F, rnf, B) = { my(pr=1.0, dec, P, S);
  forprime(p=2, B, dec = idealprimedec(F, p);
    for(i=1, #dec, P = dec[i]; S = rnfidealprimedec(rnf, P);
      if(#S==1 && S[1].e==P.e, pr *= 1/(1 - idealnorm(F,P)^(-2.))))); pr };
{doit(pf, qq) = my(F,g,r1F,s,rnf,eq,pk,K,rts,e,D,ND,fa,r,tt,hF,RF,hK,RK,w,rhoF,rhoK,L1,EE,m2,kap2,rr,bd);
  F = bnfinit(pf, 1); g = poldegree(pf); r1F = F.r1; s = F.r2; if(s==0, return(0));
  rts = F.roots; for(i=1, r1F, if(subst(lift(qq), y, rts[i]) <= 0, return(0))); e = r1F;
  rnf = rnfinit(F, x^2 + lift(qq)); eq = rnfequation(F, x^2 + lift(qq), 1); pk = eq[1];
  K = bnfinit(pk, 1);
  D = rnfdisc(F, x^2 + lift(qq))[1]; ND = idealnorm(F, D); fa = idealfactor(F, D); r = matsize(fa)[1];
  tt = prod(i=1, r, idealnorm(F, fa[i,1])^(fa[i,2]/2.) / (2*(1 - 1./idealnorm(F, fa[i,1]))));
  hF = F.no; RF = F.reg; hK = K.no; RK = K.reg; w = K.tu[1];
  rhoF = 2^r1F*(2*Pi)^s*hF*RF/(2*sqrt(abs(F.disc))); rhoK = (2*Pi)^K.r2*hK*RK/(w*sqrt(abs(K.disc)));
  L1 = rhoK/rhoF; EE = Ein(F, rnf, 3000);
  m2 = 4^(1-r)*L1*EE/(Pi*rhoF) * (2/Pi)^(2*e)*(2*Pi)^(-2*s)*abs(F.disc)*ND;
  kap2 = 36^s*m2; rr = asinh(2^(-1-e/(2*s))); bd = tt/Pi*(24/Pi^2)^e*(1296*rr^2/Pi^4)^s;
  printf("%s (e,s)=(%d,%d) w=%d r=%d t'=%.3f kappa^2=%.3f bound=%.3f ratio=%.2f  F:%s q=%s\n", if(kap2>=bd,"ok  ","FAIL"), e, s, w, r, tt, kap2, bd, kap2/bd, pf, lift(qq));
  1 };
{fs=[y^3-2,y^3-y-1,y^3+y-1,y^3-y^2+1,y^3-3,y^3+2*y-1,y^3-y^2+y+1,
     y^4-y-1,y^4-2,y^4-y^3-1,y^4-2*y-1,y^4+y^2-y-1,
     y^5-y-1,y^5-y^3-y^2+y+1,y^5-y^4+y^2-y+1,y^5-2,y^5+y^3-1,y^5-y^3+1,
     y^6-y-1,y^6-2,y^6-y^5+y^3-y^2-1,y^6-y^2-1];
 qs=[1,2,3,5,7,y^2+1,y^2+y+1,y^2+2];
 for(i=1,#fs, if(polisirreducible(fs[i]), for(j=1,#qs, iferr(doit(fs[i],Mod(qs[j],fs[i])),E,print("err ",fs[i]," ",qs[j]," ",E)))));}
