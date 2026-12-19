\\ R phase 12: constants beta, m_K for test fields. K = F(sqrt(delta)), F = Q(sqrt D).
default(parisize, 800000000);
info(D, del, name) = {
  my(F, K, rel, dK, dF, Nd, rhoF, rhoK, L1, E, r, beta, mK, fa, pr, dec, q, bK, bF);
  F = bnfinit(y^2 - D, 1);
  rel = rnfinit(F, x^2 - del);
  K = bnfinit(rel.polabs, 1);
  dK = K.disc; dF = F.disc; Nd = abs(dK)/dF^2;
  rhoF = 2^F.r1*(2*Pi)^F.r2*F.no*F.reg/(F.tu[1]*sqrt(abs(dF)));
  rhoK = 2^K.r1*(2*Pi)^K.r2*K.no*K.reg/(K.tu[1]*sqrt(abs(dK)));
  L1 = rhoK/rhoF;
  \\ E: ramified and inert primes of F in K
  E = 1.; r = 0;
  forprime(p = 2, 2*10^6,
    dec = idealprimedec(F, p);
    for(i = 1, #dec, pr = dec[i]; q = idealnorm(F, pr);
      if(q > 4*10^12, next);
      my(pd = rnfidealprimedec(rel, pr));
      if(#pd == 1, if(pd[1].e*pd[1].f/(pr.e*pr.f) == 2 && pd[1].e > pr.e, r++; E *= 1/(1 - 1./q), E *= 1/(1 - 1./q^2)))));
  beta = 2^(1 - r)*sqrt(L1*E/(Pi*rhoF));
  \\ signature (1,1,0)
  mK = beta*(2/Pi)*(1/2)*sqrt(dF*Nd);
  print(name, ": D=", D, " delta=", del, " polabs=", rel.polabs, " d_K=", dK, " sig=", K.sign, " h_K=", K.no, " h_F=", F.no, " narrow h_F=", bnfnarrow(F)[1], " d_F=", dF, " N(d)=", Nd, " r=", r);
  print("   L(1,chi)=", L1, " E=", E, " rho_F=", rhoF, " beta=", beta, " m_K=", mK, " 4m_K=", 4*mK, " beta/sqrt(d_F)=", beta/sqrt(dF));
  print("   unit signs of F fund unit: ", nfeltsign(F, F.fu[1]), " norm ", nfeltnorm(F, F.fu[1]));
  print("   norms of units of K (signs at places of F): ", vector(#K.fu, i, nfeltsign(F, rnfeltnorm(rel, rnfeltabstorel(rel, K.fu[i])))), "  tu ", K.tu[1]);
}
\\ K1: x^4-x^3-x^2-x+1 : contains Q(sqrt13); u+1/u = t, t^2 - t - 3 = 0 => t=(1+sqrt13)/2, u^2 - t u + 1 = 0, disc t^2-4
\\ with y = sqrt13: t = (1+y)/2, delta = t^2-4 = (1+y)^2/4 - 4
info(13, (1+y)^2/4 - 4, "K1 (d_K=-507)");
info(2, -y, "K2 (x^4-2)");
info(3, -y, "K3 (x^4-3)");
info(3, y, "K3' (x^4-3, other real embedding Euclidean)");
