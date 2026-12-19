\\ R phase 12: the case r = 0 (factor 2 via sgn_E).  F = Q(y), y^3-6y^2-7y+1 (d_F = 4729), K = F(sqrt(-y)):
\\ unramified at all finite primes, e = 2, l = 1, s = 0.  Count nu in O_F cap N(K^x) in cubes with sign sg at the Lorentzian place.
default(parisize, 800000000);
pol = y^3 - 6*y^2 - 7*y + 1; F = bnfinit(pol, 1); del = Mod(-y, pol);
rel = rnfinit(F, x^2 - del); K = bnfinit(rel.polabs, 1);
rts = F.roots; print("roots of y: ", rts, "  (Lorentzian: the negative one)");
iL = 0; for(i = 1, 3, if(rts[i] < 0, iL = i));
dK = K.disc; dF = F.disc; Nd = abs(dK)/dF^2;
rhoF = 2^F.r1*(2*Pi)^F.r2*F.no*F.reg/(F.tu[1]*sqrt(abs(dF)));
rhoK = 2^K.r1*(2*Pi)^K.r2*K.no*K.reg/(K.tu[1]*sqrt(abs(dK)));
L1 = rhoK/rhoF; E = 1.; r = 0;
{ forprime(p = 2, 3*10^5, my(dec = idealprimedec(F, p));
    for(i = 1, #dec, my(pr = dec[i], q = idealnorm(F, pr), pd);
      if(q > 10^11, next);
      pd = rnfidealprimedec(rel, pr);
      if(#pd == 1, if(pd[1].e > pr.e, r++; E *= 1/(1 - 1./q), E *= 1/(1 - 1./q^2))))); }
beta = 2^(1 - r)*sqrt(L1*E/(Pi*rhoF));
print("K sig=", K.sign, " d_K=", dK, " d_F=", dF, " N(d)=", Nd, " r=", r, " h_K=", K.no, " h_F=", F.no, " h_F^+=", bnfnarrow(F)[1]);
print("L(1,chi)=", L1, " E=", E, " rho_F=", rhoF, " beta(with 2^(1-r), r=0)=", beta);
print("unit signs of F: ", vector(#F.fu, i, nfeltsign(F, F.fu[i])), " (sgn_E must be +1 on all units)");
zk = F.zk; M = matrix(3, 3, i, j, subst(lift(zk[j]), y, rts[i])); Mi = M^-1;
xmax = 2^27; J = 14;
{
forstep(sg = 1, -1, -2,
  my(X = xmax^(1/3), cnt = vector(J+1), tot = vector(J+1), lim = vector(3, i, floor(X*sum(j = 1, 3, abs(Mi[i,j]))) + 1), u, k, j, nu, sgv = vector(3, i, if(i == iL, sg, 1)));
  for(a = -lim[1], lim[1], for(b = -lim[2], lim[2],
    \\ solve range of c from the three constraints 0 < sgv_i*(M[i,1]a + M[i,2]b + M[i,3]c) <= X
    my(lo = -lim[3], hi = lim[3]);
    for(i = 1, 3, my(base = sgv[i]*(M[i,1]*a + M[i,2]*b), co = sgv[i]*M[i,3], l1 = (0 - base)/co, l2 = (X - base)/co);
      if(l1 > l2, [l1, l2] = [l2, l1]); lo = max(lo, floor(l1) - 1); hi = min(hi, ceil(l2) + 1));
    for(c = lo, hi,
      u = vector(3, i, sgv[i]*(M[i,1]*a + M[i,2]*b + M[i,3]*c));
      if(vecmin(u) <= 0 || vecmax(u) > X, next);
      k = vecmax(u)^3; j = floor(log(xmax/k)/log(2)); if(j > J, j = J);
      tot[j+1]++;
      nu = a*zk[1] + b*zk[2] + c*zk[3];
      if(nfhilbert(F, nu, del) == 1, cnt[j+1]++))));
  my(c = 0, s = 0);
  forstep(j = J, 0, -1, c += cnt[j+1]; s += tot[j+1];
    my(xx = xmax/2^j*1.);
    print("K4 sg=", sg, " x=", xx, " lattice=", s, " (x/sqrt(d_F)=", precision(xx/sqrt(dF), 9), ") norms=", c, "  norms*sqrt(log x)*sqrt(d_F)/(beta x)=", precision(c*sqrt(log(xx))*sqrt(dF)/(beta*xx), 9))));
}
