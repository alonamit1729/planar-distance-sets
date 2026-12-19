\\ R phase 17: independent test of N-phase16 (Lemma 16.A/B, Thm 16.1, 16.2) and of (2.3), Lemma 9.5 at l=0.
\\ K = F(sqrt(d)), F = Q[y]/f, d in F negative at >= 1 real place. tau: sqrt(d) -> -sqrt(d).
default(realprecision, 50);
proc(f, d, name, cert=0, NB=2) = {
  my(F,eq,P,a,k,tau,K,zs,n,e,l,s,reps,fu,w,zeta,A,ker,rk,logm,Lam,covol,vals,minPhi,maxdev,
     hK,RK,dK,hF,RF,dF,rhoF,rhoK,Nd,dd,fa,r,tprod,Eram,Ein,R,m2,rhs23,Psi,b95,rr,cc,b161,kap2,b162,g,tz,z,kind,Np,pd,ab,cnt,x0,Phi,nrm,certs);
  F = bnfinit(f,1); g = poldegree(f);
  eq = rnfequation(F, x^2 - d, 1); P = eq[1]; a = eq[2]; k = eq[3];
  tau = Mod(2*k*lift(a) - x, P);
  if (subst(lift(tau), x, tau) != Mod(x,P), error("tau not involution"));
  K = bnfinit(P,1); certs = "no";
  if (cert, if (bnfcertify(K) && bnfcertify(F), certs = "yes"));
  zs = polroots(P); n = #zs; e = 0; l = 0; s = 0; reps = List(); my(used = vector(n));
  for (j=1, n, if (!used[j],
    z = zs[j]; tz = subst(lift(tau), x, z);
    my(orbit = [z, tz, conj(z), conj(tz)]);
    for (i=1, n, for (q=1, 4, if (abs(zs[i]-orbit[q]) < 1e-20, used[i] = 1)));
    if (abs(imag(z)) < 1e-20, l++; kind = 1,
        if (abs(tz - conj(z)) < 1e-20, e++; kind = 0,
        s++; kind = 2));
    listput(reps, [z, kind])));
  if (e + l + 2*s != g, error("signature mismatch"));
  fu = K.fu; w = K.tu[1]; zeta = K.tu[2];
  A = matrix(#fu, #fu, i, j, bnfisunit(K, fu[j]*subst(lift(fu[j]), x, tau))[i]);
  ker = matkerint(A); rk = matsize(ker)[2];
  if (rk != l + s, error("rank"));
  \\ complex values of basis v_k of U^1/torsion at representative embeddings
  my(val = (u, z) -> subst(lift(u), x, z));
  my(nonE = select(t -> t[2] > 0, Vec(reps)), Eu = select(t -> t[2] == 0, Vec(reps)));
  my(allr = concat(Eu, nonE));
  my(V = matrix(#allr, rk, i, j, prod(q=1, #fu, val(fu[q], allr[i][1])^ker[q,j])));
  my(Z = vector(#allr, i, val(zeta, allr[i][1])));
  for (i=1, e, for (j=1, rk, if (abs(abs(V[i,j])-1) > 1e-15, error("not on circle"))));
  Lam = matrix(rk, rk, i, j, log(abs(V[e+i, j]))); covol = if (rk, abs(matdet(Lam)), 1);
  \\ Lemma 16.B on u = zeta^j prod v^n, |n_i| <= NB
  minPhi = 1e100; maxdev = 0; cnt = 0;
  forvec (nn = vector(rk, i, [-NB, NB]), for (j=0, w-1,
    if (nn == vector(rk) && j == 0, next);
    Phi = 1.; 
    for (i=1, #allr, x0 = Z[i]^j * prod(q=1, rk, V[i,q]^nn[q]);
      ab = abs(x0-1)^2/abs(x0);
      Phi *= if (allr[i][2] == 2, ab, sqrt(ab)));
    nrm = Phi^2; cnt++;
    if (nrm < 1e12, maxdev = max(maxdev, abs(nrm - round(nrm))));
    minPhi = min(minPhi, Phi)));
  \\ m_K^2 from phase 8 (1.1)
  hK = K.no; RK = K.reg; dK = K.disc; hF = F.no; RF = F.reg; dF = F.disc;
  rhoF = 2^(e+l)*(2*Pi)^s*hF*RF/(2*sqrt(abs(dF)));
  rhoK = 2^(2*l)*(2*Pi)^(e+2*s)*hK*RK/(w*sqrt(abs(dK)));
  Nd = abs(dK)/dF^2;
  dd = rnfdisc(F, x^2 - d)[1]; fa = idealfactor(F, dd); r = matsize(fa)[1];
  if (idealnorm(F, dd) != Nd, error("Nd"));
  tprod = 1.; Eram = 1.;
  for (i=1, r, Np = idealnorm(F, fa[i,1]); tprod *= sqrt(Np^fa[i,2])/(2*(1-1/Np)); Eram *= 1/(1-1/Np));
  R = rnfinit(F, x^2 - d); Ein = 1.;
  forprime (p=2, 150, pd = idealprimedec(F, p);
    for (i=1, #pd, if (idealval(F, dd, pd[i]) == 0 && #rnfidealprimedec(R, pd[i]) == 1, Ein *= 1/(1-idealnorm(F,pd[i])^(-2)))));
  m2 = 4^(1-r)*(rhoK/rhoF)*Eram*Ein/(Pi*rhoF) * (2/Pi)^(2*e)*4^(-l)*(2*Pi)^(-2*s)*abs(dF)*Nd;
  Psi = sqrt(abs(dF))/rhoF;
  rhs23 = 2/(Pi*w)*(8/Pi)^e*2^(-l)*(2*Pi)^(-s)*tprod*Psi*2^s*covol;
  b95 = (1/2)*(6/Pi)^(e+l)*(72/Pi^3)^s;
  if (l+s > 0,
    my(t = 2^(-e/(l+s))); cc = 2*asinh(t/2); rr = asinh(sqrt(t)/2);
    b161 = w*2^(-e)*(cc/2)^l*(rr^2/2)^s,
    b161 = w*6^(-e));
  kap2 = 4^l*36^s*m2;
  b162 = if (l == 0 && s >= 1, tprod/Pi*(24/Pi^2)^e*(1296*rr^2/Pi^4)^s, 0);
  printf("%s | (e,l,s)=(%d,%d,%d) w=%d r=%d cert=%s | covol=%.6f b16.1=%.6f ratio=%.3f | minPhi=%.6f (n=%d, int dev %.1e) | m2=%.4f (2.3)rhs=%.4f ratio=%.3f | Psi/b9.5=%.3f | kap2=%.3f b16.2=%.4f ratio=%.2f\n",
    name, e, l, s, w, r, certs, covol, b161, covol/b161, minPhi, cnt, maxdev, m2, rhs23, m2/rhs23, Psi/b95, kap2, b162, if(b162, kap2/b162, 0));
  [e,l,s,w,covol/b161,minPhi,m2/rhs23,Psi/b95,if(b162, kap2/b162, 0)];
}
