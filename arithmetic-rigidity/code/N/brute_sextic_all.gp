\\ N phase 8: count ALL relative norms of O_K in the difference region (independent of the filling by U^1-translates):
\\ N_all(R) = #{nu in N_{K/F}(O_K \ 0): 0 < rho_1(nu) <= 4R^2, |rho_c(nu)| <= 4R^2},   K = F(sqrt(-3)), d_F = -87.
\\ Every U^1-orbit has a representative with |sigma_2 z|/|sigma_3 z| in [1/Lam2, Lam2] once Lam2 >= |lambda| (generator of U^1),
\\ so it suffices to enumerate |sigma_1 z| <= 2R, |sigma_2 z|, |sigma_3 z| <= 2R sqrt(Lam2) and keep |sigma_2 z sigma_3 z| <= 4R^2.
\\ Prediction (NC-A): N_all sqrt(log n)/n -> beta (4/pi)(16/pi) covol(O_K)/covol(O_F) = 16 m_K = 18.48,  n = #(O_K cap W).
default(realprecision, 38); default(parisize, 3500000000);
pol = x^6 - x^5 + 4*x^4 - 4*x^3 + 5*x^2 - 3*x + 1; bnf = bnfinit(pol, 1); nf = bnf.nf;
auts = nfgaloisconj(nf); rts = nf.roots; tau = 0; phys = 0;
{ for(a=1,#auts, if(auts[a]==x, next); for(j=1,#rts, if(abs(subst(auts[a],x,rts[j]) - conj(rts[j])) < 1e-20, tau=auts[a]; phys=j; break(2)))); }
Mm = nf[5][1]; n6 = 6; B = nf.zk;
\\ generator of U^1: units u with u*tau(u) = 1; print |sigma_j| of fundamental units and of eps/tau(eps)
{ my(fu = bnf.fu); for(i=1,#fu, my(u = fu[i], v = Mod(lift(u), pol)/Mod(subst(lift(u), x, tau), pol), ev = vector(3, j, abs(subst(lift(v), x, rts[j]))));
   print("unit ", i, ": |sigma_j(eps/tau eps)| = ", precision(ev, 9))); }
taub = vector(n6, i, nfalgtobasis(nf, nfgaloisapply(nf, tau, B[i])));
prodc = matrix(n6, n6, i, j, nfalgtobasis(nf, nfbasistoalg(nf, nfeltmul(nf, nfalgtobasis(nf,B[i]), taub[j]))));
Qf = vector(n6, k, matrix(n6, n6, i, j, (prodc[i,j][k] + prodc[j,i][k])/2));
G = nf.t2; oth = setminus([1,2,3], [phys]);
run(R, Lam2) = { my(S=List(), S2=List(), V, v, e, nn=0, a1, a2, a3);
  V = qfminim(G, 2*(4*R^2 + 8*R^2*Lam2) + 0.001, , 2)[3];
  for(c=1, #V, v = V[,c]; e = Mm*v; a1 = abs(e[phys]); a2 = abs(e[oth[1]]); a3 = abs(e[oth[2]]);
     if(a1 <= R && a2 <= R && a3 <= R, nn++);
     if(a1 > 2*R || a2*a3 > 4*R^2, next);
     my(key = vector(n6, k, qfeval(Qf[k], v))); listput(S, key);
     if(a2 <= 2*R && a3 <= 2*R, listput(S2, key)));
  nn = 2*nn + 1; S = Set(Vec(S)); S2 = Set(Vec(S2));
  printf("R=%.2f Lam2=%.2f n=%d  N_all=%d  N_all*sqrt(log n)/n = %.4f   D2=%d D2*sqrt(log n)/n=%.4f  (filled fraction %.3f)\n", R, Lam2, nn, #S, #S*sqrt(log(nn))/nn, #S2, #S2*sqrt(log(nn))/nn, #S2/#S); }
run(2.0, 2.2); run(2.0, 4.5); run(2.6, 2.2); run(3.2, 2.2); run(3.8, 2.2);
quit
