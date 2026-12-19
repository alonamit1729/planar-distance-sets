\\ N phase 8: brute-force check of the constant formula at a complex place of F (signature (e,l,s) = (1,0,1)).
\\ K = F(sqrt(-3)), F complex cubic of discriminant -87 (the sextic field of smallest m_K found, m_K = 1.1549, c_box = 16 m_K = 18.48).
\\ Window W: |sigma_1 z| <= R (physical disc), |sigma_2 z|, |sigma_3 z| <= R (the two complex places above the complex place of F).
\\ D2 = #{N_{K/F}(z): z in O_K cap 2W, z != 0};  n = #(O_K cap W).  Predicted limit of D2 sqrt(log n)/n: 16 m_K.
default(realprecision, 38); default(parisize, 3000000000);
pol = x^6 - x^5 + 4*x^4 - 4*x^3 + 5*x^2 - 3*x + 1; nf = nfinit(pol);
\\ complex conjugation tau: the automorphism s with sigma_j(s(x)) = conj(sigma_j(x)) for the physical embedding j
auts = nfgaloisconj(nf); rts = nf.roots; tau = 0; phys = 0;
{ for(a=1,#auts, if(auts[a]==x, next); for(j=1,#rts, if(abs(subst(auts[a],x,rts[j]) - conj(rts[j])) < 1e-20, tau=auts[a]; phys=j; break(2)))); }
print("tau = ", tau, "  physical embedding index ", phys, "  number of automorphisms ", #auts);
Mm = nf[5][1];  \\ 3 x 6 complex embedding matrix
\\ quadratic forms for N(z) = z * tau(z) in the integral basis
B = nf.zk; n6 = 6;
taub = vector(n6, i, nfalgtobasis(nf, nfgaloisapply(nf, tau, B[i])));
prodc = matrix(n6, n6, i, j, nfalgtobasis(nf, nfbasistoalg(nf, nfeltmul(nf, nfalgtobasis(nf,B[i]), taub[j]))));
Qf = vector(n6, k, matrix(n6, n6, i, j, (prodc[i,j][k] + prodc[j,i][k])/2));
G = nf.t2;  \\ T2 Gram matrix: sum over all 6 embeddings |sigma z|^2 = 2 * sum over 3 places
run(R) = { my(cnt=0, S=List(), L, v, e, nn=0, rad2, V, ok);
  \\ W: all three |sigma_j z| <= R  => T2(z) <= 6 R^2 ; 2W: T2 <= 24 R^2
  V = qfminim(G, 24*R^2 + 0.001, , 2)[3];
  for(c=1, #V, v = V[,c]; e = Mm*v; ok = 1; for(j=1,3, if(abs(e[j]) > 2*R, ok=0; break)); if(!ok, next);
     cnt++; listput(S, vector(n6, k, qfeval(Qf[k], v)));
     ok = 1; for(j=1,3, if(abs(e[j]) > R, ok=0; break)); if(ok, nn++));
  nn = 2*nn + 1; S = Set(Vec(S));
  printf("R=%.2f n=%d |2W|=%d D2=%d  D2*sqrt(log n)/n = %.4f   D2/n=%.4f\n", R, nn, 2*cnt+1, #S, #S*sqrt(log(nn))/nn, #S/nn); }
run(2.0); run(2.6); run(3.2); run(3.8);
quit
