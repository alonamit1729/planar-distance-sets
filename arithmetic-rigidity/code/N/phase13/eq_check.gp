\\ N phase 13: numerical sanity check of Theorem "Norms by type" (paper/dense-subsets-nc.tex, thm:EQ)
\\ in a case never tested before: a complex place of F (s = 1) and local conditions at finite primes.
\\ F = Q(theta), theta^3 = 2 (signature (1,1), h_F = 1, d_F = -108), K = F(sqrt(-3)) = Q(2^(1/3), omega),
\\ (e,l,s) = (1,0,1), h_K = 1, one ramified prime p_3 = (theta+1) (r = 1), a = O_K, n_0 = O_F.
\\ Count nu in O_F, 0 < rho_1(nu) <= lam, |rho_c(nu)| <= lam, nu in N(K^*) (global Hilbert symbol (nu,-3) = 1),
\\ and tabulate by: argument sector of rho_c(nu) (8 sectors), residue mod p_5 (inert in K, q = 5),
\\ valuation at p_2 = (theta) (inert in K), valuation and residue at p_3 (ramified).
\\ Not part of any proof. Run: gp -q eq_check.gp < /dev/null
default(realprecision, 19); default(parisize, 2000000000);
nf = nfinit(y^3-2); bF = bnfinit(y^3-2, 1); bK = bnfinit(polcompositum(y^3-2, y^2+3)[1], 1);
res(b) = 2^b.r1*(2*Pi)^b.r2*b.no*b.reg/(b.tu[1]*sqrt(abs(b.disc)));
L1 = res(bK)/res(bF);
p2 = idealprimedec(nf,2)[1]; p3 = idealprimedec(nf,3)[1];
P5 = idealprimedec(nf,5); p5 = if(P5[1].f==1, P5[1], P5[2]);
print("h_F=", bF.no, " h_K=", bK.no, " d_K=", bK.disc, " L(1,chi)=", L1);
print("local symbols (uniformiser,-3): p2 ", nfhilbert(nf, y, -3, p2), "  p5 ", nfhilbert(nf, nfbasistoalg(nf,p5.gen[2]), -3, p5), " (expect -1 = inert)");
\\ E = (1-1/3)^(-1) * prod over inert primes of F (1 - Np^-2)^(-1), primes of F above p <= 20000
E = 1.5;
{ forprime(p=2, 20000, if(p!=3, my(dec=idealprimedec(nf,p)); for(j=1,#dec, my(pr=dec[j], q=p^pr.f, inert);
   inert = if(p==2, 1, kronecker(-3,p)==-1 && pr.f%2==1); if(inert, E /= (1-1./q^2))))); }
beta = sqrt(L1*E/(Pi*res(bF)));
covol = sqrt(108.)/2;
print("E=", E, " beta_K=", beta, " covol(n_0)=", covol);
al = 2^(1/3); om = exp(2*Pi*I/3);
doit(lam) = { my(t=getwalltime(), tot=0, nrm=0, sec=vector(8), r5=vector(5), v2=vector(4), v3=vector(3), r3=vector(3), bad=0, A, B, C);
  A = ceil(lam)+1; B = ceil(lam/al)+1; C = ceil(lam/al^2)+1;
  for(a=-A, A, for(b=-B, B, for(c=-C, C,
    my(r1 = a+b*al+c*al^2, rc, nu, k);
    if(r1<=0 || r1>lam, next);
    rc = a+b*al*om+c*al^2*om^2; if(abs(rc)>lam, next);
    tot++;
    nu = a+b*y+c*y^2;
    if(nfhilbert(nf, nu, -3)!=1, next);
    nrm++;
    k = floor(arg(rc)/(Pi/4)); if(k<0, k+=8); sec[k+1]++;
    r5[(a+3*b+9*c)%5+1]++;
    k = idealval(nf, nu, p2); v2[min(k,3)+1]++;
    k = idealval(nf, nu, p3); v3[min(k,2)+1]++; if(k==0, r3[(a-b+c)%3+1]++);
  )));
  my(x=lam^3, pred=Pi*beta/covol*x/sqrt(log(x)));
  print("lam=", lam, " x=", x, " lattice points ", tot, " (expect ", Pi*x/covol, ")  norms ", nrm, "  prediction ", pred, "  ratio ", nrm/pred);
  print("  sectors (expect 1/8 each): ", sec/1./nrm);
  print("  residue mod p5 [0,1,2,3,4] (expect 1/25, then 6/25 = 0.24 each): ", r5/1./nrm);
  print("  v_p2 = 0,1,2,>=3 (expect 0.75, 0, 0.1875, 0.0625): ", v2/1./nrm);
  print("  v_p3 = 0,1,>=2 (expect 0.6667, 0.2222, 0.1111): ", v3/1./nrm, "   residues mod p3 [0,1,2] among v_p3=0 (expect all in class 1): ", r3);
  print("  time ms ", getwalltime()-t);
}
doit(30); doit(50); doit(80); doit(110); doit(160); doit(220);
quit
