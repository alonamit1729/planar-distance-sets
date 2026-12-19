read("chain.gp"); OKC=0;SKIP=0;FAILC=0; CERT=0; PB=2000;
\\ deg K = 10: quintic F, all signatures, smallest |disc| among monic quintics with coefficients in [-3,3] (first coefficient in [-1,0])
small5(r2, n) = { my(L = List(), p, D, perm, seen = Map(), d);
  forvec(c = [[-1,0],[-5,3],[-5,5],[-4,4],[-1,1]], p = y^5 + c[1]*y^4 + c[2]*y^3 + c[3]*y^2 + c[4]*y + c[5];
    if(!polisirreducible(p), next); if(polsturm(p) != 5 - 2*r2, next); d = nfdisc(p); if(mapisdefined(seen, d), next); mapput(seen, d, 1); listput(L, [abs(d), p]));
  L = vecsort(Vec(L)); vector(min(n, #L), i, L[i][2]) };
L0 = small5(0, 3); print(L0, apply(nfdisc, L0)); run(L0, 1, 45);
L1 = small5(1, 3); print(L1, apply(nfdisc, L1)); run(L1, 1, 45);
L2 = small5(2, 3); print(L2, apply(nfdisc, L2)); run(L2, 1, 45);
print("done OK=", OKC, " FAIL=", FAILC, " SKIP=", SKIP);
