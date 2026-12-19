read("chain.gp"); OKC=0;SKIP=0;FAILC=0; CERT=0; PB=1500;
\\ deg K = 12: totally real sextic F (d_F = 300125, 371293); signatures with e + l = 6
run([y^6-y^5-7*y^4+2*y^3+7*y^2-2*y-1, y^6-y^5-5*y^4+4*y^3+6*y^2-3*y-1], 1, 25);
print("done OK=", OKC, " FAIL=", FAILC, " SKIP=", SKIP);
