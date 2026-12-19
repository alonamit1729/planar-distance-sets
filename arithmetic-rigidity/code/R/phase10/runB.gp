read("chain.gp"); read("fields.gp"); OKC=0;SKIP=0;FAILC=0; CERT=0;
\\ deg K = 8: totally real quartic F (signatures (3,1,0) = boundary e = 3s+3, (2,2,0), (1,3,0))
run(getf(["C4","V4","D4","A4","S4"], 3000, 0, 10), 1, 81);
run(getf(["C4","V4","D4","A4","S4"], 3000, 0, 3), 2, 300);
print("done OK=", OKC, " FAIL=", FAILC, " SKIP=", SKIP);
