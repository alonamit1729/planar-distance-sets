read("chain.gp"); read("fields.gp"); OKC=0;SKIP=0;FAILC=0; CERT=0;
\\ deg K = 8: quartic F with one complex place ((1,1,1), (2,0,1))
run(getf(["D4","S4"], 700, 1, 10), 1, 81);
run(getf(["D4","S4"], 700, 1, 3), 2, 250);
print("done OK=", OKC, " FAIL=", FAILC, " SKIP=", SKIP);
