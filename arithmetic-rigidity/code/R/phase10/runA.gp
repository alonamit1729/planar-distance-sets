read("chain.gp"); read("fields.gp"); OKC=0;SKIP=0;FAILC=0;
\\ deg K = 4: real quadratic F ; deg K = 6: cubic F (totally real and complex)
run(apply(d -> if(d%4==1, y^2-y-(d-1)/4, y^2-d/4), [5,8,12,13,17,21,24,28,29,33,37,40,41]), 3, 60);
run(getf(["C3","S3"], 1000, 0, 8), 2, 80);
run(getf(["S3"], 400, 1, 10), 2, 60);
print("done OK=", OKC, " FAIL=", FAILC, " SKIP=", SKIP);
