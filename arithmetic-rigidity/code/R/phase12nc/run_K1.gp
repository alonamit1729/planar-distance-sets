name="K1"; D=13; del=Mod((1+y)^2/4-4, y^2-13); xmax=2^25; tlist=[1.0, 1.7, 3.0];
\\ R phase 12: count nu in N(K^x) cap O_F in signed boxes E(X,sg), X=(sqrt(x) t, sqrt(x)/t), K=F(sqrt(del)), F=Q(sqrt D).
\\ h_K=1 in all test fields, so N(K^x) cap O_F = N(O_K) (G = J/P_1 is trivial) : A = A'.
\\ usage: set D, del (polynomial in y), xmax, tlist, name before reading this file.
default(parisize, 400000000);
F = nfinit(y^2 - D);
sD = sqrt(D);
w = if(D%4==1, (1+y)/2, y);
\\ Euclidean place: where del < 0
dp = subst(lift(del), y, sD); dm = subst(lift(del), y, -sD);
if(dp < 0 && dm > 0, sE = 1, if(dp > 0 && dm < 0, sE = -1, error("signature")));
wE = if(D%4==1, (1+sE*sD)/2, sE*sD); wL = if(D%4==1, (1-sE*sD)/2, -sE*sD);
J = 16;
{
foreach(tlist, t,
  forstep(sg = 1, -1, -2,
    my(cnt = vector(J+1), tot = vector(J+1), X1 = sqrt(xmax)*t, X2 = sqrt(xmax)/t, b0, b1, lo, hi, u, v, k, j);
    \\ u = a + b wE in (0,X1], v = a + b wL, sg*v in (0,X2];  b = (u-v)/(wE-wL)
    b0 = (0 - if(sg>0, X2, 0))/(wE-wL); b1 = (X1 - if(sg>0, 0, -X2))/(wE-wL);
    if(b0 > b1, [b0,b1] = [b1,b0]);
    for(b = floor(b0)-1, ceil(b1)+1,
      \\ a in (-b wE, X1 - b wE] and a + b wL in sg*(0,X2]
      lo = -b*wE; hi = X1 - b*wE;
      if(sg > 0, lo = max(lo, -b*wL); hi = min(hi, X2 - b*wL), lo = max(lo, -X2 - b*wL); hi = min(hi, -b*wL));
      for(a = floor(lo)-1, ceil(hi)+1,
        u = a + b*wE; v = sg*(a + b*wL);
        if(u <= 0 || v <= 0 || u > X1 || v > X2, next);
        k = max(u/t, v*t)^2;   \\ nu in box(x) iff k <= x
        j = floor(log(xmax/k)/log(2)); if(j > J, j = J);
        tot[j+1]++;
        if(nfhilbert(F, a + b*w, del) == 1, cnt[j+1]++)));
    \\ cumulative: box x_j = xmax/2^j contains classes j' >= j
    my(c = 0, s = 0);
    forstep(j = J, 0, -1, c += cnt[j+1]; s += tot[j+1];
      print(name, " t=", t, " sg=", sg, " x=", xmax/2^j*1., " lattice=", s, " norms=", c))));
}
