\\ Investigator C, phase 2.  Lower bound for the formula constant c_K over ALL quartic CM fields K.
\\ Run: gp -q quartic_bound.gp > quartic_bound.log
\\ c_K^2 = 4^(1-r) * 2*(4/Pi)^2 * d_F * sqrt(N disc_{K/F}) * hminus * E / (Pi * Q * w * h_F * R_F)   (g = 2)
\\      >= X_F * T(K) / (Q w),  X_F = 32 d_F/(Pi^3 h_F R_F),  T(K) = 4 prod_{p ram} t(p),
\\ t(p) = sqrt(N disc_p)/(4 (1 - 1/Np)) >= 1 unless p is odd with Np in {3,5,7,9,11,13}.
\\ Cases (Q <= 2 always): w = 2: T >= Tmin(F), Qw <= 4;  w = 4: K = F(i), ramified only above 2, T >= 4, Qw <= 8;
\\   w = 6: K = F(omega), ramified only above 3, T >= T3(F), Qw <= 12;
\\   w = 8, 10, 12: K = Q(zeta8), Q(zeta5), Q(zeta12): exact values 2.2186, 1.8085, 1.5514 (cK_formula.log).
default(realprecision, 30);
t(N) = min(1, sqrt(N)/(4*(1-1/N)));
{
my(worst = 10^9, worstd = 0, bad = 0, cnt = 0);
forstep (d = 5, 500, 1, if (!isfundamental(d), next); cnt++;
  my(hR = qfbclassno(d)*quadregulator(d), X = 32*d/(Pi^3*hR), Tmin = 4., T3 = 4., L);
  forprime (p = 3, 13, my(k = kronecker(d, p), tt);
    tt = if (k == 1, t(p)^2, k == 0, t(p), t(p^2));
    Tmin *= tt; if (p == 3, T3 *= tt));
  L = X*min(Tmin/4, min(4/8, T3/12));
  if (L < worst, worst = L; worstd = d);
  if (L < 1, bad++; printf("d_F=%d  hR=%.4f X=%.3f Tmin=%.3f T3=%.3f  L=%.4f  <1 !\n", d, hR, X, Tmin, T3, L));
  if (d <= 60, printf("d_F=%d  hR=%.4f X=%.3f Tmin=%.3f T3=%.3f  lower bound for c_K^2: %.4f\n", d, hR, X, Tmin, T3, L)));
printf("fundamental d_F in [5,500]: %d fields, %d with bound < 1; smallest bound %.4f at d_F=%d\n", cnt, bad, worst, worstd);
\\ tail d_F > 500: h R <= sqrt(d)(log d + 2)/4 (Hua), Tmin >= 4*(t(3)t(5)t(7)t(11)t(13))^2, so
my(c0 = 4*(t(3)*t(5)*t(7)*t(11)*t(13))^2/4, m = min(c0, min(1/2, 4*t(3)^2/12)));
printf("universal min(Tmin/4, 1/2, T3/12) >= %.5f;  tail bound at d=500: %.4f (increasing in d)\n", m, m*32*4*sqrt(500)/(Pi^3*(log(500)+2)));
}
quit
