\\ Phase 4, Theorem C: the elementary numbers quoted in the proof.   Run: gp -q p4_table.gp > p4_table.log
default(realprecision, 19);
tp(N) = N^(3/2)/(2*(N-1));       \\ t'(p) = sqrt(Np)/(2(1-1/Np)) for an odd ramified prime (discriminant exponent 1)
{
print("t'(N) for odd N = 3,5,7,9,11,13: ", vector(6, i, my(N=[3,5,7,9,11,13][i]); round(tp(N)*10^4)/10^4.), ";  primes above 2: N^2/(2(N-1)) >= 2 (N=2: 2, N=4: 8/3)");
my(c1 = 3*sqrt(3)/(4*Pi));
printf("3 sqrt3/(4 pi) = %.5f,  8/pi = %.5f\n", c1, 8/Pi);
print("g | threshold 3sqrt3/(4pi) (8/pi)^g | all w with phi(w) | 2g (w even) | w above threshold (need direct treatment)");
for (g = 1, 12, my(th = c1*(8/Pi)^g, ws = [], ex = []);
  forstep (w = 2, 8*g^2, 2, if ((2*g) % eulerphi(w) == 0, ws = concat(ws, w); if (w >= th, ex = concat(ex, w))));
  printf("%2d | %10.3f | %Ps | %Ps\n", g, th, ws, ex));
print("for g >= 8: threshold/(8 g^2) at g = 8, 9, 10: ", vector(3, i, my(g = 7+i); round(1000*c1*(8/Pi)^g/(8*g^2))/1000.), " (increasing), and w <= 2 phi(w)^2 <= 8 g^2");
\\ check w <= 2 phi(w)^2 numerically
my(bad = 0); for (w = 1, 10^5, if (w > 2*eulerphi(w)^2, bad++)); print("w <= 2 phi(w)^2 for all w <= 10^5: ", bad == 0);
\\ min over L of Psi(L) = exp(L/2) (2(g-1)/(e L))^(g-1) is 1 at L = 2(g-1): check on a grid
for (g = 2, 6, my(m = 10.); forstep (L = 0.5, 60, 0.01, m = min(m, exp(L/2)*(2*(g-1)/(exp(1)*L))^(g-1))); printf("g=%d: min_L sqrt(d)/(e log d/(2(g-1)))^(g-1) = %.6f\n", g, m));
\\ g = 2: Psi' = sqrt(d)/L(1,chi_d) = d/(2 h R)
my(m = 10., md = 0, mx = -10., cnt = 0);
forstep (d = 5, 10^5, 1, if (!isfundamental(d), next); cnt++; my(L1 = 2*qfbclassno(d)*quadregulator(d)/sqrt(d));
  if (sqrt(d)/L1 < m, m = sqrt(d)/L1; md = d); mx = max(mx, L1 - log(d)/2));
printf("real quadratic, %d fundamental d <= 10^5: min sqrt(d)/L(1,chi_d) = %.4f at d = %d;  max (L(1,chi_d) - (1/2) log d) = %.4f\n", cnt, m, md, mx);
printf("bound from L(1,chi) <= (log d + 0.0462)/2:  inf_d 2 sqrt(d)/(log d + 0.0462) = %.4f\n", exp(1 - 0.0231));
printf("quartic: w=2: %.4f Psi', w=4: %.4f Psi', w=6: %.4f Psi';  with Psi' >= 2.656: %.3f, %.3f, %.3f\n",
  3*sqrt(3)/2/4*(8/Pi)^2/Pi, 4/8*(8/Pi)^2/Pi, 3*sqrt(3)/2/12*(8/Pi)^2/Pi, 3*sqrt(3)/2/4*(8/Pi)^2/Pi*2.656, 4/8*(8/Pi)^2/Pi*2.656, 3*sqrt(3)/2/12*(8/Pi)^2/Pi*2.656);
printf("sextic: w=2,4,6: c_K^2 >= %.4f, %.4f, %.4f\n", c1*(8/Pi)^3/2, c1*(8/Pi)^3/4, c1*(8/Pi)^3/6);
printf("imaginary quadratic: (8/pi^2) t'(7) = %.4f, (8/pi^2) t'(3) t'(5) = %.4f, (8/pi^2)*2 = %.4f\n", 8/Pi^2*tp(7), 8/Pi^2*tp(3)*tp(5), 16/Pi^2);
}
quit
