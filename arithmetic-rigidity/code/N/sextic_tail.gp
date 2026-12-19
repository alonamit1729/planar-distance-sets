\\ N phase 8: analytic tails for sextic_proof2 (Louboutin: rho_F <= (e log|d_F|/4)^2 for cubic F).
\\ KIND=1 (complex cubic):  X = 2 Pi sqrt(d)/rho_F;  |t_c| >= tau(d), (2+tau)^4 4 tau^2 = d;  |lambda| >= tau - 1
\\   f1(d) = 0.0693 log(tau-1) 2 Pi sqrt(d) / (6 (e log d/4)^2)
\\ KIND=0 (totally real cubic): X = 4 sqrt(d)/rho_F
\\   type (2,1,0): |t_3| >= (d/16)^(1/4) - 2:  f2(d) = 0.1088 log((d/16)^(1/4) - 3) 4 sqrt(d)/(e log d/4)^2
\\   type (1,2,0): max(|t_2|,|t_3|) >= tau(d): f3(d) = 0.02402 log(tau-1)^2 4 sqrt(d)/(e log d/4)^2
tau(d) = solve(t=1, 10^8, (2+t)^4*4*t^2 - d);
f1(d) = 0.0693*log(tau(d)-1)*2*Pi*sqrt(d)/(6*(exp(1)*log(d)/4)^2);
f2(d) = 0.1088*log((d/16)^(1/4)-3)*4*sqrt(d)/(exp(1)*log(d)/4)^2;
f3(d) = 0.02402*log(tau(d)-1)^2*4*sqrt(d)/(exp(1)*log(d)/4)^2;
foreach([215000, 400000, 900000, 10^6, 2*10^6, 10^7, 10^9, 10^12], d, printf("d=%d tau=%.4f f1=%.4f f2=%.4f f3=%.4f\n", d, tau(d), f1(d), f2(d), f3(d)));
\\ monotonicity check on a grid
{ my(ok=1); forstep(k=0, 200, 1, my(d=10^6*1.1^k, d2=d*1.1); if(f1(d2)<f1(d), ok=0)); print("f1 increasing on the grid [1e6, 1e6*1.1^200]: ", ok);
  ok=1; forstep(k=0, 200, 1, my(d=4*10^5*1.1^k, d2=d*1.1); if(f2(d2)<f2(d) || f3(d2)<f3(d), ok=0)); print("f2, f3 increasing on the grid from 4e5: ", ok); }
quit
