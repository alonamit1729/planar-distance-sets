\\ N phase 8: for real quadratic F: X(F) = d_F/(h_F R_F), and lambda_min(F) = least lambda>1 with t = lambda+1/lambda in O_F, t>2, |t'|<2
\\ (least possible generator of U^1 for a quartic non-CM K over F).  Then the rigorous lower bound
\\ m_K^2 >= 1.6875 * log(lambda_min) * X(F) / Pi^2.
default(realprecision, 30);
lammin(d) = { my(best=10.^9, s=sqrt(d), t, tc); for(f=1, 8, for(p=-40, 40, if((p - f*d) % 2 != 0 && d%4==1, next); if(d%4==0 && p%2!=0, next);
   t=(p+f*s)/2; tc=(p-f*s)/2; if(t>2 && abs(tc)<2, best=min(best,t)); )); (best+sqrt(best^2-4))/2; }
{ my(mn=10.^9, mnb=10.^9, arg, argb);
  forstep(d=5, 139, 1, if(!isfundamental(d), next); my(q=quadclassunit(d), X=d/(q.no*q.reg), lm=lammin(d), b=1.6875*log(lm)*X/Pi^2, hua=4*sqrt(d)/(log(d)+2));
    if(d<140, printf("d=%4d h=%d R=%.4f X=%.3f hua=%.3f lam_min=%.4f  m_K^2 >= %.4f  m_K >= %.4f\n", d, q.no, q.reg, X, hua, lm, b, sqrt(b)));
    if(X<mn, mn=X; arg=d); if(b<mnb, mnb=b; argb=d));
  print("min X(F) over d<140: ", mn, " at d=", arg);
  print("min bound m_K^2 over d<140: ", mnb, " at d=", argb, "  m_K >= ", sqrt(mnb)); }
quit
