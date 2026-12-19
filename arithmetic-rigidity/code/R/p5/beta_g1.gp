\\ Reviewer: beta_K and c_K for imaginary quadratic fields, independent formula
default(realprecision,30);
bet(D)={my(fa=factor(abs(D))[,1], r=#fa, h=qfbclassno(D), w=if(D==-3,6,if(D==-4,4,2)), L=2*Pi*h/(w*sqrt(abs(D))), E=1.);
 for(i=1,r,E*=1/(1-1/fa[i]));
 forprime(p=2,10^7,if(kronecker(D,p)==-1,E*=1/(1-1./p^2)));
 my(b=2.^(1-r)*sqrt(L*E/Pi)); [r,h,b,sqrt(L*E/Pi),b*(2/Pi)*sqrt(abs(D))]}
{my(v=[-3,-4,-7,-8,-11,-15,-20,-23,-56,-47]); for(i=1,#v,my(t=bet(v[i])); printf("D=%d r=%d h=%d beta=%.6f  b(S-type)=%.6f  c_K=%.6f\n",v[i],t[1],t[2],t[3],t[4],t[5]))}
quit
