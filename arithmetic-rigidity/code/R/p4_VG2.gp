\\ min of V_O(G) sqrt(log G) over ranges, Z[i] and Z[w]; double precision is enough
default(realprecision,19);
f(lat,lo,hi)={my(v=1.,m=10.,mG=0,c); forprime(p=2,hi, if(lat==1, if(p==2||p%4==1, v*=(1-1./p), v*=(1-1./p^2)), if(p==3||p%3==1, v*=(1-1./p), v*=(1-1./p^2))); if(p>=lo, c=v*sqrt(log(p)); if(c<m,m=c;mG=p))); [m,mG,v*sqrt(log(hi))]};
print("Z[i]  26..1e6: ",f(1,26,10^6)); print("Z[i]   3..1e6: ",f(1,3,10^6));
print("Z[w]  26..1e6: ",f(2,26,10^6)); print("Z[w]   3..1e6: ",f(2,3,10^6)); print("Z[w]  19..1e6: ",f(2,19,10^6));
print("Z[w] at 1e7: ",f(2,26,10^7)[3], "  Z[i] at 1e7: ", f(1,26,10^7)[3]);
