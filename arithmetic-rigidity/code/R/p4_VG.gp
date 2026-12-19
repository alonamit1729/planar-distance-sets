\\ V(G) and the constant in Theorem S
V(G)={my(v=0.5); forprime(p=3,floor(G), if(p%4==1, v*=(1-1./p), v*=(1-1./p^2))); v};
b=0.76422365358922;
print("asymptotic: V sqrt(log G) -> ", 4*b*exp(-Euler/2)/sqrt(Pi)/(4*b^2), "   b*V/4*sqrt(logG) -> ", exp(-Euler/2)/sqrt(Pi)/4);
{forstep(G=26,60,1, v=V(G); print(G," V=",v,"  b*V/4*sqrt(log G)=",b*v/4*sqrt(log(G))))};
\\ minimum over G>=26 up to 10^7 of b V(G)/4 sqrt(log G): minimum occurs just at primes p=1 mod 4
{my(v=0.5,m=10,mG=0); forprime(p=3,10^7, if(p%4==1, v*=(1-1./p), v*=(1-1./p^2)); if(p>=26, c=b*v/4*sqrt(log(p)); if(c<m,m=c;mG=p))); print("min over primes 26<=G<=1e7: ",m," at G=",mG); print("value at 1e7: ", b*v/4*sqrt(log(10^7)))};
{my(v=0.5,m=10,mG=0); forprime(p=3,10^7, if(p%4==1, v*=(1-1./p), v*=(1-1./p^2)); if(p>=6.5, c=b*v/4*sqrt(log(p)); if(c<m,m=c;mG=p))); print("min over primes G>=6.5: ",m," at G=",mG)};
