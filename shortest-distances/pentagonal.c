// Model sets of Z[zeta_5]: X = { v : |v|^2 <= P, |v*|^2 <= Q },  v = a0+a1 z+a2 z^2+a3 z^3.
// |v|^2 = x + y*phi, |v*|^2 = x + y*(1-phi), with x = A-B1, y = B1-B2 (integers).
// Prints n = |X| (counted with margins -eps and +eps) and an upper bound for the number of distances:
// the number of distinct (x,y) over all nonzero v with |v|^2 <= 4P+eps, |v*|^2 <= 4Q+eps.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static const double PHI=1.6180339887498948482;
int main(int argc,char**argv){
  double P=atof(argv[1]),Q=atof(argv[2]),eps=1e-6;
  long nlo=0,nhi=0,d=0;
  double T=4*P+4*Q+1; int Bd=(int)sqrt(T/1.25)+2;
  // bitmap over (x,y): 0<x<=? ; y range
  long X=(long)(4*P+4*Q)+4, Y=(long)((4*P+4*Q)/2.2)+4; // |y|=|nu-nu'|/sqrt5
  long W=2*Y+1; unsigned char*bm=calloc((size_t)((X+1)*W/8+2),1);
  if(!bm){fprintf(stderr,"mem\n");return 1;}
  for(int a0=-Bd;a0<=Bd;a0++)for(int a1=-Bd;a1<=Bd;a1++)for(int a2=-Bd;a2<=Bd;a2++){
    // Q4(a) = 2*sum a^2 - sum_{i<j} a_i a_j <= T  : quadratic in a3
    double s=a0+a1+a2, c=2.0*(a0*a0+a1*a1+a2*a2)-(a0*a1+a0*a2+a1*a2)-T;
    double disc=s*s-8*c; if(disc<0)continue;
    double r=sqrt(disc); int lo=(int)ceil((s-r)/4-1e-9), hi=(int)floor((s+r)/4+1e-9);
    for(int a3=lo;a3<=hi;a3++){
      long A=(long)a0*a0+(long)a1*a1+(long)a2*a2+(long)a3*a3;
      long B1=(long)a0*a1+(long)a1*a2+(long)a2*a3, B2=(long)a0*a2+(long)a1*a3+(long)a0*a3;
      long x=A-B1,y=B1-B2; double nu=x+y*PHI, nup=x+y*(1-PHI);
      if(nu<=P-eps&&nup<=Q-eps)nlo++;
      if(nu<=P+eps&&nup<=Q+eps)nhi++;
      if(nu<=4*P+eps&&nup<=4*Q+eps&&(x||y)){
        if(x<0||x>X||y<-Y||y>Y){fprintf(stderr,"range\n");return 1;}
        long k=x*W+(y+Y); if(!(bm[k>>3]>>(k&7)&1)){bm[k>>3]|=1<<(k&7);d++;}
      }
    }
  }
  printf("P=%.6f Q=%.6f n_lo=%ld n_hi=%ld d_upper=%ld  n-2d-2=%ld  ratio d*sqrt(log n)/n=%.4f\n",P,Q,nlo,nhi,d,nlo-2*d-2,d*sqrt(log((double)nlo))/nlo);
  return 0;
}
