// Enumerate monic reciprocal integer polynomials P of even degree d = 2g that can have
//   (mode 0) no real root and Mahler measure <= B   [roots: on |z|=1, or quadruples z, conj z, 1/z, 1/conj z]
//   (mode 1) Mahler measure <= B, no assumption on real roots
// by necessary conditions on the power sums S_k = sum of k-th powers of the roots (integers):
//   mode 0: |S_k| <= (d-4) + 4 cosh(k log(B)/2);   mode 1: |S_k| <= (d-2) + 2 cosh(k log B)
//   Cauchy-Schwarz: S_{2j} >= 2 S_j^2/d - T_{2j},  T_{2j} = sum |z|^{2j} <= (mode 0) (d-4)+4cosh(j log B); (mode 1) (d-2)+2cosh(2j log B)
// P = x^d + c1 x^(d-1) + ... + cg x^g + ... + c1 x + 1.  Only c1 >= 0 (x -> -x).  Arguments: g B mode c1lo c1hi Kmax
// Output: one line "c1 ... cg" per survivor of the tests for k <= Kmax.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define MAXK 400
int g,d,mode,Kmax; double B; long long bk[MAXK],T2[MAXK]; long long c[64],S[MAXK],a[130]; unsigned long long leaves=0,surv=0;
static inline int ok(int k){ long long s=S[k]; if(s>bk[k]||s<-bk[k]) return 0;
  if(k%2==0){ long long sj=S[k/2]; if((double)s*d < 2.0*(double)sj*(double)sj - (double)T2[k]*d - 1e-6) return 0; } return 1; }
void leaf(void){ leaves++; int j,k; for(j=0;j<=d;j++) a[j]=(j<=g)?c[j]:c[d-j];
  for(k=g+1;k<=Kmax;k++){ long long s=0; if(k<=d){ s=k*a[k]; for(j=1;j<k;j++) s+=a[j]*S[k-j]; } else { for(j=1;j<=d;j++) s+=a[j]*S[k-j]; }
    S[k]=-s; if(!ok(k)) return; }
  surv++; for(j=1;j<=g;j++) printf("%lld ",c[j]); printf("\n"); }
void rec(int k,long long lo1,long long hi1){ if(k>g){ leaf(); return; }
  long long R=0; int j; for(j=1;j<k;j++) R+=c[j]*S[k-j];   // S_k = -(k c_k + R)
  long long lo=(long long)ceil((-(double)bk[k]-(double)R)/k), hi=(long long)floor(((double)bk[k]-(double)R)/k);
  if(k==1){ if(lo<lo1) lo=lo1; if(hi>hi1) hi=hi1; }
  for(c[k]=lo;c[k]<=hi;c[k]++){ S[k]=-(k*c[k]+R); if(!ok(k)) continue; rec(k+1,lo1,hi1); } }
int main(int argc,char**argv){ g=atoi(argv[1]); B=atof(argv[2]); mode=atoi(argv[3]); long long lo1=atoll(argv[4]),hi1=atoll(argv[5]); Kmax=atoi(argv[6]);
  d=2*g; c[0]=1; S[0]=d; double L=log(B); int k;
  for(k=1;k<=Kmax;k++){ double b=(mode==0)?(d-4)+4*cosh(k*L/2):(d-2)+2*cosh(k*L); bk[k]=(long long)floor(b+1e-9);
     double t=(mode==0)?(d-4)+4*cosh(k*L/2):(d-2)+2*cosh(k*L); T2[k]=(long long)ceil(t-1e-9); } // T2[k] bounds sum |z|^k, k even
  rec(1,lo1,hi1); fprintf(stderr,"g=%d B=%g mode=%d c1 in [%lld,%lld] Kmax=%d leaves=%llu survivors=%llu\n",g,B,mode,lo1,hi1,Kmax,leaves,surv); return 0; }
