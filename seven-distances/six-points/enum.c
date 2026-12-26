/* all partitions of the 15 edges of K6 into exactly 7 classes up to S6: the lexicographically least restricted-growth string of each orbit */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static int P[720][15],np=0,E[15][2]; static signed char c[15]; static long cnt=0,lab=0,hist[8],hl[8]; static int S,NS; static FILE*o;
static int id(int a,int b){for(int k=0;k<15;k++)if((E[k][0]==a&&E[k][1]==b)||(E[k][0]==b&&E[k][1]==a))return k;return -1;}
static int ms(void){int m=9;for(int v=0;v<6;v++){int s=0;for(int k=0;k<15;k++)if(E[k][0]!=v&&E[k][1]!=v)s|=1<<c[k];int n=__builtin_popcount(s);if(n<m)m=n;}return m;}
static int canon(int*orb){int st=0;for(int q=0;q<720;q++){signed char m[8];memset(m,-1,8);int n=0,r=0;for(int k=0;k<15;k++){int x=c[P[q][k]];if(m[x]<0)m[x]=n++;int y=m[x];if(y!=c[k]){r=y<c[k]?-1:1;break;}}if(r<0)return 0;if(r==0)st++;}*orb=720/st;return 1;}
static void rec(int k,int n){if(k==15){if(n!=7)return;int orb;if(canon(&orb)){cnt++;lab+=orb;int m=ms();hist[m]++;hl[m]+=orb;for(int i=0;i<15;i++)fputc('0'+c[i],o);fprintf(o," %d %d\n",m,720/orb);}return;}
 if(n+15-k<7)return; static long pre=0; if(k==7&&(pre++%NS)!=S)return;
 for(int x=0;x<=n&&x<7;x++){c[k]=x;rec(k+1,n+(x==n));}}
int main(int a,char**v){S=atoi(v[1]);NS=atoi(v[2]);o=fopen(v[3],"w");int k=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){E[k][0]=i;E[k][1]=j;k++;}
 int p[6];for(p[0]=0;p[0]<6;p[0]++)for(p[1]=0;p[1]<6;p[1]++)for(p[2]=0;p[2]<6;p[2]++)for(p[3]=0;p[3]<6;p[3]++)for(p[4]=0;p[4]<6;p[4]++)for(p[5]=0;p[5]<6;p[5]++){int s=0;for(int i=0;i<6;i++)s|=1<<p[i];if(s!=63)continue;for(int e=0;e<15;e++)P[np][e]=id(p[E[e][0]],p[E[e][1]]);np++;}
 rec(0,0);printf("%ld %ld |",cnt,lab);for(int i=2;i<8;i++)printf(" %d:%ld(%ld)",i,hist[i],hl[i]);puts("");}
