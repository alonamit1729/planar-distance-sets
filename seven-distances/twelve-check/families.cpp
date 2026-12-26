// The flexible seven-point sets and the sliding point, searched exhaustively over F_p for many primes p.
// Usage: families COMPS.txt SLIDE.txt OUT.txt THREADS p1 p2 ...
//   COMPS.txt: curves.py output for the 60 flexible patterns; SLIDE.txt: the same for the three-distance patterns.
// For every value of the free coordinate t in F_p, all points of the curve over t are found from the projections, turned into
// seven points of the plane over F_p, and extended by five points with extend.hpp. Output: one line per 12-point pattern found:
//   number of primes, first prime, pattern
// SELFTEST=1 (environment) extends to 8 instead of 12 points only to count generic candidates.
#include "extend.hpp"
#include <cstring>
#include <fstream>
#include <sstream>
#include <iostream>
#include <thread>
#include <atomic>
#include <mutex>
#include <string>
#include <set>
struct Fp{ typedef uint32_t T; static T p; static vector<int32_t> rt; static vector<uint32_t> iv;
  static T add(T a,T b){T c=a+b;return c>=p?c-p:c;} static T sub(T a,T b){return a>=b?a-b:a+p-b;} static T mul(T a,T b){return (u64)a*b%p;} static T neg(T a){return a?p-a:0;} static T inv(T a){return iv[a];}
  static T one(){return 1;} static T nil(){return 0;} static bool zero(T a){return a==0;} static bool eq(T a,T b){return a==b;} static bool posdef(T,T){return true;}
  static int sqrt(T d,T,T*q){ if(d==0){q[0]=0;return 1;} if(rt[d]<0)return 0; q[0]=rt[d];q[1]=p-q[0];return 2;}
  static void set(T P){p=P; rt.assign(p,-1); for(u64 i=0;i<=p/2;i++)rt[i*i%p]=i; iv.assign(p,0); iv[1]=1; for(T i=2;i<p;i++)iv[i]=(u64)(p-p/i)*iv[p%i]%p;} };
Fp::T Fp::p; vector<int32_t> Fp::rt; vector<uint32_t> Fp::iv;
typedef Fp::T T;
struct Term{string c;int a,b;}; struct Comp{int i,k,dim,t;Pat c;vector<vector<Term>> P;};
static vector<Comp> read(const char*fn){ vector<Comp> R; ifstream f(fn); string s; while(getline(f,s)){ istringstream is(s); string w; is>>w; if(w=="comp"){Comp c; string p; is>>c.i>>p>>c.dim>>c.t; c.k=0; for(char x:p){c.c.push_back(x-'0');c.k=max(c.k,x-'0'+1);} c.P.resize(c.k); R.push_back(c);} else if(w=="poly"){int i;is>>i;Term t; while(is>>t.c>>t.a>>t.b)R.back().P[i].push_back(t);} } return R; }
static T modp(const string&s){ bool n=s[0]=='-'; u64 r=0; for(char c:s)if(c!='-')r=(r*10+(c-'0'))%Fp::p; return n?Fp::neg(r):r;}
struct PolyP{ vector<vector<T>> q; }; // q[b][a]
static bool rootsAt(const PolyP&f,T t,vector<T>&r){ int d=f.q.size()-1; vector<T> c(d+1); for(int b=0;b<=d;b++){T v=0; for(int a=(int)f.q[b].size()-1;a>=0;a--)v=Fp::add(Fp::mul(v,t),f.q[b][a]); c[b]=v;} while(d>=0&&!c[d])d--; r.clear(); if(d<0)return false; if(d==0)return true;
  if(d==1){r.push_back(Fp::mul(Fp::neg(c[0]),Fp::inv(c[1])));return true;} if(d==2){T h=Fp::sub(Fp::mul(c[1],c[1]),Fp::mul(4%Fp::p,Fp::mul(c[0],c[2])));T s[2];int n=Fp::sqrt(h,0,s);T i=Fp::inv(Fp::mul(2,c[2]));for(int j=0;j<n;j++)r.push_back(Fp::mul(i,Fp::sub(s[j],c[1])));return true;}
  for(T x=0;x<Fp::p;x++){ u64 v=c[d]; for(int b=d-1;b>=0;b--)v=(v*x+c[b])%Fp::p; if(!v)r.push_back(x);} return true;}
struct Hit{Shape s;set<T> primes;set<int> comps;};
int main(int ac,char**av){ auto A=read(av[1]),S=read(av[2]); int nt=atoi(av[4]); unordered_map<u64,vector<Hit>> H; mutex mu; map<int,long> gen; int NT=getenv("SELFTEST")?8:12;
  for(int ip=5;ip<ac;ip++){ Fp::set(atoi(av[ip])); T p=Fp::p; atomic<long> ks{0},flat{0},slid{0},hits{0}; long hb=0;
    auto record=[&](const Ext<Fp>&e,const vector<int>&ch,int ci){ hits++; auto P=e.with(ch); int n=P.size(); vector<T> v; Pat c; for(int j=1;j<n;j++)for(int i=0;i<j;i++){T d=e.pl.d2(P[i],P[j]);int f=findv<Fp>(v.data(),v.size(),d);if(f<0){f=v.size();v.push_back(d);}c.push_back(f);} Shape s=shape(c,n,true); lock_guard<mutex> g(mu); for(auto&h:H[s.h])if(isom(h.s,s,true)){h.primes.insert(p);h.comps.insert(ci);return;} H[s.h].push_back({s,{p},{ci}});};
    auto runcomp=[&](const Comp&C,bool slide,int ci){ vector<PolyP> F(C.k); for(int i=1;i<C.k;i++)for(auto&t:C.P[i]){auto&q=F[i].q; if((int)q.size()<=t.b)q.resize(t.b+1); if((int)q[t.b].size()<=t.a)q[t.b].resize(t.a+1,0); q[t.b][t.a]=modp(t.c);} 
      atomic<T> nx{0}; auto w=[&]{ T t; while((t=nx++)<(C.dim?p:1)){ vector<vector<T>> r(C.k); r[0]={1}; bool ok=true; for(int i=1;i<C.k&&ok;i++){ if(C.dim&&i==C.t){r[i]={t};} else {if(!rootsAt(F[i],t,r[i])){flat++;ok=false;} if(r[i].empty())ok=false;} } if(!ok)continue;
          vector<T> x(C.k,1); auto rec=[&](auto&&self,int i)->void{ if(i==C.k){ for(int a=0;a<C.k;a++){if(!x[a])return;for(int b=0;b<a;b++)if(x[a]==x[b])return;} Plane<Fp> pl; vector<Plane<Fp>::V> P; if(!place<Fp>(C.c,7,x,pl,P))return; Ext<Fp> e; if(!e.init(pl,P))return; ks++; e.candidates();
                if(!slide) e.search(NT-7,[&](const vector<int>&ch){record(e,ch,ci);});
                else if(e.axes.size()){ auto ax=e.axes[0]; // the axes are equivalent under the symmetry group of R_7, and of R_6 with its centre
                  atomic<T> ns{0}; vector<thread> th; auto w2=[&]{T s; while((s=ns++)<p){ auto Q=e.K; Q.push_back({Fp::add(ax[0].x,Fp::mul(s,ax[1].x)),Fp::add(ax[0].y,Fp::mul(s,ax[1].y))}); Ext<Fp> e2; if(!e2.init(e.pl,Q))continue; slid++; e2.candidates(); e2.search(NT-(int)Q.size(),[&](const vector<int>&ch){record(e2,ch,1000+C.i);}); } }; for(int i=0;i<nt;i++)th.emplace_back(w2); for(auto&q:th)q.join(); } return; }
              for(T v:r[i]){x[i]=v;self(self,i+1);} }; rec(rec,1); } };
      if(slide)w(); else {vector<thread> th; for(int i=0;i<nt;i++)th.emplace_back(w); for(auto&q:th)q.join();} };
    for(size_t c=0;c<A.size();c++){hb=hits;runcomp(A[c],false,A[c].i); (void)hb;} for(auto&C:S)runcomp(C,true,C.i);
    long nw=0,tot=0; for(auto&kv:H)for(auto&h:kv.second){tot++;if(h.primes.size()==1&&*h.primes.begin()==p)nw++;} printf("p=%u: %ld seven-point sets, %ld with a sliding point, vertical fibres %ld, hits %ld, patterns seen only here %ld, total %ld\n",p,ks.load(),slid.load(),flat.load(),hits.load(),nw,tot); fflush(stdout); }
  ofstream o(av[3]); for(auto&kv:H)for(auto&h:kv.second){ o<<h.primes.size()<<" "<<*h.primes.begin()<<" "; for(int x:h.s.c)o<<x; o<<" "; bool f=true; for(int c:h.comps){o<<(f?"":",")<<c;f=false;} o<<"\n";} }
