// Real seven-point sets (output of solve.py, as text) -> all 12-point sets with at most 7 distances obtained by adding candidates.
// Usage: rigid K.txt OUT.txt [threads] [N]   line of K.txt: index pattern x_0 x_1 ...
#include "extend.hpp"
#include <quadmath.h>
#include <cstring>
#include <fstream>
#include <sstream>
#include <iostream>
#include <thread>
#include <atomic>
#include <mutex>
typedef __float128 Q;
static const Q TOL=1e-16Q; // inputs have 60 digits, arithmetic 33; genuine differences are far larger (the smallest is reported)
struct Real{ typedef Q T; static thread_local double low,high,dlow,dhigh; // sizes met on both sides of the two tolerances
  static T add(T a,T b){return a+b;} static T sub(T a,T b){return a-b;} static T mul(T a,T b){return a*b;} static T neg(T a){return -a;} static T inv(T a){return 1/a;} static T one(){return 1;} static T nil(){return 0;}
  static bool zero(T a){ Q f=fabsq(a); if(f<TOL){ if(f>low)low=(double)f; return true;} if(f<high)high=(double)f; return false;} static bool eq(T a,T b){return zero(a-b);} static bool posdef(T A,T det){return A>0&&det>0;}
  static int sqrt(T d,T scale,T*q){ (void)scale; Q f=fabsq(d); if(f<1e-22Q&&f>dlow)dlow=(double)f; if(f>=1e-22Q&&f<dhigh)dhigh=(double)f; if(f<1e-22Q){q[0]=0;return 1;} if(d<0)return 0; q[0]=sqrtq(d);q[1]=-q[0];return 2;} };
thread_local double Real::low=0,Real::high=1,Real::dlow=0,Real::dhigh=1;
int main(int ac,char**av){ int nt=ac>3?atoi(av[3]):4,N=ac>4?atoi(av[4]):12; struct In{int i;Pat c;vector<Q>x;int n;}; vector<In> in; ifstream f(av[1]); string s; while(getline(f,s)){ istringstream is(s); In a; string p,t; is>>a.i>>p; for(char c:p)a.c.push_back(c-'0'); a.n=2; while(a.n*(a.n-1)/2<(int)p.size())a.n++; while(is>>t)a.x.push_back(strtoflt128(t.c_str(),0)); in.push_back(a);}
  // decreasing work first is not needed: dynamic scheduling
  struct Rec{Shape s;vector<Q> v;int from;}; unordered_map<u64,vector<Rec>> found; mutex mu; atomic<size_t> next{0}; atomic<long> planar{0},cands{0},hits{0},maxc{0}; vector<string> slide; double glow=0,ghigh=1,gdl=0,gdh=1; map<int,long> byd;
  unordered_map<u64,vector<Shape>> cls[MAXD+1]; long classes[MAXD+1]={0}; vector<string> withsets;
  auto work=[&]{ size_t t; while((t=next++)<in.size()){ In&a=in[t]; Plane<Real> pl; vector<Plane<Real>::V> p; if(!place<Real>(a.c,a.n,a.x,pl,p))continue; planar++; Ext<Real> e; if(!e.init(pl,p))continue; {lock_guard<mutex> g(mu); byd[e.D.size()]++;} e.candidates(); cands+=e.C.size(); {long c=e.C.size(),m=maxc; while(c>m&&!maxc.compare_exchange_weak(m,c));}
      auto report=[&](const Ext<Real>&e,const vector<int>&ch){ hits++; auto P=e.with(ch); int n=P.size(); vector<Q> v; vector<Q> all; for(int j=1;j<n;j++)for(int i=0;i<j;i++){Q d=e.pl.d2(P[i],P[j]);all.push_back(d);if(findv<Real>(v.data(),v.size(),d)<0)v.push_back(d);} sort(v.begin(),v.end()); Pat c; for(auto d:all)c.push_back(findv<Real>(v.data(),v.size(),d)); Q m=v[0]; for(auto&d:v)d/=m; Shape s=shape(c,n,false); u64 h=s.h; for(auto d:v)h=mix(h+(u64)(d*1e6Q+0.5Q));
          lock_guard<mutex> g(mu); for(int dh=0;dh<1;dh++)for(auto&r:found[h]){ bool same=r.v.size()==v.size(); for(size_t i=0;same&&i<v.size();i++)same=fabsq(r.v[i]-v[i])<1e-12Q; if(same&&isom(r.s,s,false))return;} found[h].push_back({s,v,a.i}); };
      if(e.b==4&&e.axes.size()){ // some added point may slide on such an axis: see README. Recompute after each candidate.
          {lock_guard<mutex> g(mu); slide.push_back(to_string(a.i)+" axes "+to_string(e.axes.size()));}
          for(auto&c:e.C){ auto P=e.K; P.push_back(c.v); Ext<Real> e2; if(!e2.init(pl,P))continue; e2.candidates(); e2.search(N-(int)P.size(),[&](const vector<int>&ch){report(e2,ch);}); } }
      else e.search(N-a.n,[&](const vector<int>&ch){report(e,ch);}); }
    lock_guard<mutex> g(mu); glow=max(glow,Real::low); ghigh=min(ghigh,Real::high); gdl=max(gdl,Real::dlow); gdh=min(gdh,Real::dhigh); };
  vector<thread> th; for(int i=0;i<nt;i++)th.emplace_back(work); for(auto&t:th)t.join();
  ofstream o(av[2]); map<int,int> cnt; for(auto&kv:found)for(auto&r:kv.second){cnt[r.v.size()]++; o<<r.from<<" "; for(int x:r.s.c)o<<x; char buf[64]; for(auto d:r.v){quadmath_snprintf(buf,64,"%.33Qg",d);o<<" "<<buf;} o<<"\n";}
  printf("inputs %zu, planar sets %ld (",in.size(),planar.load()); for(auto&x:byd)printf(" %d distances: %ld",x.first,x.second); printf(" ), candidates %ld (max %ld), hits %ld\n",cands.load(),maxc.load(),hits.load());
  printf("largest difference treated as 0: %.3g, smallest treated as nonzero: %.3g; radicands: %.3g, %.3g\n",glow,ghigh,gdl,gdh); for(auto&x:slide)printf("three pairs on one axis: pattern %s\n",x.c_str());
  for(auto&x:cnt)printf("%d-point sets with %d distances: %d\n",N,x.first,x.second); }
