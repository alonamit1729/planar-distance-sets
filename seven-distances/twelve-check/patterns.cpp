// Distance patterns of n = 4..7 points in the plane with at most 6 distances.
// Usage: patterns OUTDIR [threads]
//
// A pattern is a colouring of the pairs (i,j), i<j, in the order 01,02,12,03,13,23,... (last index slowest),
// written as a restricted growth string (new colours appear in the order 0,1,2,...).
// Level n: every one-point extension of a kept (n-1)-point pattern all of whose (n-1)-point sub-patterns are kept.
// A candidate is dropped only when 1 lies in the saturation, by the squared distances and their differences, of the
// ideal of 3x3 minors of the Gram matrices, found by linear algebra in degrees <= 5 modulo P = 2^31-1.
// Everything undecided is kept, so the lists may only be too long.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <array>
#include <string>
#include <map>
#include <algorithm>
#include <numeric>
#include <unordered_set>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32;
static const u64 P=2147483647ULL;
static const int KMAX=6, DTOP=5;
static u64 pw(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}
static inline int pr(int i,int j){return i<j? j*(j-1)/2+i : i*(i-1)/2+j;}

// ---------- monomials in k variables
struct Mono{ int k; vector<vector<array<uint8_t,KMAX>>> m; vector<map<array<uint8_t,KMAX>,int>> idx; vector<vector<vector<int>>> up; };
static Mono MO[KMAX+1];
static void initMono(int k){ Mono&M=MO[k]; M.k=k; M.m.resize(DTOP+1); M.idx.resize(DTOP+1); M.up.resize(DTOP);
  for(int d=0;d<=DTOP;d++){ array<uint8_t,KMAX> a{}; 
    auto rec=[&](auto&&self,int i,int left)->void{ if(i==k-1){a[i]=left; M.idx[d][a]=M.m[d].size(); M.m[d].push_back(a); a[i]=0; return;}
      for(int e=left;e>=0;e--){a[i]=e; self(self,i+1,left-e);} a[i]=0;}; rec(rec,0,d);}
  for(int d=0;d<DTOP;d++){ M.up[d].resize(M.m[d].size(),vector<int>(k)); for(size_t t=0;t<M.m[d].size();t++) for(int i=0;i<k;i++){auto a=M.m[d][t]; a[i]++; M.up[d][t][i]=M.idx[d+1][a];}}}

// ---------- a subspace of F_P^dim kept in reduced echelon form
struct Space{ int dim=0; vector<vector<u32>> row; vector<int> piv; // piv[c] = row index or -1
  void init(int d){dim=d; row.clear(); piv.assign(d,-1);}
  bool reduce(vector<u32>&v)const{ bool nz=false; for(int c=0;c<dim;c++) if(v[c]){ int r=piv[c]; if(r<0){nz=true;continue;}
      u64 f=P-v[c]; const u32*w=row[r].data(); u32*x=v.data(); for(int j=c;j<dim;j++) x[j]=(x[j]+f*w[j])%P; } return nz;}
  bool add(vector<u32> v){ if(!reduce(v)) return false; int c=0; while(!v[c])c++; u64 q=pw(v[c],P-2); for(int j=c;j<dim;j++) v[j]=v[j]*q%P;
      piv[c]=row.size(); row.push_back(v); return true;}
  int rank()const{return row.size();} };

typedef vector<uint8_t> Pat;

static void minors(const Pat&c,int n,int k,Space&J){ // all 3x3 minors of the Gram matrices at every base point
  const Mono&M=MO[k]; 
  for(int b=0;b<n;b++){ vector<int> q; for(int i=0;i<n;i++) if(i!=b) q.push_back(i); int m=q.size();
    auto G=[&](int i,int j){ array<int,KMAX> g{}; if(i==j){g[c[pr(b,i)]]+=2;} else {g[c[pr(b,i)]]++; g[c[pr(b,j)]]++; g[c[pr(i,j)]]--;} return g;};
    vector<array<int,3>> T; for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int l=j+1;l<m;l++)T.push_back({q[i],q[j],q[l]});
    for(size_t s=0;s<T.size();s++)for(size_t t=s;t<T.size();t++){ if(b&&s!=t&&n>5) continue; // the minors at base 0 already generate; others are a bonus
      vector<long> acc(M.m[3].size(),0); static const int S[6][4]={{0,1,2,1},{1,2,0,1},{2,0,1,1},{0,2,1,-1},{2,1,0,-1},{1,0,2,-1}};
      for(auto&s6:S){ auto A=G(T[s][0],T[t][s6[0]]),B=G(T[s][1],T[t][s6[1]]),C=G(T[s][2],T[t][s6[2]]);
        for(int x=0;x<k;x++)if(A[x])for(int y=0;y<k;y++)if(B[y])for(int z=0;z<k;z++)if(C[z]) acc[M.up[2][M.up[1][M.up[0][0][x]][y]][z]]+=s6[3]*A[x]*B[y]*C[z];}
      vector<u32> v(acc.size()); for(size_t i=0;i<v.size();i++) v[i]=((acc[i]%(long)P)+P)%P; J.add(v);} } }

// true if shown to have no solution with distinct nonzero squared distances
static bool impossible(const Pat&c,int n,int k){ const Mono&M=MO[k]; if(k==1) return n>=4;
  vector<Space> J(DTOP+1); for(int d=0;d<=DTOP;d++) J[d].init(M.m[d].size());
  minors(c,n,k,J[3]); if(J[3].rank()==0) return false;
  for(int top=3;top<=DTOP;top++){
    bool ch=true; while(ch){ ch=false;
      for(int d=0;d<top;d++) for(size_t r=0;r<J[d].row.size();r++) for(int i=0;i<k;i++){ vector<u32> v(J[d+1].dim,0); for(int t=0;t<J[d].dim;t++) if(J[d].row[r][t]) v[M.up[d][t][i]]=J[d].row[r][t]; if(J[d+1].add(v)) ch=true; }
      for(int d=top;d>=1;d--){ 
        for(int a=0;a<k;a++) for(int b=a;b<k;b++){ // colon by x_a (b==a) or x_a-x_b
          int D=J[d-1].dim, E=J[d].dim; vector<vector<u32>> rows; vector<vector<u32>> comb; vector<int> pv;
          for(int t=0;t<D;t++){ if(J[d-1].piv[t]>=0) continue; vector<u32> v(E,0); v[M.up[d-1][t][a]]=1; if(b!=a){int u=M.up[d-1][t][b]; v[u]=P-1;} J[d].reduce(v); vector<u32> w(D,0); w[t]=1;
            for(size_t r=0;r<rows.size();r++) if(v[pv[r]]){ u64 f=P-v[pv[r]]; for(int j=0;j<E;j++) v[j]=(v[j]+f*rows[r][j])%P; for(int j=0;j<D;j++) w[j]=(w[j]+f*comb[r][j])%P; }
            int p=0; while(p<E&&!v[p])p++; if(p==E){ if(J[d-1].add(w)) ch=true; }
            else { u64 q=pw(v[p],P-2); for(int j=0;j<E;j++) v[j]=v[j]*q%P; for(int j=0;j<D;j++) w[j]=w[j]*q%P; rows.push_back(v); comb.push_back(w); pv.push_back(p);} }
          if(J[0].rank()) return true; } } } }
  return false; }

static u64 code(const Pat&c){u64 r=0; for(int i=(int)c.size()-1;i>=0;i--) r=r*8+c[i]; return r;}
static Pat relabel(const Pat&c,const int*p,int n){ Pat r(n*(n-1)/2); int mp[8]; memset(mp,-1,sizeof mp); int nx=0,t=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){int x=c[pr(p[i],p[j])]; if(mp[x]<0)mp[x]=nx++; r[t++]=mp[x];} return r;}
// lexicographically smallest relabelling (comparison stops at the first difference)
static Pat canon(const Pat&c,int n,const vector<array<int,8>>&perms){ int np=c.size(); uint8_t best[21]; memset(best,255,21);
  for(auto&p:perms){ int8_t mp[8]; memset(mp,-1,8); int nx=0,t=0; bool less=false;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int x=c[pr(p[i],p[j])]; if(mp[x]<0)mp[x]=nx++; uint8_t y=mp[x]; if(!less){ if(y>best[t]) goto nextp; if(y<best[t]) less=true; } best[t++]=y; }
    nextp:; }
  return Pat(best,best+np); }
static void allperms(int n,vector<array<int,8>>&o){ array<int,8> a{}; iota(a.begin(),a.begin()+n,0); do o.push_back(a); while(next_permutation(a.begin(),a.begin()+n)); }

int main(int ac,char**av){ string out=av[1]; int nt=ac>2?atoi(av[2]):4; for(int k=1;k<=KMAX;k++) initMono(k);
  vector<Pat> L{Pat{0},}; // level 2
  unordered_set<u64> lab; lab.insert(0);
  for(int n=3;n<=7;n++){ int np=n*(n-1)/2, op=(n-1)*(n-2)/2; vector<array<int,8>> perms; allperms(n,perms);
    vector<unordered_set<u64>> seen(nt); vector<vector<Pat>> cand(nt); atomic<size_t> next{0}; vector<thread> th;
    mutex mu; unordered_set<u64> marked; vector<Pat> C;
    auto store=[&](vector<Pat>&loc){ unordered_set<u64> s; vector<Pat> u; for(auto&x:loc){ Pat y=canon(x,n,perms); if(s.insert(code(y)).second) u.push_back(y);} 
      lock_guard<mutex> g(mu); for(auto&y:u) if(marked.insert(code(y)).second) C.push_back(y); };
    auto gen=[&](int){ size_t i; while((i=next++)<L.size()){ Pat c=L[i]; c.resize(np); int k0=0; for(int t=0;t<op;t++)k0=max(k0,c[t]+1); vector<Pat> loc;
        auto rec=[&](auto&&self,int v,int k)->void{ if(v==n-1){
              for(int del=0;del<n-1;del++){ int q[8],m=0; for(int x=0;x<n;x++)if(x!=del)q[m++]=x; if(!lab.count(code(relabel(c,q,n-1)))) return; }
              loc.push_back(c); return; }
          for(int x=0;x<=min(k,KMAX-1);x++){ c[op+v]=x; self(self,v+1,max(k,x+1)); } };
        rec(rec,0,k0);
        store(loc); } };
    if(n<7){ for(int t=0;t<nt;t++) th.emplace_back(gen,t); for(auto&t:th)t.join(); }
    else { // depth-first with 5-point tests
      static unordered_set<u64> five; for(auto&kv:lab){ Pat c(15); u64 z=kv; for(int t=0;t<15;t++){c[t]=z&7;z>>=3;} int q[5]={0,1,2,3,4}; five.insert(code(relabel(c,q,5))); }
      auto gen7=[&](int){ size_t i; while((i=next++)<L.size()){ Pat c=L[i]; c.resize(np); int k0=0; for(int t=0;t<op;t++)k0=max(k0,c[t]+1); vector<Pat> loc;
        auto rec=[&](auto&&self,int v,int k)->void{ 
          if(v>=4){ int a=v-1; for(int x=0;x<a;x++)for(int y=x+1;y<a;y++)for(int z=y+1;z<a;z++){ int q[5]={x,y,z,a,6}; if(!five.count(code(relabel(c,q,5)))) return; } }
          if(v==6){ for(int del=0;del<6;del++){ int q[8],m=0; for(int x=0;x<7;x++)if(x!=del)q[m++]=x; if(!lab.count(code(relabel(c,q,6)))) return; } loc.push_back(c); return; }
          for(int x=0;x<=min(k,KMAX-1);x++){ c[op+v]=x; self(self,v+1,max(k,x+1)); } };
        rec(rec,0,k0);
        store(loc); } };
      for(int t=0;t<nt;t++) th.emplace_back(gen7,t); for(auto&t:th)t.join(); }
    marked=unordered_set<u64>();
    printf("n=%d candidates %zu\n",n,C.size()); fflush(stdout);
    vector<char> bad(C.size(),0); next=0; th.clear();
    if(n>=4){ for(int t=0;t<nt;t++) th.emplace_back([&]{size_t i; while((i=next++)<C.size()){ int k=0; for(int x:C[i])k=max(k,x+1); bad[i]=impossible(C[i],n,k);} }); for(auto&t:th)t.join(); }
    vector<Pat> K; for(size_t i=0;i<C.size();i++) if(!bad[i]) K.push_back(C[i]); sort(K.begin(),K.end());
    lab.clear(); if(n<7) for(auto&x:K) for(auto&p:perms) lab.insert(code(relabel(x,p.data(),n)));
    printf("n=%d candidates %zu dropped %zu kept %zu\n",n,C.size(),C.size()-K.size(),K.size()); fflush(stdout);
    FILE*f=fopen((out+"/L"+to_string(n)+".txt").c_str(),"w"); for(auto&x:K){for(int v:x)fputc('0'+v,f);fputc('\n',f);} fclose(f); L=K; } }
