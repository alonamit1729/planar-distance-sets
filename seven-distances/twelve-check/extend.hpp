// Adding points to a planar set K so that the total has at most MAXD distances. Works over a "field" F:
// the reals (__float128 with a tolerance) or the integers modulo a prime (exact).
//
// Let y be a point such that K+y has at most MAXD distances. The curves
//     circle about k in K whose squared radius is a distance of K,      bisector of two points of K
// that contain y record the known distances and the equalities among the distances from y. If two different curves
// contain y, it is one of the intersection points computed here ("candidates"). See README for the one exception.
#pragma once
#include <vector>
#include <array>
#include <algorithm>
#include <map>
#include <unordered_map>
#include <cstdint>
#include <cstdio>
#include <cmath>
#include <functional>
using namespace std;
typedef uint64_t u64; typedef vector<uint8_t> Pat;
static const int MAXD=7;
static inline int pr(int i,int j){return i<j? j*(j-1)/2+i : i*(i-1)/2+j;}

template<class F> struct Plane{ typedef typename F::T T; T A,B,C; // form A x^2 + 2 B x y + C y^2
  struct V{T x,y;};
  T dot(const V&u,const V&v)const{ return F::add(F::add(F::mul(A,F::mul(u.x,v.x)),F::mul(C,F::mul(u.y,v.y))),F::mul(B,F::add(F::mul(u.x,v.y),F::mul(u.y,v.x)))); }
  static V sub(const V&u,const V&v){return {F::sub(u.x,v.x),F::sub(u.y,v.y)};}
  T d2(const V&u,const V&v)const{V w=sub(u,v);return dot(w,w);}
  V perp(const V&v)const{ return {F::neg(F::add(F::mul(B,v.x),F::mul(C,v.y))),F::add(F::mul(A,v.x),F::mul(B,v.y))}; }
};
template<class F> static int findv(const typename F::T*a,int n,typename F::T x){for(int i=0;i<n;i++)if(F::eq(a[i],x))return i;return -1;}

// coordinates from a pattern on n points and squared distances x; false if not a set of n distinct non-collinear points
template<class F> bool place(const Pat&c,int n,const vector<typename F::T>&x,Plane<F>&pl,vector<typename Plane<F>::V>&p){ typedef typename F::T T;
  T two=F::add(F::one(),F::one()); T half=F::inv(two);
  for(int i=1;i<n;i++)for(int j=i+1;j<n;j++){ T A=x[c[pr(0,i)]],C=x[c[pr(0,j)]],B=F::mul(half,F::sub(F::add(A,C),x[c[pr(i,j)]])); T det=F::sub(F::mul(A,C),F::mul(B,B)); if(F::zero(det)) continue;
    if(!F::posdef(A,det)) return false;
    pl.A=A;pl.B=B;pl.C=C; T id=F::inv(det); p.resize(n);
    for(int q=0;q<n;q++){ if(q==0){p[q]={F::nil(),F::nil()};continue;} T Q=x[c[pr(0,q)]]; T a= q==i?A:F::mul(half,F::sub(F::add(A,Q),x[c[pr(i,q)]])), b= q==j?C:F::mul(half,F::sub(F::add(C,Q),x[c[pr(j,q)]]));
      p[q]={F::mul(id,F::sub(F::mul(C,a),F::mul(B,b))),F::mul(id,F::sub(F::mul(A,b),F::mul(B,a)))}; }
    for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(!F::eq(pl.d2(p[u],p[v]),x[c[pr(u,v)]])) return false;
    return true; }
  return false; }

template<class F> struct Ext{ typedef typename F::T T; typedef typename Plane<F>::V V;
  Plane<F> pl; vector<V> K; vector<T> D; int b; // D: distances of K, b = MAXD-|D|
  struct Cand{V v; vector<T> nw;}; vector<Cand> C;
  long triple_axis=0; vector<array<V,2>> axes; // lines that bisect three disjoint pairs (point, direction)
  bool init(const Plane<F>&P,const vector<V>&k){ pl=P;K=k;D.clear(); for(size_t i=0;i<K.size();i++)for(size_t j=0;j<i;j++){T d=pl.d2(K[i],K[j]); if(F::zero(d))return false; if(findv<F>(D.data(),D.size(),d)<0)D.push_back(d);} b=MAXD-(int)D.size(); C.clear(); axes.clear(); return b>=0; }
  void consider(const V&y){ T nw[8]; int m=0; for(auto&k:K){ T d=pl.d2(y,k); if(F::zero(d))return; if(findv<F>(D.data(),D.size(),d)>=0)continue; if(findv<F>(nw,m,d)>=0)continue; if(m==b)return; nw[m++]=d; }
    for(auto&c:C) if(F::zero(pl.d2(c.v,y)))return; C.push_back({y,vector<T>(nw,nw+m)}); }
  struct Line{V n; T c;}; // 2<x,n> = c
  void linecircle(const Line&l,const V&k,T r){ // the line meets the circle about k
    T nn=pl.dot(l.n,l.n); T two=F::add(F::one(),F::one()); T s=F::mul(l.c,F::inv(F::mul(two,nn))); V x0{F::mul(l.n.x,s),F::mul(l.n.y,s)}; V u=pl.perp(l.n); V w=pl.sub(x0,k);
    T a=pl.dot(u,u),h=pl.dot(u,w),e=F::sub(pl.dot(w,w),r); T disc=F::sub(F::mul(h,h),F::mul(a,e)); T q[2]; int ns=F::sqrt(disc,F::mul(h,h),q); if(!ns)return; T ia=F::inv(a);
    for(int i=0;i<ns;i++){ T t=F::mul(ia,F::sub(q[i],h)); consider({F::add(x0.x,F::mul(t,u.x)),F::add(x0.y,F::mul(t,u.y))}); } }
  void candidates(){ int n=K.size(); vector<Line> L; vector<int> mult; vector<T> nm; for(auto&k:K)nm.push_back(pl.dot(k,k));
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){ Line l{pl.sub(K[i],K[j]),F::sub(nm[i],nm[j])}; bool dup=false; 
      for(size_t t=0;t<L.size();t++) if(F::zero(F::sub(F::mul(L[t].n.x,l.n.y),F::mul(L[t].n.y,l.n.x)))&&F::zero(F::sub(F::mul(L[t].n.x,l.c),F::mul(L[t].c,l.n.x)))&&F::zero(F::sub(F::mul(L[t].n.y,l.c),F::mul(L[t].c,l.n.y)))){dup=true;mult[t]++;break;}
      if(!dup){L.push_back(l);mult.push_back(1);} }
    for(size_t t=0;t<L.size();t++) if(mult[t]>=3){ triple_axis++; T s=F::mul(L[t].c,F::inv(F::mul(F::add(F::one(),F::one()),pl.dot(L[t].n,L[t].n)))); axes.push_back({V{F::mul(L[t].n.x,s),F::mul(L[t].n.y,s)},pl.perp(L[t].n)}); }
    // bisector and bisector: 2<x,n1>=c1, 2<x,n2>=c2
    for(size_t s=0;s<L.size();s++)for(size_t t=0;t<s;t++){ auto co=[&](const V&n){T two=F::add(F::one(),F::one()); return V{F::mul(two,F::add(F::mul(pl.A,n.x),F::mul(pl.B,n.y))),F::mul(two,F::add(F::mul(pl.B,n.x),F::mul(pl.C,n.y)))};}; V m1=co(L[s].n),m2=co(L[t].n);
      T det=F::sub(F::mul(m1.x,m2.y),F::mul(m1.y,m2.x)); if(F::zero(det))continue; T id=F::inv(det); consider({F::mul(id,F::sub(F::mul(L[s].c,m2.y),F::mul(L[t].c,m1.y))),F::mul(id,F::sub(F::mul(m1.x,L[t].c),F::mul(m2.x,L[s].c)))}); }
    for(auto&l:L)for(auto&k:K)for(auto&r:D) linecircle(l,k,r);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(auto&r:D)for(auto&s:D){ // |x-ki|^2=r, |x-kj|^2=s: subtract
      Line l{pl.sub(K[i],K[j]),F::add(F::sub(nm[i],nm[j]),F::sub(s,r))}; linecircle(l,K[j],s); } }
  // all sets of m candidates with at most b new distances together
  long nodes=0;
  void search(int m,const function<void(const vector<int>&)>&out){ vector<int> ch; vector<T> E; 
    auto rec=[&](auto&&self,const vector<int>&av,vector<T>&E)->void{ nodes++; if((int)ch.size()==m){out(ch);return;} 
      for(size_t i=0;i+(m-ch.size())<=av.size();i++){ int c=av[i]; vector<T> E2=E; bool ok=true; auto put=[&](T d){ if(findv<F>(D.data(),D.size(),d)>=0||findv<F>(E2.data(),E2.size(),d)>=0)return true; if((int)E2.size()==b)return false; E2.push_back(d); return true;};
        for(auto&d:C[c].nw) if(!put(d)){ok=false;break;} for(size_t q=0;ok&&q<ch.size();q++) ok=put(pl.d2(C[c].v,C[ch[q]].v)); if(!ok)continue;
        vector<int> nx; for(size_t j=i+1;j<av.size();j++){ // quick look-ahead when the budget is spent
            bool keep=true; if((int)E2.size()==b){ for(auto&d:C[av[j]].nw) if(findv<F>(E2.data(),b,d)<0){keep=false;break;} if(keep){T d=pl.d2(C[c].v,C[av[j]].v); keep=findv<F>(D.data(),D.size(),d)>=0||findv<F>(E2.data(),b,d)>=0;} }
            if(keep)nx.push_back(av[j]); }
        ch.push_back(c); self(self,nx,E2); ch.pop_back(); } };
    vector<int> av; for(size_t i=0;i<C.size();i++)av.push_back(i); rec(rec,av,E); }
  vector<V> with(const vector<int>&ch)const{vector<V> r=K; for(int c:ch)r.push_back(C[c].v); return r;}
};

// ---------- comparison of coloured complete graphs: hash by colour refinement, then an explicit isomorphism search
static inline u64 mix(u64 x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Shape{ int n,k; Pat c; vector<u64> vh; vector<u64> ch; u64 h; };
static Shape shape(const Pat&c,int n,bool blind){ Shape s; s.n=n;s.c=c;s.k=0; for(int x:c)s.k=max(s.k,x+1); s.vh.assign(n,1); s.ch.assign(s.k,1); if(!blind)for(int i=0;i<s.k;i++)s.ch[i]=mix(i+77);
  for(int it=0;it<4;it++){ vector<u64> c2(s.k,0),v2(n,0); for(int j=1;j<n;j++)for(int i=0;i<j;i++) c2[c[pr(i,j)]]+=mix(s.vh[i]+s.vh[j]+mix(s.vh[i])*mix(s.vh[j])); for(int i=0;i<s.k;i++)s.ch[i]=mix(s.ch[i]*3+c2[i]);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j) v2[i]+=mix(s.ch[c[pr(i,j)]]*5+s.vh[j]); for(int i=0;i<n;i++)s.vh[i]=mix(s.vh[i]*3+v2[i]); }
  s.h=0; for(auto v:s.vh)s.h+=mix(v); for(auto v:s.ch)s.h+=mix(v^12345); return s;}
static bool isom(const Shape&a,const Shape&b,bool blind){ if(a.h!=b.h||a.k!=b.k)return false; int n=a.n; int mp[20]; bool us[20]={0}; vector<int> f(a.k,-1),g(a.k,-1); if(!blind)for(int i=0;i<a.k;i++)f[i]=g[i]=i;
  function<bool(int)> go=[&](int i)->bool{ if(i==n)return true; for(int x=0;x<n;x++){ if(us[x]||a.vh[i]!=b.vh[x])continue; auto f0=f,g0=g; bool ok=true; for(int j=0;j<i&&ok;j++){int p=a.c[pr(i,j)],q=b.c[pr(x,mp[j])]; if(f[p]<0&&g[q]<0){f[p]=q;g[q]=p;} else ok=f[p]==q;} if(ok){us[x]=true;mp[i]=x;if(go(i+1))return true;us[x]=false;} f=f0;g=g0;} return false;}; return go(0);}
