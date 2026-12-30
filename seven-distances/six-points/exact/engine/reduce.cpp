// Derived from Six67Pilot m5/decomp18/basis.cpp. Emit only a derivation recipe.
// Exact graded reverse lex basis over Q using primitive integer rows.
// A monomial is total_degree * T minus its base-256 exponent vector.
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
using M=uint64_t;using Z=mpz_class;
using P=map<M,Z,greater<M>>;
constexpr M T=1ULL<<56, mask=T-1;
int n,ng;
M pack(M m){M d=0;for(M z=m;z;z>>=8)d+=z&255;assert(d<64);return T*d-m;}
M unpack(M m){return (-m)&mask;}
M joinM(M x,M y){
 M a=unpack(x),b=unpack(y),r=0;
 for(int i=0;i<n;i++)r|=max(a>>(8*i)&255,b>>(8*i)&255)<<(8*i);
 return pack(r);
}
bool divM(M x,M y){
 for(int i=0;i<n;i++)if((unpack(x)>>(8*i)&255)>(unpack(y)>>(8*i)&255))return false;
 return true;
}
void primitive(P& f){
 Z d=0;
 for(auto& [x,v]:f){d=gcd(d,v);if(d==1)return;}
 if(d>1)for(auto& [x,v]:f)v/=d;
}
void cancel(P& f,const P& g,M m){
 Z a=f.at(m+g.begin()->first),b=g.begin()->second,d=gcd(a,b);
 b/=d;a/=d;
 if(b!=1)for(auto& [x,v]:f)v*=b;
 for(auto& [x,v]:g){
   auto& r=f[x+m];
   mpz_submul(r.get_mpz_t(),v.get_mpz_t(),a.get_mpz_t());
   if(!r)f.erase(x+m);
 }
 if(b!=1)primitive(f);
}
void run(string p){
 vector<pair<int,int>> proof;
 vector<P> G;vector<M>L;
 set<tuple<M,int,int>> pairs;
 auto reduce=[&](P& f,int omit){
    auto it=f.begin();
    while(it!=f.end()){
        M x=it->first;int k=-1;
        for(int i=0;i<(int)L.size();i++)if(i!=omit&&divM(L[i],x)&&(k<0||G[i].size()<G[k].size()))k=i;
        if(k<0){++it;continue;}
        cancel(f,G[k],x-L[k]);it=f.lower_bound(x);
    }
    primitive(f);
 };
 auto add=[&](P& f,int left,int right){
    reduce(f,-1);
    if(f.empty())return;
    proof.emplace_back(left,right); M m=f.begin()->first;int k=L.size();
    for(int i=0;i<k;i++){
       M l=joinM(m,L[i]);
       if(l==m+L[i])continue;
       bool skip=false;
       for(int j=0;j<k;j++)if(i!=j&&divM(L[j],l)&&joinM(L[j],m)!=l&&joinM(L[j],L[i])!=l){skip=true;break;}
       if(!skip)pairs.emplace(l,i,k);
    }
    L.push_back(m);G.push_back(move(f));
 };
 for(int i=0;i<ng;i++){
    P f;int l;cin>>l;
    for(int j=0;j<l;j++){Z c;M m;cin>>c>>m;assert(c&&m<(1ULL<<(8*n)));f[pack(m)]=c;}
    add(f,-1,i);
 }
 while(!pairs.empty()){
   auto [l,i,j]=*pairs.begin();pairs.erase(pairs.begin());
   P f;for(auto& [x,v]:G[j])f[x+(l-L[j])]=v;
   cancel(f,G[i],l-L[i]);add(f,i,j);
 }
 cout<<"[";int k=0;
 for(auto [i,j]:proof){if(k++)cout<<",";cout<<"["<<i<<","<<j<<"]";}
 cout<<"]"<<endl;
}
int main(){string p;while(cin>>p>>n>>ng){assert(n==6);run(p);}}
