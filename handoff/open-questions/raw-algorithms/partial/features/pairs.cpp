// unrooted minimal forms of connected reversible puzzles without idle moves; test pair products
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
struct G{int n; vector<u64> a; u64 g;};
// refine; returns classes canonical; 
int refine(const G&x, vector<int>&c){int n=x.n;c.assign(n,0);bool any0=false,any1=false;for(int i=0;i<n;i++){if(x.g>>i&1)any1=true;else any0=true;}
 for(int i=0;i<n;i++)c[i]=(any0&&(x.g>>i&1))?1:0;int k=any0&&any1?2:1;
 vector<pair<pair<int,u64>,int>> v(n);
 while(true){for(int i=0;i<n;i++){u64 m=0;for(u64 b=x.a[i];b;b&=b-1)m|=1ull<<c[__builtin_ctzll(b)];v[i]={{c[i],m},i};}
  sort(v.begin(),v.end());int kk=0;for(int i=0;i<n;i++){if(i&&v[i].first!=v[i-1].first)kk++;c[v[i].second]=kk;}kk++;if(kk==k)return k;k=kk;}}
string canon(const G&x,int&k){vector<int>c;k=refine(x,c);vector<u64>a(k,0);u64 g=0;for(int i=0;i<x.n;i++){for(u64 b=x.a[i];b;b&=b-1)a[c[i]]|=1ull<<c[__builtin_ctzll(b)];if(x.g>>i&1)g|=1ull<<c[i];}
 string s;s.push_back(k);auto put=[&](u64 z){for(int j=0;j<8;j++)s.push_back((z>>(8*j))&255);};for(auto z:a)put(z);put(g);return s;}
G dec(const string&s){G x;x.n=(unsigned char)s[0];auto get=[&](int p){u64 z=0;for(int j=0;j<8;j++)z|=(u64)(unsigned char)s[p+j]<<(8*j);return z;};for(int i=0;i<x.n;i++)x.a.push_back(get(1+8*i));x.g=get(1+8*x.n);return x;}
G prod(const G&p,const G&q){G r;r.n=p.n*q.n;r.a.assign(r.n,0);r.g=0;for(int i=0;i<p.n;i++)for(int j=0;j<q.n;j++){int v=i*q.n+j;for(u64 b=p.a[i];b;b&=b-1)r.a[v]|=1ull<<(__builtin_ctzll(b)*q.n+j);for(u64 b=q.a[j];b;b&=b-1)r.a[v]|=1ull<<(i*q.n+__builtin_ctzll(b));if((p.g>>i&1)&&(q.g>>j&1))r.g|=1ull<<v;}return r;}
int main(int c,char**v){int N=atoi(v[1]);int onegoal=atoi(v[2]);int maxsum=atoi(v[3]);int idle=c>4?atoi(v[4]):0;
 vector<vector<string>> T(N+1);
 for(int n=2;n<=N;n++){set<string> S;int P=n*(n-1)/2;
  for(u64 m=0;m<(1ull<<P);m++){G x;x.n=n;x.a.assign(n,0);int k=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,k++)if(m>>k&1){x.a[i]|=1ull<<j;x.a[j]|=1ull<<i;}
   u64 r=1;for(int t=0;t<n;t++)for(int i=0;i<n;i++)if(r>>i&1)r|=x.a[i];if(r!=(1ull<<n)-1)continue;
   for(int lm=0;lm<(idle?(1<<n):1);lm++){G y=x;for(int i=0;i<n;i++)if(lm>>i&1)y.a[i]|=1ull<<i;
   for(int g=1;g<=(onegoal?1:n-1);g++){y.g=(1ull<<g)-1;int kk;string s=canon(y,kk);if(kk==n)S.insert(s);}}}
  T[n].assign(S.begin(),S.end());printf("n=%d types %zu\n",n,S.size());fflush(stdout);}
 unordered_map<string,vector<pair<int,int>>> H; vector<string> all;vector<int> sz;for(int n=2;n<=N;n++)for(auto&s:T[n])all.push_back(s),sz.push_back(n);
 unordered_map<string,int> id;for(size_t i=0;i<all.size();i++)id[all[i]]=i;
 vector<G> D;for(auto&s:all)D.push_back(dec(s));
 long badsize=0,tot=0;vector<char> comp(all.size(),0);
 for(size_t i=0;i<all.size();i++)for(size_t j=i;j<all.size();j++){if(sz[i]+sz[j]>maxsum||sz[i]*sz[j]>64)continue;int k;string s=canon(prod(D[i],D[j]),k);tot++;
   int ex=i==j?sz[i]*(sz[i]+1)/2:sz[i]*sz[j]; bool cs=false; if(k!=ex)badsize++; if(id.count(s))comp[id[s]]=1;H[s].push_back({(int)i,(int)j});}
 long coll=0;for(auto&e:H)if(e.second.size()>1)coll++;
 // explain collisions by prime factoring of the small types
 vector<vector<set<vector<int>>>> dummy; map<int,set<vector<int>>> memo;
 function<set<vector<int>>(int)> fac=[&](int i)->set<vector<int>>{if(memo.count(i))return memo[i];set<vector<int>> r;auto it=H.find(all[i]);if(it!=H.end())for(auto&p:it->second){if(p.first==i||p.second==i)continue;for(auto&x:fac(p.first))for(auto&y:fac(p.second)){auto z=x;z.insert(z.end(),y.begin(),y.end());sort(z.begin(),z.end());r.insert(z);}}if(r.empty())r.insert({i});return memo[i]=r;};
 long bad=0,badsz=0;int shown=0;for(auto&e:H){set<vector<int>> F;for(auto&p:e.second)for(auto&x:fac(p.first))for(auto&y:fac(p.second)){auto z=x;z.insert(z.end(),y.begin(),y.end());sort(z.begin(),z.end());F.insert(z);}
   for(auto&f:F){double ex=1;map<int,int>m;for(int q:f)m[q]++;for(auto&q:m)for(int t=0;t<q.second;t++)ex=ex*(sz[q.first]+t)/(t+1);if((int)(ex+.5)!=(unsigned char)e.first[0]){badsz++;if(shown<6){shown++;printf("SIZE %d expected %.0f:",(unsigned char)e.first[0],ex);for(int q:f){printf(" [n%d g%llx:",sz[q],D[q].g);for(auto z:D[q].a)printf(" %llx",z);printf("]");}puts("");}}}
   if(F.size()>1){bad++;if(shown<12){shown++;printf("NONUNIQUE size %d\n",(unsigned char)e.first[0]);for(auto&f:F){printf("   ");for(int q:f){printf(" [n%d g%llx:",sz[q],D[q].g);for(auto z:D[q].a)printf(" %llx",z);printf("]");}puts("");}}}}
 printf("pairs %ld distinct products %zu collisions %ld nonunique %ld wrong-size factorings %ld\n",tot,H.size(),coll,bad,badsz);
 for(int n=2;n<=N;n++){long c=0,t=0;for(size_t i=0;i<all.size();i++)if(sz[i]==n){t++;c+=comp[i];}printf("n=%d composite %ld of %ld\n",n,c,t);}
}
