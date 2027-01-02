// containment conjecture: for every script with m alternations (S_i,T_j even sets, <S_i,T_j>=delta) there are trees s_i in S_i, t_j in T_j (edges)
// that are plane-dual as edge labelled trees (positions forgotten). Counts such pairs.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n,m; int pre[1<<8];
int main(int c,char**v){ n=atoi(v[1]); m=atoi(v[2]); long samples=c>3?atol(v[3]):0; mt19937_64 rng(c>4?atoi(v[4]):1); int N=1<<m;
  // all plane dual pairs: signature = (multiset of white stars sorted, multiset of black stars sorted). Build from labelled noncrossing trees on n+1 points.
  set<vector<int>> duals; int q=n+1; 
  { vector<array<int,2>> ch; for(int a=0;a<q;a++)for(int b=a+1;b<q;b++)ch.push_back({a,b}); vector<int> cur; 
    auto cross=[&](array<int,2>x,array<int,2>y){return (x[0]<y[0]&&y[0]<x[1]&&x[1]<y[1])||(y[0]<x[0]&&x[0]<y[1]&&y[1]<x[1]);};
    function<void(int)> g=[&](int k){ if((int)cur.size()==n){ vector<int> f(q); iota(f.begin(),f.end(),0); function<int(int)> fi=[&](int x){return f[x]==x?x:f[x]=fi(f[x]);}; for(int e:cur){int a=fi(ch[e][0]),b=fi(ch[e][1]); if(a==b)return; f[a]=b;}
        vector<int> p(n); iota(p.begin(),p.end(),0); do{ vector<int> w(q,0),b(q,0); for(int i=0;i<n;i++){int x=ch[cur[i]][0],y=ch[cur[i]][1]; w[x]|=1<<p[i]; w[y]|=1<<p[i];} 
          // face between point t and t+1: edges on tree path: those separating cyclic order: chord (x,y) crossed by... edge i in path(t,t+1) iff removal separates t,t+1
          for(int i=0;i<n;i++){ vector<int> f2(q); iota(f2.begin(),f2.end(),0); function<int(int)> fj=[&](int x){return f2[x]==x?x:f2[x]=fj(f2[x]);}; for(int j=0;j<n;j++)if(j!=i)f2[fj(ch[cur[j]][0])]=fj(ch[cur[j]][1]); for(int t=0;t<q;t++)if(fj(t)!=fj((t+1)%q))b[t]|=1<<p[i]; }
          sort(w.begin(),w.end()); sort(b.begin(),b.end()); vector<int> s(w); s.insert(s.end(),b.begin(),b.end()); duals.insert(s);}while(next_permutation(p.begin(),p.end())); return; }
      if(k==(int)ch.size())return; bool ok=true; for(int e:cur)if(cross(ch[e],ch[k]))ok=false; if(ok){cur.push_back(k); g(k+1); cur.pop_back();} g(k+1); }; g(0);} 
  for(int S=0;S<N;S++){int p=0,r=0; for(int t=0;t<m;t++){p^=S>>t&1; r|=p<<t;} pre[S]=r;}
  auto link=[&](int S,int T){return __builtin_parity(pre[S]&T);};
  vector<vector<int>> sub(N); vector<int> ev; for(int S=0;S<N;S++)if(__builtin_popcount(S)%2==0){ev.push_back(S); for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)if((S>>a&1)&&(S>>b&1))sub[S].push_back(1<<a|1<<b);} 
  long tot=0,bad=0; map<int,long> par; vector<int> S(n),T(n);
  auto trees=[&](vector<int>&S){ map<vector<int>,int> out; vector<int> st(m,0); function<void(int)> g=[&](int i){ if(i==n){ vector<int> f(m); iota(f.begin(),f.end(),0); function<int(int)> fi=[&](int x){return f[x]==x?x:f[x]=fi(f[x]);}; vector<int> e(n,-1); for(int i=0;i<n;i++){int a=-1,b=-1; for(int t=0;t<m;t++)if(st[t]>>i&1){if(a<0)a=t;else b=t;} a=fi(a);b=fi(b); if(a==b)return; f[a]=b;} vector<int> w; for(int x:st)if(x)w.push_back(x); if((int)w.size()!=n+1)return; sort(w.begin(),w.end()); out[w]++; return;} for(int x:sub[S[i]]){for(int t=0;t<m;t++)if(x>>t&1)st[t]|=1<<i; g(i+1); for(int t=0;t<m;t++)if(x>>t&1)st[t]&=~(1<<i);} }; g(0); return out;};
  auto test=[&](){tot++; auto a=trees(S),b=trees(T); long cnt=0; for(auto&y:b)for(auto&x:a){vector<int> s(y.first); s.insert(s.end(),x.first.begin(),x.first.end()); if(duals.count(s))cnt+=x.second*y.second;} par[cnt==0?-1:cnt%2]++; if(!cnt){bad++; if(bad<4){printf("BAD S:");for(int x:S)printf(" %x",x);printf(" T:");for(int x:T)printf(" %x",x);puts("");fflush(stdout);}}};
  if(!samples){ function<void(int)> g=[&](int i){ if(i==n){test();return;} for(int x:ev){bool ok=x!=0; for(int j=0;j<i&&ok;j++)ok=!link(x,T[j]); if(!ok)continue; if(i&&x<=S[i-1])continue; S[i]=x; for(int y:ev){ if(!link(x,y))continue; ok=true; for(int j=0;j<i&&ok;j++)ok=!link(S[j],y); if(!ok)continue; T[i]=y; g(i+1);} } }; g(0);} 
  else { for(long k=0;k<samples;k++){ bool good=true; for(int i=0;i<n&&good;i++){ vector<int> X; for(int x:ev){bool ok=x!=0; for(int j=0;j<i&&ok;j++)ok=!link(x,T[j]); if(ok)X.push_back(x);} S[i]=X[rng()%X.size()]; vector<int> Y; for(int y:ev){ bool ok=link(S[i],y); for(int j=0;j<i&&ok;j++)ok=!link(S[j],y); if(ok)Y.push_back(y);} if(Y.empty()){good=false;break;} T[i]=Y[rng()%Y.size()]; } if(good)test(); } }
  printf("n=%d m=%d duals %zu total %ld bad %ld ;",n,m,duals.size(),tot,bad); for(auto&x:par)printf(" %d:%ld",x.first,x.second); puts("");
}
