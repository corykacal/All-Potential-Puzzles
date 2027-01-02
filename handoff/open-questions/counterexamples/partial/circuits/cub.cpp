// Cubical complex of a CNF: all faces whose corners all satisfy it. Greedy elementary collapse, then homology mod 2,3 of the rest.
// stdin: N M, then clauses "k l1..lk" (literal +-(v+1)); then Q queries: "j v1 s1 ..": s in 0,1 fixes v. Output one line per query.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long ll;
int N,M; vector<vector<int>> C; 
struct H{vector<u64> k; vector<int> v; u64 mask; 
 void init(size_t n){size_t c=16; while(c<2*n)c<<=1; k.assign(c,~0ULL); v.assign(c,-1); mask=c-1;}
 static u64 h(u64 x){x^=x>>31;x*=0x9E3779B97F4A7C15ULL;x^=x>>29;x*=0xBF58476D1CE4E5B9ULL;x^=x>>32;return x;}
 void put(u64 x,int i){u64 p=h(x)&mask; while(k[p]!=~0ULL)p=(p+1)&mask; k[p]=x;v[p]=i;}
 int get(u64 x)const{u64 p=h(x)&mask; while(k[p]!=~0ULL){if(k[p]==x)return v[p];p=(p+1)&mask;} return -1;}
};
// key: 2 bits per var: 0,1, 2=free
inline int gv(u64 c,int v){return (c>>(2*v))&3;} inline u64 sv(u64 c,int v,int s){return (c&~(3ULL<<(2*v)))|((u64)s<<(2*v));}
int main(int ac,char**av){ size_t LIM= ac>1? atoll(av[1]):12000000;
 if(scanf("%d %d",&N,&M)!=2)return 1; C.resize(M); for(auto&c:C){int k;scanf("%d",&k);c.resize(k);for(auto&l:c)scanf("%d",&l);}
 vector<vector<int>> last(N); bool empt=false;
 for(int i=0;i<M;i++){int mx=-1;for(int l:C[i])mx=max(mx,abs(l)-1); if(mx<0)empt=true; else last[mx].push_back(i);}
 int Q; scanf("%d",&Q);
 while(Q--){ int j;scanf("%d",&j); vector<int> fx(N,-1); while(j--){int v,s;scanf("%d %d",&v,&s);fx[v]=s;}
  vector<u64> cells; bool over=false;
  function<void(int,u64)> rec=[&](int d,u64 c){ if(over)return; if(d==N){cells.push_back(c); if(cells.size()>LIM)over=true; return;}
   for(int s=0;s<3;s++){ if(fx[d]>=0&&s!=fx[d])continue; u64 e=sv(c,d,s); bool ok=true;
    for(int i:last[d]){ bool t=false; int fp=0; for(int l:C[i]){int v=abs(l)-1,w=gv(e,v); if(w==2){ for(int k:C[i]) if(k==-l){t=true;break;} } else if((l>0)==(w==1))t=true; if(t)break;} if(!t){ok=false;break;} }
    if(ok)rec(d+1,e);} };
  if(!empt)rec(0,0);
  if(over){printf("OVER %zu\n",cells.size());continue;}
  size_t n=cells.size(); H h; h.init(n); for(size_t i=0;i<n;i++)h.put(cells[i],i);
  vector<unsigned char> al(n,1); vector<short> cf(n,0); vector<char> dm(n);
  for(size_t i=0;i<n;i++){int d=0;for(int v=0;v<N;v++)if(gv(cells[i],v)==2){d++; cf[h.get(sv(cells[i],v,0))]++; cf[h.get(sv(cells[i],v,1))]++;} dm[i]=d;}
  ll chi=0; vector<ll> f(N+1,0); for(size_t i=0;i<n;i++){f[dm[i]]++;chi+=(dm[i]&1)?-1:1;}
  deque<int> q; for(size_t i=0;i<n;i++)if(cf[i]==1)q.push_back(i);
  auto kill=[&](int i){al[i]=0; for(int v=0;v<N;v++)if(gv(cells[i],v)==2)for(int s=0;s<2;s++){int g=h.get(sv(cells[i],v,s)); cf[g]--; if(al[g]&&cf[g]==1)q.push_back(g);} };
  while(!q.empty()){int i=q.front();q.pop_front(); if(!al[i]||cf[i]!=1)continue; int t=-1; for(int v=0;v<N&&t<0;v++)if(gv(cells[i],v)<2){int g=h.get(sv(cells[i],v,2)); if(g>=0&&al[g])t=g;} if(t<0){puts("BUG");return 1;} if(cf[t]!=0)continue; /* has a coface: not free */
    kill(t); al[i]=0; for(int v=0;v<N;v++)if(gv(cells[i],v)==2)for(int s=0;s<2;s++){int g=h.get(sv(cells[i],v,s)); cf[g]--; if(al[g]&&cf[g]==1)q.push_back(g);} 
  }
  vector<int> rem; for(size_t i=0;i<n;i++)if(al[i])rem.push_back(i); vector<ll> rf(N+1,0); for(int i:rem)rf[dm[i]]++;
  int D=-1; for(int d=0;d<=N;d++)if(rf[d])D=d;
  printf("cells %zu chi %lld rest",n,chi); for(int d=0;d<=D;d++)printf(" %lld",rf[d]);
  for(int p:{2,3,5}){ // sparse elimination mod p
   vector<int> rk(D+2,0);
   for(int d=1;d<=D;d++){ unordered_map<int,map<int,int>> piv; for(int i:rem)if(dm[i]==d){ map<int,int> r; int sg=1; for(int v=0;v<N;v++)if(gv(cells[i],v)==2){ int a=h.get(sv(cells[i],v,1)),b=h.get(sv(cells[i],v,0)); r[a]=(sg+p)%p; r[b]=(p-sg)%p; sg=-sg; }
       while(!r.empty()){ auto it=prev(r.end()); if(it->second==0){r.erase(it);continue;} auto pp=piv.find(it->first); if(pp==piv.end()){ int iv=1; while(iv*it->second%p!=1)iv++; for(auto&x:r)x.second=x.second*iv%p; piv[it->first]=r; rk[d]++; break;} int c=it->second; for(auto&x:pp->second){ int &y=r[x.first]; y=((y-c*x.second)%p+p)%p; } for(auto z=r.begin();z!=r.end();)if(z->second==0)z=r.erase(z);else ++z; } } }
   printf(" | b%d",p); for(int d=0;d<=D;d++)printf(" %lld",rf[d]-rk[d]-(d<D?rk[d+1]:0)); }
  puts(""); fflush(stdout);
 } }
