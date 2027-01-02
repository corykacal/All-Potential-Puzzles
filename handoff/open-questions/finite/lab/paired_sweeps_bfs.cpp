// unrestricted BFS and two-visit BFS for all pairs (G,H) on n=3,4 vertices up to S_n x swap
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
int n; vector<pair<int,int>> E;
int unrestricted(int G,int H){
  int nb=2*n+n*n; static vector<u64> vis; vis.assign((1ull<<nb)/64+1,0);
  // state: P | Q<<n | M<<2n, M row-major M[i][j] bit 2n+i*n+j
  vector<int> rm,cm; for(int i=0;i<n;i++){rm.push_back(1<<i);cm.push_back(1<<i);} 
  for(size_t e=0;e<E.size();e++){int m=(1<<E[e].first)|(1<<E[e].second); if(G>>e&1)rm.push_back(m); if(H>>e&1)cm.push_back(m);}
  vector<vector<u32>> ct(cm.size(),vector<u32>(1<<n));
  for(size_t c=0;c<cm.size();c++)for(int P=0;P<1<<n;P++){u32 x=cm[c]<<n; for(int i=0;i<n;i++)if(P>>i&1)x^=(u32)cm[c]<<(2*n+i*n); ct[c][P]=x;}
  u32 goal=0; for(int i=0;i<n;i++)goal|=1u<<(2*n+i*n+i);
  vector<u32> cur{0},nx; vis[0]=1; int d=0; u32 pm=(1<<n)-1;
  while(!cur.empty()){ d++; nx.clear();
    for(u32 s:cur){ auto go=[&](u32 t){ if(!(vis[t>>6]>>(t&63)&1)){vis[t>>6]|=1ull<<(t&63); nx.push_back(t);} };
      for(int a:rm)go(s^a); for(auto&c:ct)go(s^c[s&pm]); }
    if(vis[goal>>6]>>(goal&63)&1)return d;
    swap(cur,nx);} return -1;}
// two-visit search: state per line: row status 0/1/2, col status 0/1/2 and mask of open col. 
int twovisit(int G,int H){
  // state: P(n), rowclosed(n), rowopen=P since visited once => P bit 1; colclosed n, colopen n, M cols n*n
  typedef u64 S; // layout P:0..n, RC: n.., CO:2n, CC:3n, M col j: 4n+j*n
  vector<int> rm,cm; for(int i=0;i<n;i++){rm.push_back(1<<i);cm.push_back(1<<i);} 
  for(size_t e=0;e<E.size();e++){int m=(1<<E[e].first)|(1<<E[e].second); if(G>>e&1)rm.push_back(m); if(H>>e&1)cm.push_back(m);}
  unordered_set<S> vis{0}; vector<S> cur{0},nx; int d=0; u64 pm=(1<<n)-1;
  while(!cur.empty()){ d++; nx.clear();
    for(S s:cur){ u64 P=s&pm,RC=s>>n&pm,CO=s>>2*n&pm,CC=s>>3*n&pm;
      for(u64 a:rm){ if(a&RC)continue; S t=s^a; t|=(P&a)<<n; if(vis.insert(t).second)nx.push_back(t);} 
      for(u64 b:cm){ if(b&CC)continue; S t=s; bool ok=true; for(int j=0;j<n&&ok;j++)if(b>>j&1){ t^=P<<(4*n+j*n); t^=1ull<<(2*n+j); if(CO>>j&1){ if((t>>(4*n+j*n)&pm)!=(1ull<<j))ok=false; else {t|=1ull<<(3*n+j); t&=~(pm<<(4*n+j*n));}} }
        if(!ok)continue; if(vis.insert(t).second)nx.push_back(t);} 
      }
    for(S t:nx) if((t&pm)==0&&(t>>n&pm)==pm&&(t>>3*n&pm)==pm)return d;
    swap(cur,nx);} return -1;}
int pc(const vector<int>&perm,int G){ // breaks+1 of ordering
  return 0;}
int main(int c,char**v){ n=atoi(v[1]); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j}); int m=E.size();
  vector<vector<int>> perms; vector<int> p(n); iota(p.begin(),p.end(),0); map<pair<int,int>,int> id; for(int e=0;e<m;e++)id[E[e]]=id[{E[e].second,E[e].first}]=e;
  do perms.push_back(p); while(next_permutation(p.begin(),p.end()));
  auto img=[&](vector<int>&q,int G){int r=0; for(int e=0;e<m;e++)if(G>>e&1)r|=1<<id[{q[E[e].first],q[E[e].second]}]; return r;};
  auto path=[&](int G){int b=99; for(auto&q:perms){int x=1; for(int i=0;i+1<n;i++)x+=!(G>>id[{q[i],q[i+1]}]&1); b=min(b,x);} return b;};
  auto ord=[&](int G,int H){int b=99; for(auto&q:perms){int x=2; for(int i=0;i+1<n;i++)x+=!(G>>id[{q[i],q[i+1]}]&1)+!(H>>id[{q[i],q[i+1]}]&1); b=min(b,x);} return b;};
  int cnt=0,bad=0; map<vector<int>,int> hist;
  for(int G=0;G<1<<m;G++)for(int H=G;H<1<<m;H++){ bool can=true; for(auto&q:perms){int a=img(q,G),b=img(q,H); if(a>b)swap(a,b); if(make_pair(a,b)<make_pair(G,H)){can=false;break;}} if(!can)continue;
    cnt++; int f=unrestricted(G,H),g=twovisit(G,H); int lo=2*n+path(G)+path(H),up=2*n+ord(G,H),up0=2*n+2*path(G&H);
    if(f!=g)bad++; printf("%d %d f=%d f2=%d lower=%d order=%d common=%d%s\n",G,H,f,g,lo,up,up0,f!=g?" BAD":""); fflush(stdout); hist[{f-lo,up-f}]++; }
  printf("pairs %d bad %d\n",cnt,bad); for(auto&h:hist)printf("f-lower=%d order-f=%d : %d\n",h.first[0],h.first[1],h.second);
}
