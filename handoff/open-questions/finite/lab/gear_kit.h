#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
struct Tray{ int n; int t[6],par[6],deg[6],to[6][6],slot[6][6]; int L; int eg,ec,dg,dc; 
  void fin(){ L=1; for(int k=0;k<n;k++) L=L/__gcd(L,t[k])*t[k]; }
};
inline u32 rotl(u32 m,int j,int t){ j%=t; if(j<0) j+=t; u32 f=t==32?~0u:((1u<<t)-1); return j?((m<<j)|(m>>(t-j)))&f:m; }
struct Solver{ // arcs by sweeping each notch once round its whole period
  int arc[6][6*250*24]; // event index -> arc of the interval before it
  vector<int> head,nxt,dst; int arcs; vector<int> dist; vector<char> isEnd; vector<int> gearOf;
  vector<pair<int,int>> edges; vector<vector<int>> adj;
  // id of event (gear k, label T, slot j): arc containing it if open
  int A[6][6][260];
  int solve(const Tray&y,const u32*P,int*wrong=nullptr,bool full=false){
    int n=y.n,L=y.L; arcs=0; edges.clear(); gearOf.clear();
    static thread_local vector<int> starts; starts.clear(); isEnd.clear();
    static int inE[6][260]; 
    for(int k=0;k<n;k++){ int t=y.t[k],d=y.deg[k];
      for(u32 m=P[k];m;m&=m-1){ int p=__builtin_ctz(m); int laps=L/t,N=laps*d;
        // event i: lap i/d slot i%d ; open?
        static bool op[4000]; int first=-1;
        for(int i=0,T=p,l=0;l<laps;l++,T+=t) for(int j=0;j<d;j++,i++){ int q=y.to[k][j]; op[i]=P[q]>>(T%y.t[q])&1; if(!op[i]&&first<0) first=i; }
        int cur=-1; int base=first<0?0:first;
        auto fresh=[&](){ cur=arcs++; gearOf.push_back(k); isEnd.push_back(0); };
        if(first<0) fresh();
        for(int z=0;z<N;z++){ int i=(base+z)%N; int T=p+t*(i/d),j=i%d;
          if(!op[i]) fresh(); 
          A[k][j][T]=op[i]?cur:-1;
          // interval after event i is corner j
          if(k==y.eg&&j==y.ec) starts.push_back(cur);
          if(k==y.dg&&j==y.dc) isEnd[cur]=1;
        } } }
    adj.assign(arcs,{});
    for(int b=1;b<n;b++){ int a=y.par[b],j=y.slot[a][b]; for(int T=0;T<L;T++) if((P[a]>>(T%y.t[a])&1)&&(P[b]>>(T%y.t[b])&1)){ int u=A[a][j][T],v=A[b][0][T]; adj[u].push_back(v); adj[v].push_back(u);} }
    dist.assign(arcs,-1); static thread_local vector<int> q; q.clear();
    for(int s:starts) if(dist[s]<0){dist[s]=0;q.push_back(s);}
    int best=-1;
    for(size_t h=0;h<q.size();h++){ int u=q[h]; if(isEnd[u]&&best<0){best=dist[u]; if(!full) return best;} for(int v:adj[u]) if(dist[v]<0){dist[v]=dist[u]+1;q.push_back(v);} }
    return best; }
};
inline bool readTray(istream&f,Tray&y,u32*P){ if(!(f>>y.n)) return false; int n=y.n; for(int k=0;k<n;k++)f>>y.t[k]; for(int k=0;k<n;k++)f>>y.par[k];
  for(int k=0;k<n;k++){ f>>y.deg[k]; for(int j=0;j<y.deg[k];j++){f>>y.to[k][j]; y.slot[k][y.to[k][j]]=j;} } f>>y.eg>>y.ec>>y.dg>>y.dc; for(int k=0;k<n;k++) f>>P[k]; y.fin(); return true; }
// coset representatives of turning the whole train
inline vector<array<int,6>> settings(const Tray&y){ vector<array<int,6>> r(1); r[0].fill(0); int l=y.t[0]; for(int k=1;k<y.n;k++){ int g=__gcd(l,y.t[k]); l=l/g*y.t[k]; vector<array<int,6>> s; for(auto&a:r) for(int j=0;j<g;j++){auto b=a;b[k]=j;s.push_back(b);} r=s;} return r; }
