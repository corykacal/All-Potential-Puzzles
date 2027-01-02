#include "gear.h"
// all plane labelled trees with two marked corners, up to naming
inline vector<Tray> trees(vector<int> t){ int n=t.size(); vector<Tray> out; // Pruefer
  int tot=1; for(int i=0;i<n-2;i++) tot*=n;
  for(int c=0;c<tot;c++){ vector<int> pr; int x=c; for(int i=0;i<n-2;i++){pr.push_back(x%n);x/=n;} vector<int> deg(n,1); for(int v:pr)deg[v]++; vector<vector<int>> nb(n); auto d=deg; for(int v:pr){ for(int u=0;u<n;u++) if(d[u]==1){ nb[u].push_back(v);nb[v].push_back(u);d[u]--;d[v]--;break;} } int a=-1; for(int u=0;u<n;u++) if(d[u]==1){ if(a<0)a=u; else {nb[a].push_back(u);nb[u].push_back(a);} }
    // cyclic orders: fix first neighbour = parent (root 0: smallest), permute the others
    vector<int> par(n,-1),ord={0}; for(size_t i=0;i<ord.size();i++) for(int v:nb[ord[i]]) if(v!=par[ord[i]]){par[v]=ord[i];ord.push_back(v);}
    for(int k=0;k<n;k++){ sort(nb[k].begin(),nb[k].end()); if(par[k]>=0) swap(*find(nb[k].begin(),nb[k].end(),par[k]),nb[k][0]), sort(nb[k].begin()+1,nb[k].end()); }
    function<void(int)> rec=[&](int k){ if(k==n){ Tray y; y.n=n; for(int i=0;i<n;i++){ y.t[i]=t[i];y.par[i]=par[i];y.deg[i]=nb[i].size(); for(int j=0;j<y.deg[i];j++){y.to[i][j]=nb[i][j];y.slot[i][nb[i][j]]=j;} } y.eg=y.ec=y.dg=y.dc=0;y.fin(); out.push_back(y); return; }
      do rec(k+1); while(next_permutation(nb[k].begin()+1,nb[k].end())); };
    rec(0); }
  return out; }
inline int treeDist(const Tray&y,int a,int b){ vector<int> d(y.n,-1); d[a]=0; vector<int> q={a}; for(size_t i=0;i<q.size();i++) for(int j=0;j<y.deg[q[i]];j++){int v=y.to[q[i]][j]; if(d[v]<0){d[v]=d[q[i]]+1;q.push_back(v);}} return d[b]; }
inline string show(const Tray&y){ string s; for(int k=0;k<y.n;k++){ s+=to_string(y.t[k])+"["; for(int j=0;j<y.deg[k];j++) s+=(j?" ":"")+to_string(y.t[y.to[k][j]]); s+="] "; } s+="in "+to_string(y.t[y.eg])+"/"+to_string(y.ec)+" out "+to_string(y.t[y.dg])+"/"+to_string(y.dc); return s; }
struct Rng{ u64 s; u32 operator()(u32 n){ s^=s<<13;s^=s>>7;s^=s<<17; return (u32)((s>>32)*(u64)n>>32);} };
inline bool okDisc(u32 m,int t){ return !(m&rotl(m,1,t)); }
inline u32 randDisc(Rng&r,int t,int want){ u32 m=0; for(int i=0;i<200&&__builtin_popcount(m)<want;i++){int j=r(t); if(!(m&(rotl(1,j,t)|rotl(1,j+1,t)|rotl(1,j+t-1,t)))) m|=1u<<j;} return m; }
