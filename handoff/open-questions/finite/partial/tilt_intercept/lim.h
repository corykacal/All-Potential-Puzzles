#pragma once
#include "tc.h"
// limit search. e values 0..H (truncated down), INF after pumping. Returns C upper bound & description
struct LR{int C; string w; long nodes;};
static vector<vector<int>> loops3={{0},{1},{2},{0,1},{1,2},{0,2},{0,1,2},{0,2,1}};
inline void actH(const Board&B,const St&e,int a,int H,St&r){ r.assign(B.N,INF); for(int x=0;x<B.N;x++) if(e[x]!=INF){ int y=B.mv[x][a]; r[y]=min(r[y],e[x]); if(y!=x) r[x]=min<int>(r[x],min(H,e[x]+1)); } }
inline LR limitC(const Board&B,int H,bool pos,const vector<vector<int>>&loops,int maxit=14,long lim=3000000,int maxcost=99){
  struct Nd{St e;int par;string let;int cost;}; vector<Nd> nd; struct Hh{size_t operator()(const St&s)const{ return hash<string_view>()(string_view((const char*)s.data(),s.size())); }};
  unordered_map<St,int,Hh> best; map<array<int,4>,vector<int>> front; vector<vector<int>> lev(1); nd.push_back({St(B.N,0),-1,"",0}); best[nd[0].e]=0; lev[0].push_back(0); St r; const char*nm="XYZxyz";
  auto U=[&](const St&e){ array<int,4> u{0,0,0,0}; for(int a=0;a<B.d;a++) u[a]=ua(B,e,a); return u; };
  auto push=[&](const St&s,int v,const string&L,int c){ auto it=best.find(s); if(it!=best.end()&&it->second<=c) return; best[s]=c; nd.push_back({s,v,L,c}); while((int)lev.size()<=c) lev.emplace_back(); lev[c].push_back(nd.size()-1); };
  for(int c=0;c<(int)lev.size()&&c<=maxcost;c++) for(size_t i=0;i<lev[c].size();i++){ int v=lev[c][i]; if(best[nd[v].e]<c) continue; auto u=U(nd[v].e); bool done=true; for(int a=0;a<B.d;a++) if(u[a]!=INF) done=false;
      if(done){ string w; vector<string> p; for(int x=v;nd[x].par>=0;x=nd[x].par) p.push_back(nd[x].let); reverse(p.begin(),p.end()); for(auto&s:p) w+=s; return {c+B.d,w,(long)nd.size()}; }
      auto&fr=front[u]; bool dom=false; for(int y:fr){ const St&g=nd[y].e; bool ok=true; for(int x=0;x<B.N;x++) if(g[x]<nd[v].e[x]){ok=false;break;} if(ok){dom=true;break;} } if(dom) continue; fr.push_back(v);
      for(int a=0;a<(pos?B.d:2*B.d);a++){ actH(B,nd[v].e,a,H,r); auto u2=U(r); int cost=1; bool bad=false; for(int b=0;b<B.d;b++){ if(u[b]==INF){ if(u2[b]!=INF) bad=true; } else cost-=u2[b]-u[b]; } if(bad) continue; if(a<B.d&&u[a]==INF) continue; push(r,v,string(1,nm[a<B.d?a:a-B.d+3]),c+cost); if((long)nd.size()>lim) return {-1,"",lim}; }
      // pumps
      for(auto&lp:loops){ bool ok=true; int S=0; for(int a:lp){ if(u[a]==INF) ok=false; S|=1<<a; } if(!ok) continue; St e=nd[v].e; auto uu=u; 
        for(int it=0;it<maxit&&ok;it++){ St s=e; for(int a:lp){ act(B,e,a,250,r); auto u2=U(r); if(u2[a]!=uu[a]+1){ok=false;break;} e=r; uu=u2; } if(!ok) break; bool g=true; for(int x=0;x<B.N;x++){ int need=(B.def[x]&S)?1:0; if(s[x]!=INF&&e[x]!=INF&&e[x]<s[x]+need) g=false; if(s[x]==INF&&e[x]!=INF) g=false; } if(g){ for(int x=0;x<B.N;x++) if(B.def[x]&S) e[x]=INF; string L; for(int j=0;j<it;j++) for(int a:lp) L+=nm[a]; L+="("; for(int a:lp) L+=nm[a]; L+=")*"; for(int x=0;x<B.N;x++) if(e[x]!=INF&&e[x]>H) e[x]=H; push(e,v,L,c); break; } } }
  }
  return {-2,"",(long)nd.size()}; }
