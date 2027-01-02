#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef unsigned char u8;
const int INF=255;
struct Board{
  int d=3,N=0,goal=-1; vector<array<int,4>> c; vector<array<int,8>> mv; // mv[x][a] a<d positive, a+d negative
  vector<int> def; // bitmask of deficits
  bool build(){
    N=c.size(); sort(c.begin(),c.end()); map<array<int,4>,int> id; for(int i=0;i<N;i++) id[c[i]]=i;
    array<int,4> mx{-99,-99,-99,-99}; for(auto&p:c) for(int j=0;j<4;j++) mx[j]=max(mx[j],p[j]);
    if(!id.count(mx)) return false; goal=id[mx];
    mv.assign(N,{}); def.assign(N,0);
    for(int i=0;i<N;i++){ for(int j=0;j<d;j++){ if(c[i][j]<mx[j]) def[i]|=1<<j;
      for(int s=0;s<2;s++){ auto p=c[i]; int cur=i; while(1){ p[j]+=s?-1:1; auto it=id.find(p); if(it==id.end()) break; cur=it->second;} mv[i][j+s*d]=cur; } } }
    for(int i=0;i<N;i++) if(i!=goal){ bool st=true; for(int j=0;j<d;j++) if(mv[i][j]!=i) st=false; if(st) return false; }
    for(int j=0;j<d;j++){ bool v=false; for(int i=0;i<N;i++) if(def[i]>>j&1) v=true; if(!v) return false; }
    return true; }
  int longest() const { // longest positive path
    vector<int> L(N,-1); function<int(int)> f=[&](int x){ if(L[x]>=0) return L[x]; int b=0; for(int j=0;j<d;j++) if(mv[x][j]!=x) b=max(b,1+f(mv[x][j])); return L[x]=b;}; int r=0; for(int i=0;i<N;i++) r=max(r,f(i)); return r; }
  string show() const { string s; for(auto&p:c){ s+="("; for(int j=0;j<d;j++) s+=to_string(p[j])+(j+1<d?",":""); s+=")"; } return s; }
};
typedef basic_string<u8> St;
inline void act(const Board&B,const St&e,int a,int cap,St&r){ // cap: values>=cap become INF
  r.assign(B.N,INF); for(int x=0;x<B.N;x++) if(e[x]!=INF){ int y=B.mv[x][a]; r[y]=min(r[y],e[x]); if(y!=x){ int v=e[x]+1; if(v<cap) r[x]=min<int>(r[x],v);} } }
inline int ua(const Board&B,const St&e,int a){ int m=INF; for(int x=0;x<B.N;x++) if(B.def[x]>>a&1) m=min<int>(m,e[x]); return m; }
// exact price L_k ; values >=k+1 are INF. returns -1 if over node limit
struct Res{ int L; string w; long nodes; };
inline Res exact(const Board&B,int k,bool pos=false,long lim=3000000,int maxcost=99){
  int K=k+1; St e0(B.N,0); unordered_map<size_t,int> dummy;
  struct Nd{St e;int par;char let;int cost;}; vector<Nd> nd; 
  struct H{size_t operator()(const St&s)const{ return hash<string_view>()(string_view((const char*)s.data(),s.size())); }};
  unordered_map<St,int,H> best; // cost
  auto phi=[&](const St&e){int s=0; for(int a=0;a<B.d;a++) s+=min(ua(B,e,a),K); return s;};
  // pareto by u-vector
  map<int,vector<int>> front; 
  deque<int> q; vector<vector<int>> lev(1); nd.push_back({e0,-1,0,0}); best[e0]=0; lev[0].push_back(0);
  St r; 
  for(int c=0;c<(int)lev.size()&&c<=maxcost;c++){ for(size_t i=0;i<lev[c].size();i++){ int v=lev[c][i]; if(best[nd[v].e]<c) continue; 
      int f=phi(nd[v].e); if(f==B.d*K){ string w; for(int x=v;nd[x].par>=0;x=nd[x].par) w+=nd[x].let; reverse(w.begin(),w.end()); return {B.d*K+c,w,(long)nd.size()}; }
      int key=0; for(int a=0;a<B.d;a++) key=key*300+ua(B,nd[v].e,a)%256; auto&fr=front[key]; bool dom=false; for(int y:fr){ const St&g=nd[y].e; bool ok=true; for(int x=0;x<B.N;x++) if(g[x]<nd[v].e[x]){ok=false;break;} if(ok){dom=true;break;} } if(dom) continue; fr.push_back(v);
      for(int a=0;a<(pos?B.d:2*B.d);a++){ act(B,nd[v].e,a,K,r); int f2=phi(r); int c2=c+1-(f2-f); auto it=best.find(r); if(it!=best.end()&&it->second<=c2) continue; best[r]=c2; const char*nm="XYZWxyzw"; char L= a<B.d? nm[a]: nm[4+a-B.d]; nd.push_back({r,v,L,c2}); while((int)lev.size()<=c2) lev.emplace_back(); lev[c2].push_back(nd.size()-1); if((long)nd.size()>lim) return {-1,"",lim}; }
  } }
  return {-2,"",(long)nd.size()}; }
inline Board rnd(mt19937&g,int a,int b,int c,double p){ while(1){ Board B; uniform_real_distribution<double> U(0,1); for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++) if((x==a-1&&y==b-1&&z==c-1)||U(g)<p) B.c.push_back({x,y,z,0});
   array<int,4> G{a-1,b-1,c-1,0};
   while(1){ set<array<int,4>> s(B.c.begin(),B.c.end()); vector<array<int,4>> k; for(auto&q:B.c){ if(q==G){k.push_back(q);continue;} bool st=true; for(int j=0;j<3;j++){ auto r=q; r[j]++; if(s.count(r)) st=false; } if(!st) k.push_back(q);} if(k.size()==B.c.size()) break; B.c=k; }
   if(B.c.size()>=4&&B.build()) return B; } }
