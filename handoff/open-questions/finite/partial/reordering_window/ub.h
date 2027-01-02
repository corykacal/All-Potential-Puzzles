#include "nr.h"
// enumerate scripts with no swappable pair (+-1, y); false if more than cap
struct Reduced{ Eval&e; Boards&b; vector<vector<signed char>> W; vector<signed char> w; size_t cap; const Rule*r; int to;
  Reduced(Eval&e):e(e),b(e.b){}
  int via(int v,int s,int d){ for(auto&x:b.nb[v]) if(x.second==s&&e.dist[x.first]==d) return x.first; return -1; }
  bool go(int v,int t,int prev,int last){ if(t==e.L){ W.push_back(w); return W.size()<=cap; } int d=e.L-t-1; for(auto&x:b.nb[v]) if(e.dist[x.first]==d){ if(abs(last)==1&&abs(x.second)!=1){ int u=via(prev,x.second,d+1); if(u>=0&&via(u,last,d)==x.first) continue; } w[t]=x.second; if(!go(x.first,t+1,v,x.second)) return false; } return true; }
  bool run(size_t c){ cap=c; W.clear(); w.assign(e.L,0); return go(b.start,0,-1,0); } };
