#include "types.h"
int main(int c,char**v){ int steps=atoi(v[1]),minN=atoi(v[2]); vector<int> t; for(int i=3;i<c;i++) t.push_back(atoi(v[i])); static Solver S; Rng r{88172645463325252ull}; map<tuple<int,int>,pair<int,string>> best; map<tuple<int,int>,int> cnt;
  for(auto y:trees(t)) { int n=y.n; vector<pair<int,int>> cor; for(int k=0;k<n;k++)for(int j=0;j<y.deg[k];j++)cor.push_back({k,j}); int mx=0;
    for(size_t a=0;a<cor.size();a++) for(size_t b=a+1;b<cor.size();b++){ y.eg=cor[a].first;y.ec=cor[a].second;y.dg=cor[b].first;y.dc=cor[b].second; int d=treeDist(y,y.eg,y.dg); int bb=-1; u32 BP[6];
      for(int rs=0;rs<4;rs++){ u32 P[6]; for(int k=0;k<n;k++){ do P[k]=randDisc(r,y.t[k],minN+r(3)); while(__builtin_popcount(P[k])<minN);} int now=S.solve(y,P);
        for(int s=0;s<steps;s++){ int k=r(n); u32 o=P[k]; int w=r(3); if(w!=1&&__builtin_popcount(o)>minN){ int z=r(__builtin_popcount(o)); u32 m=o; while(z--) m&=m-1; P[k]&=~(m&-m);} if(w){ u32 q=P[k]|1u<<r(y.t[k]); if(okDisc(q,y.t[k]))P[k]=q; } int h=S.solve(y,P); if(h<now) P[k]=o; else now=h; if(now>bb){bb=now;memcpy(BP,P,sizeof P);} } }
      auto key=make_tuple(d,bb); cnt[key]++; if(!best.count({d,bb})){ string s=show(y)+" |"; for(int k=0;k<n;k++){ s+=" "; for(int i=0;i<y.t[k];i++) s+=BP[k]>>i&1?'1':'0'; } best[{d,bb}]={bb,s}; } } }
  for(auto&p:cnt) printf("dist %d max %d types %d  e.g. %s\n",get<0>(p.first),get<1>(p.first),p.second,best[p.first].second.c_str()); }
