#include "types.h"
// every pattern of three small gears through the general solver, mazes up to turning
int main(int c,char**v){ int t[3]={atoi(v[1]),atoi(v[2]),atoi(v[3])},mn=atoi(v[4]); Tray y; y.n=3; for(int i=0;i<3;i++)y.t[i]=t[i]; y.par[0]=1;y.par[1]=-1;y.par[2]=1; 
  // root must be gear 0 in the solver, so name the middle wheel 0
  y.t[0]=t[1];y.t[1]=t[0];y.t[2]=t[2];y.par[0]=-1;y.par[1]=y.par[2]=0;y.deg[0]=2;y.deg[1]=y.deg[2]=1;y.to[0][0]=1;y.to[0][1]=2;y.to[1][0]=y.to[2][0]=0;y.slot[0][1]=0;y.slot[0][2]=1;y.slot[1][0]=y.slot[2][0]=0;y.eg=1;y.ec=0;y.dg=2;y.dc=0;y.fin();
  static Solver S; vector<u32> D[3]; for(int k=0;k<3;k++) for(u32 m=0;m<(1u<<y.t[k]);m++) if(okDisc(m,y.t[k])&&__builtin_popcount(m)>=mn) D[k].push_back(m);
  long all=0,sol=0,oall=0,osol=0; map<int,long> H; for(u32 a:D[0])for(u32 b:D[1])for(u32 d:D[2]){ u32 P[3]={a,b,d}; int h=S.solve(y,P); all++; sol+=h>=0; H[h]++; bool low=true; for(int r=1;r<y.L&&low;r++){ array<u32,3> q={rotl(a,r,y.t[0]),rotl(b,r,y.t[1]),rotl(d,r,y.t[2])}; if(q<array<u32,3>{a,b,d}) low=false; } if(low){oall++;osol+=h>=0;} }
  printf("%d-%d-%d min %d: patterns %ld solvable %ld | mazes %ld solvable %ld | hops",t[0],t[1],t[2],mn,all,sol,oall,osol); for(auto&p:H) printf(" %d:%ld",p.first,p.second); puts(""); }
