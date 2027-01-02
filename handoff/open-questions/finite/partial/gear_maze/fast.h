#include "types.h"
struct Fast{ // same model as Solver, without allocations
  static const int M=9000; short evJ[M],evT[M]; int from[M],to[M],gear[M]; signed char dist[M]; bool end_[M]; int arcs; int A[6][6][260]; int q[M]; int starts[M];
  int solve(const Tray&y,const u32*P,int stopAt=99){ int n=y.n,L=y.L,ev=0,ns=0; arcs=0; static bool op[600];
    for(int k=0;k<n;k++){ int t=y.t[k],d=y.deg[k],N=L/t*d; for(u32 m=P[k];m;m&=m-1){ int p=__builtin_ctz(m),first=-1; 
        for(int i=0,T=p;T<L;T+=t) for(int j=0;j<d;j++,i++){ int o=y.to[k][j]; op[i]=P[o]>>(T%y.t[o])&1; if(!op[i]&&first<0) first=i; }
        int base=first<0?0:first; if(first<0){ gear[arcs]=k; from[arcs]=ev; end_[arcs]=0; dist[arcs]=-1; arcs++; }
        for(int z=0,i=base;z<N;z++,i=i+1==N?0:i+1){ int T=p+t*(i/d),j=i%d; if(!op[i]){ if(z||first<0) to[arcs-1]=ev; gear[arcs]=k; from[arcs]=ev; end_[arcs]=0; dist[arcs]=-1; arcs++; } else { evJ[ev]=j; evT[ev]=T; ev++; A[k][j][T]=arcs-1; }
          if(k==y.eg&&j==y.ec) starts[ns++]=arcs-1; if(k==y.dg&&j==y.dc) end_[arcs-1]=1; }
        to[arcs-1]=ev; } }
    int h=0,e=0; for(int i=0;i<ns;i++) if(dist[starts[i]]<0){dist[starts[i]]=0;q[e++]=starts[i];}
    for(;h<e;h++){ int u=q[h],k=gear[u]; if(end_[u]) return dist[u]; for(int i=from[u];i<to[u];i++){ int j=evJ[i],o=y.to[k][j],w=A[o][y.slot[o][k]][evT[i]]; if(dist[w]<0){dist[w]=dist[u]+1;q[e++]=w;} } }
    return -1; } };
