// two arms + ship, phases without any part turning back. T=64
typedef unsigned __int128 W; typedef unsigned char u8;
#include <string.h>
#define T 128
#define MD 160
static inline W rl(W x,int k){return (x<<k)|(x>>(128-k));} static inline W rr(W x,int k){return (x>>k)|(x<<(128-k));}
static inline W f1(W s,W m,int dir){if(!s)return 0;W a=s,p=m;if(dir)for(int k=1;k<128;k<<=1){a|=p&rl(a,k);p&=rl(p,k);}else for(int k=1;k<128;k<<=1){a|=p&rr(a,k);p&=rr(p,k);}return a;}
int phases2(int D,const u8*A0,const u8*A1,const u8*B,int maxk,int minpop,long*cnt,int*first,u8*dep){
  static W L[MD][T],S[MD][T],Q[MD][T],N[MD][T];W bb[T];
  for(int a=0;a<T;a++){bb[a]=0;for(int e=0;e<T;e++)bb[a]|=(W)B[a*T+e]<<e;}
  for(int d=0;d<D;d++){W z=0;for(int e=0;e<T;e++)z|=(W)A1[d*T+e]<<e;for(int a=0;a<T;a++)L[d][a]=A0[d*T+a]?z&bb[a]:0;}
  memset(S,0,sizeof S);memcpy(S[D-1],L[D-1],sizeof(W)*T);int K=0;if(dep)memset(dep,0,D*T*T);
  for(int k=1;k<=maxk;k++){memcpy(N,S,sizeof N);
    for(int sg=0;sg<8;sg++){if(k==1&&(sg&1))continue;memcpy(Q,S,sizeof Q);int sd=sg&1,sa=sg>>1&1,se=sg>>2&1;
      for(int dd=0;dd<D;dd++){int d=sd?dd:D-1-dd,p=sd?d-1:d+1;W any=0;for(int a=0;a<T;a++){if(p>=0&&p<D)Q[d][a]|=Q[p][a]&L[d][a];Q[d][a]=f1(Q[d][a],L[d][a],se);any|=Q[d][a];}
        if(any)for(int c=1,aa=0;aa<4*T&&(c||aa%T);aa++){if(aa%T==0)c=0;int a=sa?aa%T:T-1-aa%T,an=sa?(a+T-1)%T:(a+1)%T;W v=Q[d][an]&L[d][a]&~Q[d][a];if(v){Q[d][a]=f1(Q[d][a]|v,L[d][a],se);c=1;}}}
      for(int d=0;d<D;d++)for(int a=0;a<T;a++)N[d][a]|=Q[d][a];}
    long pc=0;int f=-1;for(int d=0;d<D;d++)for(int a=0;a<T;a++){W v=N[d][a]&~S[d][a];if(v){pc+=__builtin_popcountll((unsigned long long)v)+__builtin_popcountll((unsigned long long)(v>>64));if(f<0)f=d;if(dep)for(int e=0;e<T;e++)if(v>>e&1)dep[(d*T+a)*T+e]=k;}}
    memcpy(S,N,sizeof S);cnt[k]=pc;first[k]=f;if(!pc)break;if(pc>=minpop)K=k;}
  return K;}
