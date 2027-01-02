// cyclic symmetric, node lattice N=4, forests F (24 edges). faces: (x,y),(y,z),(z,x) all use F. also variant with transposes: see flag
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N 4
static int nA=(N-1)*N,nE=2*(N-1)*N; static int par[64],cy[64]; static inline int fd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
int main(int c,char**v){ long long cnt[40]={0},cntc[40]={0},forests=0; int best=0;
 #define A(m,i,j) ((m>>((i)*N+(j)))&1)
 #define B(m,i,j) ((m>>(nA+(i)*(N-1)+(j)))&1)
 for(unsigned m=0;m<1u<<nE;m++){ for(int i=0;i<N*N;i++)par[i]=i;int ok=1; for(unsigned w=m;w&&ok;w&=w-1){int e=__builtin_ctz(w),u,vv; if(e<nA){u=e;vv=e+N;}else{int k=e-nA;u=(k/(N-1))*N+k%(N-1);vv=u+1;} u=fd(u);vv=fd(vv);if(u==vv)ok=0;else par[u]=vv;} if(!ok)continue; forests++;
  for(int i=0;i<64;i++){par[i]=i;cy[i]=0;} int tot=0;
  for(int x=0;x<N;x++)for(int y=0;y<N;y++)for(int z=0;z<N;z++){int n=(x*N+y)*N+z;
   if(x<N-1&&A(m,x,y)&&B(m,z,x)){int u=fd(n),w=fd(n+16);if(u==w){cy[u]++;tot++;}else{par[u]=w;cy[w]+=cy[u];}}
   if(y<N-1&&B(m,x,y)&&A(m,y,z)){int u=fd(n),w=fd(n+4);if(u==w){cy[u]++;tot++;}else{par[u]=w;cy[w]+=cy[u];}}
   if(z<N-1&&A(m,z,x)&&B(m,y,z)){int u=fd(n),w=fd(n+1);if(u==w){cy[u]++;tot++;}else{par[u]=w;cy[w]+=cy[u];}}}
  cnt[tot]++; int mc=0;for(int i=0;i<64;i++)if(par[i]==i&&cy[i]>mc)mc=cy[i]; cntc[mc]++; if(mc>best){best=mc;printf("component b1 %d total %d mask %x\n",mc,tot,m);fflush(stdout);} }
 printf("forests %lld\n",forests); for(int i=0;i<40;i++)if(cnt[i]||cntc[i])printf("%d: total %lld  max component %lld\n",i,cnt[i],cntc[i]);}
