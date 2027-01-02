// node-lattice thin model 3x3x3: three forests on 3x3 grid graphs. P edge present iff both shadows have the edge. exhaustive max b1 per component.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N 3
// face graph edges: nodes (i,j); edge type A: (i,j)-(i+1,j) index i*N+j (i<N-1) ; type B: (i,j)-(i,j+1) index (N-1)*N + i*(N-1)+j
static int nA=(N-1)*N, nE=2*(N-1)*N;
static int par[64]; static int fd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
int main(){ int M=1<<nE; int*F=malloc(sizeof(int)*M),f=0;
 for(int m=0;m<M;m++){for(int i=0;i<N*N;i++)par[i]=i;int ok=1; for(int e=0;e<nE&&ok;e++)if(m>>e&1){int u,v; if(e<nA){u=e;v=e+N;}else{int k=e-nA,i=k/(N-1),j=k%(N-1);u=i*N+j;v=u+1;} u=fd(u);v=fd(v); if(u==v)ok=0;else par[u]=v;} if(ok)F[f++]=m;}
 printf("forests %d\n",f);
 // XY face: first coord x second y ; XZ: x,z ; YZ: y,z
 // expand to 54-bit edge masks: x-edges (x,y,z): idx x*9+y*3+z (18), y-edges: 18+ x*6 + y*3+z (18), z-edges 36+ x*6+y*2+z (18)
 uint64_t *XY=malloc(8*f),*XZ=malloc(8*f),*YZ=malloc(8*f);
 for(int q=0;q<f;q++){int m=F[q];uint64_t a=0,b=0,c=0; for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int z=0;z<3;z++){
   if(x<2){uint64_t t=1ull<<(x*9+y*3+z); if(m>>(x*3+y)&1)a|=t; if(m>>(x*3+z)&1)b|=t; c|=t;}
   if(y<2){uint64_t t=1ull<<(18+x*6+y*3+z); if(m>>(nA+x*2+y)&1)a|=t; b|=t; if(m>>(y*3+z)&1)c|=t;}
   if(z<2){uint64_t t=1ull<<(36+x*6+y*2+z); a|=t; if(m>>(nA+x*2+z)&1)b|=t; if(m>>(nA+y*2+z)&1)c|=t;}}
   XY[q]=a;XZ[q]=b;YZ[q]=c;}
 int U[54],V[54]; for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int z=0;z<3;z++){int n=x*9+y*3+z; if(x<2){U[x*9+y*3+z]=n;V[x*9+y*3+z]=n+9;} if(y<2){U[18+x*6+y*3+z]=n;V[18+x*6+y*3+z]=n+3;} if(z<2){U[36+x*6+y*2+z]=n;V[36+x*6+y*2+z]=n+1;}}
 long long cnt[30]={0}; int shown=0; int best=0;
 for(int i=0;i<f;i++)for(int j=0;j<f;j++){uint64_t Q=XY[i]&XZ[j]; if(__builtin_popcountll(Q)<12)continue; for(int k=0;k<f;k++){uint64_t P=Q&YZ[k]; int E=__builtin_popcountll(P); if(E<12)continue;
   for(int t=0;t<27;t++)par[t]=t; int cyc=0; uint64_t w=P; while(w){int e=__builtin_ctzll(w);w&=w-1;int u=fd(U[e]),v=fd(V[e]); if(u==v)cyc++;else par[u]=v;}
   cnt[cyc]++; if(cyc>best||(cyc&&shown<3)){best=cyc>best?cyc:best;shown++;printf("b1 %d E %d  %x %x %x\n",cyc,E,F[i],F[j],F[k]);fflush(stdout);} }}
 for(int i=0;i<30;i++)if(cnt[i])printf("b1=%d: %lld\n",i,cnt[i]);}
