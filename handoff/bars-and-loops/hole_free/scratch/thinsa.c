// simulated annealing: three forests on NxN node grids; maximise b1 of one component of P (edge model, thin faces)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
static int N,nA,nE; static uint64_t rs=88172645463325252ull; static inline uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;} static double U(){return (rnd()>>11)*(1.0/9007199254740992.0);}
static char F[3][200],Bst[3][200]; static int par[1000],cy[1000],sz[1000]; static int fd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
static void ends(int e,int*u,int*v){if(e<nA){*u=e;*v=e+N;}else{int k=e-nA,i=k/(N-1),j=k%(N-1);*u=i*N+j;*v=*u+1;}}
static int acyc(char*f){for(int i=0;i<N*N;i++)par[i]=i;for(int e=0;e<nE;e++)if(f[e]){int u,v;ends(e,&u,&v);u=fd(u);v=fd(v);if(u==v)return 0;par[u]=v;}return 1;}
static int tot,bestc; static double score(){ int n3=N*N*N; for(int i=0;i<n3;i++){par[i]=i;cy[i]=0;sz[i]=0;} tot=0;int E=0;
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)for(int z=0;z<N;z++){int n=(x*N+y)*N+z;
  if(x<N-1&&F[0][x*N+y]&&F[1][x*N+z]){E++;int u=fd(n),v=fd(n+N*N);if(u==v){cy[u]++;tot++;}else{par[u]=v;cy[v]+=cy[u];}}
  if(y<N-1&&F[0][nA+x*(N-1)+y]&&F[2][y*N+z]){E++;int u=fd(n),v=fd(n+N);if(u==v){cy[u]++;tot++;}else{par[u]=v;cy[v]+=cy[u];}}
  if(z<N-1&&F[1][nA+x*(N-1)+z]&&F[2][nA+y*(N-1)+z]){E++;int u=fd(n),v=fd(n+1);if(u==v){cy[u]++;tot++;}else{par[u]=v;cy[v]+=cy[u];}}}
 bestc=0;int big=0;for(int i=0;i<n3;i++){if(par[i]==i&&cy[i]>bestc)bestc=cy[i]; int r=fd(i);sz[r]++;if(sz[r]>big)big=sz[r];} return 3.0*bestc+1.0*tot+0.004*E+0.01*big;}
int main(int c,char**v){N=atoi(v[1]);rs^=(uint64_t)atoi(v[2])*0x9E3779B97F4A7C15ull;double sec=atof(v[3]);nA=(N-1)*N;nE=2*nA; double bs=-1; long it=0,maxit=(long)(sec*1e6*40/(N*N*N)); double T0=1.0,T1=0.05; int gb=0,gt=0;
 for(int rep=0;rep<20;rep++){ memset(F,0,sizeof F); double s=score(); for(long k=0;k<maxit/20;k++){double T=T0*pow(T1/T0,(double)k/(maxit/20)); int f=rnd()%3,e=rnd()%nE; char old[200];memcpy(old,F[f],nE); F[f][e]^=1; if(rnd()%2){int e2=rnd()%nE;F[f][e2]^=1;} if(!acyc(F[f])){ // remove a random cycle edge: try random removals
    int ok=0;for(int t=0;t<6&&!ok;t++){int e3=rnd()%nE;if(F[f][e3]&&e3!=e){F[f][e3]=0;ok=acyc(F[f]);}} if(!ok){memcpy(F[f],old,nE);continue;}}
   double ns=score(); if(ns>=s||U()<exp((ns-s)/T)){s=ns; if(bestc>gb||(bestc==gb&&tot>gt)){gb=bestc;gt=tot;memcpy(Bst,F,sizeof F);printf("N %d best component b1 %d total %d score %.3f\n",N,gb,gt,s);fflush(stdout);}} else memcpy(F[f],old,nE);} }
 for(int f=0;f<3;f++){puts("face");for(int i=0;i<N;i++){for(int j=0;j<N;j++){putchar('o');if(j<N-1)putchar(Bst[f][nA+i*(N-1)+j]?'-':' ');}putchar('\n');if(i<N-1){for(int j=0;j<N;j++){putchar(Bst[f][i*N+j]?'|':' ');putchar(' ');}putchar('\n');}}}
}
