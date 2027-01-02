#include "gs.h"
static long n14,rob;static int maxw;
static void test(Bd*b,int k){int c;int p=solve(b,0,0,1,&c,0,0);if(p<13)return;int f=solve(b,0,1,1,&c,0,0);if(f!=p)return;int hf=solve(b,1,1,1,&c,0,0);if(hf!=p)return;n14++;
 int w[3],mx=0;for(int j=0;j<3;j++){Bd v=*b;v.comb[j]=0;w[j]=solve(&v,0,0,1,&c,0,0);if(w[j]>mx)mx=w[j];if(w[j]<0)mx=99;}
 int g=gsolve(b,2,1,1,&c,0,0);if(g==p)rob++;if(mx>p-1)return;
 printf("edits %d ",k);show(b);printf(" | moves %d any edges %d without %d %d %d nested-bad %d\n",p,g,w[0],w[1],w[2],bad(b,0,1));fflush(stdout);}
static void rec(Bd*b,int from,int k,int left){if(k&&!left){test(b,k);return;}if(!left)return;
 for(int e=from;e<84;e++){Bd c=*b;int nf=e+1;if(e<27)c.rim[e/9]^=1<<(e%9);else if(e<60)c.comb[(e-27)/11]^=1<<((e-27)%11);else{int w=(e-60)/8;c.hole[w]=(c.hole[w]+1+(e-60)%8)%9;nf=60+8*(w+1);}
  rec(&c,nf,k+1,left-1);}}
int main(int a,char**v){init();ginit();Bd b;base(&b);int K=atoi(v[1]);rec(&b,0,0,K);fprintf(stderr,"edits %d: half-safe %ld, safe for any edges %ld\n",K,n14,rob);}
