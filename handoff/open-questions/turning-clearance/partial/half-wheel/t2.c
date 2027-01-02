#include "hs.h"
/* all boards within k edits: one edit flips a rim sign, flips a tooth, or moves a hole */
static int hist[5][4][60];static int nshown;static long tested;static int K;
static void test(Bd*b,int k){int c;tested++;int p=solve(b,0,0,0,&c,0,0);int n0=c;if(p!=14)return;int f=solve(b,0,1,1,&c,0,0);if(f!=14)return;
 int hf=solve(b,1,1,1,&c,0,0);hist[k][0][hf<0?59:hf]++;if(hf==14){int h=solve(b,1,0,1,&c,0,0);printf("edits %d ",k);show(b);printf(" | plain 14 (%d) fast 14 half %d half+fast %d | nested-bad %d gray-bad %d, bars only %d %d\n",n0,h,hf,bad(b,0,1),bad(b,1,1),bad(b,0,0),bad(b,1,0));}}
static void rec(Bd*b,int from,int k,int left){if(k&&!left){test(b,k);return;}if(!left)return;
 for(int e=from;e<84;e++){Bd c=*b;int nf=e+1;if(e<27)c.rim[e/9]^=1<<(e%9);else if(e<60)c.comb[(e-27)/11]^=1<<((e-27)%11);else{int w=(e-60)/8;c.hole[w]=(c.hole[w]+1+(e-60)%8)%9;nf=60+8*(w+1);}
  rec(&c,nf,k+1,left-1);}}
int main(int a,char**v){init();Bd b;base(&b);for(K=1;K<=atoi(v[1]);K++){tested=0;rec(&b,0,0,K);fprintf(stderr,"edits %d tested %ld, plain=fast=14: half+fast histogram",K,tested);for(int i=0;i<60;i++)if(hist[K][0][i])fprintf(stderr," %d:%d",i,hist[K][0][i]);fprintf(stderr,"\n");}}
