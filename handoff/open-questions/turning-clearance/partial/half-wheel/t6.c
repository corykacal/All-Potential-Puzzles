#include "gs.h"
int main(){ginit();Bd b,v;base(&b);int c;
 for(int x=0;x<2;x++){v=b;if(x)v.comb[1]^=1<<4;show(&v);puts("");
  for(SIDE=0;SIDE<2;SIDE++)for(int mode=0;mode<4;mode++)for(int sp=0;sp<3;sp++){int r=gsolve(&v,mode,sp,1,&c,0,0);printf("   side %d mode %d spin %d: %d moves\n",SIDE,mode,sp,r);fflush(stdout);}}
 SIDE=0;for(int k=0;k<4;k++){v=b;v.comb[1]^=1<<4;if(k<3)v.comb[k]=0;printf("without bar %d: %d\n",k+1,gsolve(&v,0,0,1,&c,0,0));}}
