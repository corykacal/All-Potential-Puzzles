#include "gs.h"
int main(){ginit();Bd b,v;base(&b);int c;
 const char*nm[4]={"printed board","bar 2 tooth 5 added","bar 3 tooth 2 removed","bar 3 tooth 3 added"};
 for(int x=0;x<4;x++){v=b;if(x==1)v.comb[1]^=1<<4;if(x==2)v.comb[2]^=1<<1;if(x==3)v.comb[2]^=1<<2;show(&v);printf(" %s\n",nm[x]);
  for(int mode=0;mode<5;mode++)for(int sp=0;sp<2;sp++){int r=gsolve(&v,mode,sp,0,&c,0,0);printf("   mode %d spin %d: %d moves, %d positions\n",mode,sp,r,c);fflush(stdout);}}}
