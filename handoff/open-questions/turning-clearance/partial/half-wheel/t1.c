#include "hs.h"
#include <time.h>
int main(){init();Bd b;base(&b);show(&b);puts("");for(int h=0;h<2;h++)for(int s=0;s<2;s++){int c;clock_t t=clock();int r=solve(&b,h,s,0,&c,0,0);printf("half %d spin %d: %d moves %d positions %.3f s\n",h,s,r,c,(double)(clock()-t)/CLOCKS_PER_SEC);}printf("bad nested %d gray %d, without marble %d %d\n",bad(&b,0,1),bad(&b,1,1),bad(&b,0,0),bad(&b,1,0));}
