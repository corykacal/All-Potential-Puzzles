#include "eval.h"
// dump "rimpk rimpk rimpk rimpk" "tttt tttt tttt" hole
int main(int c,char**v){init();Box X={.F=4,.B=3};for(int i=0;i<4;i++){int x=strtol(v[1+i],0,10);X.pk[i]=x%10;X.rim[i]=(x/100)*8+(x/10)%10;}for(int j=0;j<3;j++)for(int l=0;l<4;l++)X.tee[j][l]=v[5+j][l]-'0';Asm L[200];int n=assemblies(&X,L);int w[4]={0};
for(int i=0;i<n;i++){Card C;solve(&X,&L[i],atoi(v[8]),CAP,&C);if(C.H<0){w[C.why]++;continue;}if(C.H<5)continue;printf("%d%d%d%d %d%d%d H%d n%d mn %d %d %d %d %d mx %d %d %d %d %d use ",L[i].lv[0],L[i].lv[1],L[i].lv[2],L[i].lv[3],L[i].sl[0],L[i].sl[1],L[i].sl[2],C.H,C.size,C.mn[0],C.mn[1],C.mn[2],C.mn[3],C.mn[4],C.mx[0],C.mx[1],C.mx[2],C.mx[3],C.mx[4]);for(int p=0;p<7;p++)printf("%d",C.use[p]);puts("");}printf("blocked %d noway %d big %d\n",w[1],w[2],w[3]);}
