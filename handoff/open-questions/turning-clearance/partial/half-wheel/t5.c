#include "gs.h"
int main(){ginit();Bd b;base(&b);int c,n;uint64_t p[100];
 for(int mode=1;mode<3;mode++){int r=gsolve(&b,mode,mode==1,1,&c,p,&n);printf("mode %d moves %d\n",mode,r);
  for(int x=n-1;x>=0;x--){St s=up(p[x]);printf("%c ",s.w==1?'v':'^');for(int i=0;i<3;i++){int q=s.p[i];if(q<9)printf("%d    ",q);else{int f=W[i].bk[q][0];while(f>=9)f=W[i].bk[f][0];printf("%d+%x%s",f,W[i].mask[q],"  ");}}
   printf("| bars %d %d %d marble %d |",s.o[0],s.o[1],s.o[2],s.k);
   for(int j=0;j<3;j++){int p=s.o[j]+s.w;if(p<0||p>H){printf(" b%d:stop",j);continue;}printf(" b%d:",j);for(int i=0;i<3;i++)if(lv[i][j][p]&&(W[i].mask[s.p[i]]>>j&1)){int q=s.p[i];if(q<9)printf("w%d ",i);else{int l=q,g=q;while(l>=9)l=W[i].bk[l][0];while(g>=9)g=W[i].f[g][0];int L=W[i].mask[l]>>j&1,R=W[i].mask[g]>>j&1;printf("w%d%s ",i,L&&R?"LR":L?"L":"R");}}}
   puts("");}}}
