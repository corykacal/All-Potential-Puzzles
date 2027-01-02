// exhaustive: dial m places (path or ring), two bars with L places each, all contact sets; longest shortest play
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int m,L,ring;
int main(int c,char**v){m=atoi(v[1]);L=atoi(v[2]);ring=atoi(v[3]);int B=m*L;long N=1L<<B;int best=-1;
 int n=m*L*L;static int d[200],q[200];static int nb[200][6],nn[200];
 for(int a=0;a<m;a++)for(int x=0;x<L;x++)for(int y=0;y<L;y++){int p=(a*L+x)*L+y;nn[p]=0;
  if(x)nb[p][nn[p]++]=p-L; if(x<L-1)nb[p][nn[p]++]=p+L; if(y)nb[p][nn[p]++]=p-1; if(y<L-1)nb[p][nn[p]++]=p+1;
  if(a||ring)nb[p][nn[p]++]=((a+m-1)%m*L+x)*L+y; if((a<m-1)||ring)nb[p][nn[p]++]=((a+1)%m*L+x)*L+y;}
 long cnt=0;
 for(long X=0;X<N;X++)for(long Y=X;Y<N;Y++){ // symmetry swap
  unsigned char ok[200];int tot=0;for(int p=0;p<n;p++){int a=p/(L*L),x=p/L%L,y=p%L;ok[p]=(X>>(a*L+x)&1)&&(Y>>(a*L+y)&1);tot+=ok[p];}
  if(tot<=best)continue;
  int seen[200]={0};
  for(int s=0;s<n;s++)if(ok[s]){
   memset(d,-1,sizeof(int)*n);int h=0,t=0;q[t++]=s;d[s]=0;while(h<t){int p=q[h++];for(int i=0;i<nn[p];i++){int r=nb[p][i];if(ok[r]&&d[r]<0){d[r]=d[p]+1;q[t++]=r;}}}
   int e=d[q[t-1]];if(e>best){best=e;cnt=0;printf("%d: X",e);for(int a=0;a<m;a++){printf(" ");for(int x=0;x<L;x++)printf("%ld",X>>(a*L+x)&1);}printf("  Y");for(int a=0;a<m;a++){printf(" ");for(int x=0;x<L;x++)printf("%ld",Y>>(a*L+x)&1);}printf("  from %d%d%d to %d%d%d\n",s/(L*L),s/L%L,s%L,q[t-1]/(L*L),q[t-1]/L%L,q[t-1]%L);fflush(stdout);}
   if(t<=best&&t==tot)break;
  }}
 printf("m=%d L=%d ring=%d best %d\n",m,L,ring,best);}
