#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// k bars, m places, one symmetric rule for every pair (full S_k), place 0 is on (or on-set S). comp exactness.
int main(int c,char**v){int k=atoi(v[1]),m=atoi(v[2]),allS=atoi(v[3]);int pw[8];pw[0]=1;for(int i=1;i<8;i++)pw[i]=pw[i-1]*m;int N=pw[k];
 static unsigned char X[1<<13][8];static int rd[1<<13],leg[1<<13],q[1<<13],f[1<<13],seen[1<<13],s2[1<<13],L[1<<13];for(int p=0;p<N;p++)for(int i=0;i<k;i++)X[p][i]=p/pw[i]%m;
 int sym=m*(m+1)/2;long found=0,strict=0;
 for(int S=1;S<(allS?(1<<m)-1:2);S++){
 for(int p=0;p<N;p++){rd[p]=0;for(int i=0;i<k;i++)if(S>>X[p][i]&1)rd[p]|=1<<i;}
 for(unsigned r=0;r<(1u<<sym);r++){static unsigned char R[8][8];int b=0;for(int x=0;x<m;x++)for(int y=x;y<m;y++,b++)R[x][y]=R[y][x]=r>>b&1;
  int any=0;for(int x=0;x<m;x++)if((S>>x&1)&&R[x][x])any=1;if(!any)continue;
  int n=0;for(int p=0;p<N;p++){int ok=1;for(int i=0;i<k&&ok;i++)for(int j=i+1;j<k&&ok;j++)ok=R[X[p][i]][X[p][j]];leg[p]=ok;seen[p]=0;s2[p]=0;if(ok)L[n++]=p;}
  // the component of a pose with everything on
  int s=-1;for(int j=0;j<n;j++)if(rd[L[j]]==(1<<k)-1){s=L[j];break;}if(s<0)continue;
  int h=0,t=0;q[t++]=s;seen[s]=1;int good=1;while(h<t){int p=q[h++];if(!rd[p]){good=0;break;}for(int i=0;i<k;i++)for(int d=-1;d<=1;d+=2){int y=X[p][i]+d;if(y<0||y>=m)continue;int z=p+d*pw[i];if(leg[z]&&!seen[z]){seen[z]=1;q[t++]=z;}}}
  if(!good||t<(1<<k)-1)continue;static int ex[64][8];memset(ex,0,sizeof ex);int fib=0;
  for(int a=0;a<t;a++){int p0=q[a];if(s2[p0])continue;fib++;int h2=0,t2=0;f[t2++]=p0;s2[p0]=1;while(h2<t2){int p=f[h2++];for(int i=0;i<k;i++)for(int d=-1;d<=1;d+=2){int y=X[p][i]+d;if(y<0||y>=m)continue;int z=p+d*pw[i];if(!leg[z])continue;if(rd[z]==rd[p]){if(!s2[z]){s2[z]=1;f[t2++]=z;}}else ex[rd[p]][i]=1;}}}
  if(fib!=(1<<k)-1)continue;for(int y=1;y<(1<<k)&&good;y++)for(int i=0;i<k;i++)if((y^(1<<i))&&!ex[y][i])good=0;
  if(good){found++;if(t==n)strict++;if(found<=3){printf("S=%d poses %d of %d forbidden:",S,t,n);for(int x=0;x<m;x++)for(int y=x;y<m;y++)if(!R[x][y])printf(" %d%d",x,y);printf("\n");}}
 }}
 printf("k=%d m=%d found %ld strict %ld\n",k,m,found,strict);}
