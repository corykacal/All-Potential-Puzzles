#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// ring of k equal parts, m places, rule R(x_i,x_{i+1}); start a^k, goal b^k
int k,m,circ; int pw[8];
static int dist[1<<16]; static double cnt[1<<16]; static int q[1<<16]; static int stamp[1<<16]; int st=0;
int main(int c,char**v){k=atoi(v[1]);m=atoi(v[2]);circ=atoi(v[3]);int thr=atoi(v[4]);
 pw[0]=1;for(int i=1;i<8;i++)pw[i]=pw[i-1]*m;
 int best=0;
 for(unsigned R=0;R<(1u<<(m*m));R++){
  #define OK(x,y) ((R>>((x)*m+(y)))&1)
  for(int a=0;a<m;a++){ if(!OK(a,a))continue; 
   int any=0;for(int b=0;b<m;b++)if(b!=a&&OK(b,b))any=1; if(!any)continue;
   st++;int s=0;for(int i=0;i<k;i++)s+=a*pw[i];
   int h=0,t=0;q[t++]=s;dist[s]=0;cnt[s]=1;stamp[s]=st;
   while(h<t){int p=q[h++];int x[8];for(int i=0;i<k;i++)x[i]=p/pw[i]%m;
    for(int i=0;i<k;i++)for(int d=-1;d<=1;d+=2){int y=x[i]+d;if(circ)y=(y+m)%m;else if(y<0||y>=m)continue;
     if(!OK(x[(i+k-1)%k],y)||!OK(y,x[(i+1)%k]))continue;int n=p+(y-x[i])*pw[i];
     if(stamp[n]!=st){stamp[n]=st;dist[n]=dist[p]+1;cnt[n]=cnt[p];q[t++]=n;}
     else if(dist[n]==dist[p]+1)cnt[n]+=cnt[p];}}
   for(int b=0;b<m;b++){if(b==a||!OK(b,b))continue;int g=0;for(int i=0;i<k;i++)g+=b*pw[i];
    if(stamp[g]!=st)continue; if(dist[g]>=thr) printf("%d %g R=%u a=%d b=%d reach=%d\n",dist[g],cnt[g],R,a,b,t);}
  }}
}
