#include <stdio.h>
#include <stdlib.h>
// start a^k, goal: some part reaches b. count shortest solutions
#define OK(x,y) ((R>>((x)*m+(y)))&1)
#define OK_(a) OK(a,a)
int k,m,circ; int pw[8];
static int dist[1<<16]; static double cnt[1<<16]; static int q[1<<16]; static int stamp[1<<16]; int st=0;
int main(int c,char**v){k=atoi(v[1]);m=atoi(v[2]);circ=atoi(v[3]);int thr=atoi(v[4]);
 pw[0]=1;for(int i=1;i<8;i++)pw[i]=pw[i-1]*m;
 for(unsigned R=0;R<(1u<<(m*m));R++){
  for(int a=0;a<m;a++){ if(!OK_(a))continue;
   for(int b=0;b<m;b++){if(b==a)continue;
   st++;int s=0;for(int i=0;i<k;i++)s+=a*pw[i];
   int h=0,t=0;q[t++]=s;dist[s]=0;cnt[s]=1;stamp[s]=st;int D=-1;double C=0;
   while(h<t){int p=q[h++];if(D>=0&&dist[p]>=D)break;int x[8];for(int i=0;i<k;i++)x[i]=p/pw[i]%m;
    for(int i=0;i<k;i++)for(int d=-1;d<=1;d+=2){int y=x[i]+d;if(circ)y=(y+m)%m;else if(y<0||y>=m)continue;
     if(!OK(x[(i+k-1)%k],y)||!OK(y,x[(i+1)%k]))continue;
     if(y==b){D=dist[p]+1;C+=cnt[p];continue;}
     int n=p+(y-x[i])*pw[i];
     if(stamp[n]!=st){stamp[n]=st;dist[n]=dist[p]+1;cnt[n]=cnt[p];q[t++]=n;}
     else if(dist[n]==dist[p]+1)cnt[n]+=cnt[p];}}
   if(D>=thr)printf("%d %g R=%u a=%d b=%d\n",D,C,R,a,b);
  }}}
}
