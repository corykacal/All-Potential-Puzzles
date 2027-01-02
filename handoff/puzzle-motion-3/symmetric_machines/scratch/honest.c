#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// start a^k; goal: at least g parts at b. honest: from every reachable pose the goal can be reached with the number at b never falling
#define OK(x,y) ((R>>((x)*m+(y)))&1)
int k,m,circ; int pw[8]; unsigned R;
static int dist[1<<16]; static double cnt[1<<16]; static int q[1<<16],q2[1<<16]; static int stamp[1<<16],good[1<<16],hom[1<<16]; int st=0;
int main(int c,char**v){k=atoi(v[1]);m=atoi(v[2]);circ=atoi(v[3]);int thr=atoi(v[4]);
 pw[0]=1;for(int i=1;i<8;i++)pw[i]=pw[i-1]*m;
 for(R=0;R<(1u<<(m*m));R++){
  unsigned T=0,F=0;for(int x=0;x<m;x++)for(int y=0;y<m;y++)if(OK(x,y)){T|=1u<<(y*m+x);F|=1u<<((m-1-x)*m+(m-1-y));}
  if(T<R||F<R)continue;
  for(int a=0;a<m;a++){if(!OK(a,a))continue;
   st++;int s=0;for(int i=0;i<k;i++)s+=a*pw[i];
   int h=0,t=0;q[t++]=s;dist[s]=0;cnt[s]=1;stamp[s]=st;
   while(h<t){int p=q[h++];int x[8];for(int i=0;i<k;i++)x[i]=p/pw[i]%m;
    for(int i=0;i<k;i++)for(int d=-1;d<=1;d+=2){int y=x[i]+d;if(circ)y=(y+m)%m;else if(y<0||y>=m)continue;
     if(!OK(x[(i+k-1)%k],y)||!OK(y,x[(i+1)%k]))continue;int n=p+(y-x[i])*pw[i];
     if(stamp[n]!=st){stamp[n]=st;dist[n]=dist[p]+1;cnt[n]=cnt[p];q[t++]=n;}
     else if(dist[n]==dist[p]+1)cnt[n]+=cnt[p];}}
   for(int b=0;b<m;b++){if(b==a)continue;
    for(int j=0;j<t;j++){int p=q[j],z=0;for(int i=0;i<k;i++)z+=(p/pw[i]%m==b);hom[p]=z;}
    for(int g=k-1;g<=k;g++){int D=1<<30;double C=0;int mx=0;
     for(int j=0;j<t;j++){int p=q[j];if(hom[p]>=g){mx=1;if(dist[p]<D){D=dist[p];C=cnt[p];}else if(dist[p]==D)C+=cnt[p];}}
     if(!mx||D<thr)continue; if(C>2*k)continue;
     // honest check: backward search from goal poses, allowing hom nonincreasing backward
     int h2=0,t2=0;for(int j=0;j<t;j++)good[q[j]]=0;for(int j=0;j<t;j++)if(hom[q[j]]>=g){good[q[j]]=1;q2[t2++]=q[j];}
     while(h2<t2){int p=q2[h2++];int x[8];for(int i=0;i<k;i++)x[i]=p/pw[i]%m;
      for(int i=0;i<k;i++)for(int d=-1;d<=1;d+=2){int y=x[i]+d;if(circ)y=(y+m)%m;else if(y<0||y>=m)continue;
       if(!OK(x[(i+k-1)%k],y)||!OK(y,x[(i+1)%k]))continue;int n=p+(y-x[i])*pw[i];
       if(!good[n]&&hom[n]<=hom[p]){good[n]=1;q2[t2++]=n;}}}
     printf("%d sol=%g honest=%d R=%u a=%d b=%d need=%d reach=%d good=%d\n",D,C,t2==t,R,a,b,g,t,t2);
    }}}}
}
