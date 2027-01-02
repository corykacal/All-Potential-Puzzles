#include <stdio.h>
#include <stdlib.h>
// mode 0: start a^k, farthest pose with a unique shortest play. mode 1: p -> rotated p, unique
#define OK(x,y) ((R>>((x)*m+(y)))&1)
int k,m,circ,mode; int pw[8];
static int dist[1<<16]; static double cnt[1<<16]; static int q[1<<16]; static int stamp[1<<16]; int st=0; static int done[1<<16];
unsigned R; 
int bfs(int s){st++;int h=0,t=0;q[t++]=s;dist[s]=0;cnt[s]=1;stamp[s]=st;
   while(h<t){int p=q[h++];int x[8];for(int i=0;i<k;i++)x[i]=p/pw[i]%m;
    for(int i=0;i<k;i++)for(int d=-1;d<=1;d+=2){int y=x[i]+d;if(circ)y=(y+m)%m;else if(y<0||y>=m)continue;
     if(!OK(x[(i+k-1)%k],y)||!OK(y,x[(i+1)%k]))continue;int n=p+(y-x[i])*pw[i];
     if(stamp[n]!=st){stamp[n]=st;dist[n]=dist[p]+1;cnt[n]=cnt[p];q[t++]=n;}
     else if(dist[n]==dist[p]+1)cnt[n]+=cnt[p];}}
   return t;}
void show(int p){for(int i=0;i<k;i++)printf("%d",p/pw[i]%m);}
int main(int c,char**v){k=atoi(v[1]);m=atoi(v[2]);circ=atoi(v[3]);mode=atoi(v[4]);int thr=atoi(v[5]);int part=c>6?atoi(v[6]):0,parts=c>7?atoi(v[7]):1;
 pw[0]=1;for(int i=1;i<8;i++)pw[i]=pw[i-1]*m; int N=pw[k];
 for(R=part;R<(1u<<(m*m));R+=parts){
  unsigned T=0,F=0;for(int x=0;x<m;x++)for(int y=0;y<m;y++)if(OK(x,y)){T|=1u<<(y*m+x);F|=1u<<((m-1-x)*m+(m-1-y));}
  if(T<R||F<R)continue;
  if(mode==0){for(int a=0;a<m;a++){if(!OK(a,a))continue;int s=0;for(int i=0;i<k;i++)s+=a*pw[i];int t=bfs(s);
    for(int j=t-1;j>0;j--){int p=q[j];if(dist[p]<thr)break;if(cnt[p]==1){printf("%d R=%u a=%d goal=",dist[p],R,a);show(p);printf(" reach=%d\n",t);break;}}}}
  else {for(int p=0;p<N;p++){int x[8];for(int i=0;i<k;i++)x[i]=p/pw[i]%m;int ok=1;for(int i=0;i<k;i++)if(!OK(x[i],x[(i+1)%k]))ok=0;if(!ok)continue;
     int r=p,mn=1;for(int i=1;i<k;i++){r=r/m+(r%m)*pw[k-1];if(r<p)mn=0;if(r==p)mn=0;} if(!mn)continue;
     int t=bfs(p);r=p;int bst=1<<30;double bc=0;
     for(int i=1;i<k;i++){r=r/m+(r%m)*pw[k-1];if(stamp[r]==st){ if(dist[r]<bst){bst=dist[r];bc=cnt[r];}else if(dist[r]==bst)bc+=cnt[r];}}
     if(bst<(1<<30)&&bst>=thr&&bc<=2){printf("%d %g R=%u p=",bst,bc,R);show(p);printf(" reach=%d\n",t);}}}
 }}
