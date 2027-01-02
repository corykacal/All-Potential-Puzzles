#include <stdlib.h>
#include <string.h>
#include <stdint.h>
// n rotors, N clicks, tables at fine F=N*K positions. C[i*n+j][F][F] 1=clash. U[i][F] 1=clash with fixed things
// turn metric bfs from several sources. dist int16 array size N^n, -1 unknown
typedef uint8_t u8;
static u8 ok[8][8][2][64][64]; static u8 uok[8][2][64];
int bfs(int n,int N,int K,const u8*C,const u8*U,const int*src,int ns,int16_t*dist,int*hist,int*far,long*edges){
  int F=N*K; int pw[9]; pw[0]=1; for(int i=0;i<n;i++)pw[i+1]=pw[i]*N; int S=pw[n];
  for(int i=0;i<n;i++)for(int d=0;d<2;d++)for(int a=0;a<N;a++){
    int g=1; for(int k=1;k<=K;k++){int f=((a*K+(d?k:-k))%F+F)%F; if(U[i*F+f])g=0;} uok[i][d][a]=g;
    for(int j=0;j<n;j++)if(j!=i)for(int b=0;b<N;b++){int h=1; for(int k=1;k<=K;k++){int f=((a*K+(d?k:-k))%F+F)%F; if(C[((i*n+j)*F+f)*F+b*K])h=0;} ok[i][j][d][a][b]=h;}}
  for(int s=0;s<S;s++)dist[s]=-1;
  int*q=malloc(sizeof(int)*(size_t)S); int h=0,t=0; for(int i=0;i<ns;i++){ if(dist[src[i]]<0){dist[src[i]]=0;q[t++]=src[i];}}
  long E=0; memset(hist,0,sizeof(int)*200);
  while(h<t){int s=q[h++]; int a[8],x=s; for(int i=0;i<n;i++){a[i]=x%N;x/=N;} int ds=dist[s]; if(ds<200)hist[ds]++; *far=s;
    for(int i=0;i<n;i++)for(int d=0;d<2;d++){int c=a[i];
      for(int r=0;r<N;r++){ if(!uok[i][d][c])break; int g=1; for(int j=0;j<n;j++)if(j!=i&&!ok[i][j][d][c][a[j]]){g=0;break;} if(!g)break;
        c=(c+(d?1:N-1))%N; if(c==a[i])break; int u=s+(c-a[i])*pw[i]; E++; if(dist[u]<0){dist[u]=ds+1;q[t++]=u;}}}
  }
  free(q); *edges=E; return t;}
