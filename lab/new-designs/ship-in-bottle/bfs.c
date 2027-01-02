#include <stdlib.h>
#include <string.h>
typedef unsigned char u8;
/* ship x in 0..X-1, n masts with T angles. wall[i][x][a] and hit[i][j][a][b] are 1 when blocked.
   one move = one part travels along its own track any distance. returns shortest number of moves, -1 none */
int bfs(int n,int X,int T,const u8*wall,const u8*hit,int sx,const int*sa,int gx0,int gx1,const int*ga,
        int*out_states,int*out_path,int maxp,int swinglimit,int*dist_out){
  int N=X; int mul[6]; int i,j; mul[n]=1; for(i=n-1;i>=0;i--)mul[i]=mul[i+1]*T; /* index = x*mul[0] + sum a_i*mul[i+1] */
  N=X*mul[0]; int*d=dist_out?dist_out:malloc(sizeof(int)*N),*q=malloc(sizeof(int)*N),*bk=malloc(sizeof(int)*N);
  for(i=0;i<N;i++)d[i]=-1; int h=0,t=0; int s=sx*mul[0]; for(i=0;i<n;i++)s+=sa[i]*mul[i+1];
  d[s]=0;bk[s]=-1;q[t++]=s; int won=-1; int a[6];
  #define W(i,x,a) wall[((i)*X+(x))*T+(a)]
  #define HIT(i,j,a,b) hit[(((i)*n+(j))*T+(a))*T+(b)]
  while(h<t){ int c=q[h++]; int x=c/mul[0]; for(i=0;i<n;i++)a[i]=(c/mul[i+1])%T;
    if(won<0){int g=(x>=gx0&&x<=gx1); for(i=0;i<n&&g;i++)if(a[i]!=ga[i])g=0; if(g)won=c;}
    for(int dir=-1;dir<=1;dir+=2){ int y=x+dir,e=c; while(y>=0&&y<X){ int ok=1; for(i=0;i<n;i++)if(W(i,y,a[i])){ok=0;break;} if(!ok)break; e+=dir*mul[0]; if(d[e]<0){d[e]=d[c]+1;bk[e]=c;q[t++]=e;} y+=dir; }
      for(i=0;i<n;i++){ int b=a[i]+dir,e2=c; while(b>=0&&b<T){ int ok=!W(i,x,b); for(j=0;j<n&&ok;j++)if(j!=i&&HIT(i,j,b,a[j]))ok=0; if(!ok)break; e2+=dir*mul[i+1]; if(d[e2]<0){d[e2]=d[c]+1;bk[e2]=c;q[t++]=e2;} b+=dir; } } } }
  *out_states=t; int r=-1; if(won>=0){ r=d[won]; int k=0,c=won; while(c>=0&&k<maxp){out_path[k++]=c;c=bk[c];} }
  if(!dist_out)free(d); free(q);free(bk); return r; }
