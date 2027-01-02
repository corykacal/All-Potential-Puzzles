/* All small boards: does a stop between two clicks shorten a play or reach a new place?
   args: lag B H nw then per wheel n ring(1/0) ; optional env GAP=1 prints examples */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int lag,B,H,W,n[3],ring[3],full;
static unsigned char F[2][3][8][3]; /* model, wheel, stop, bar */
static int N[2][3];
#define MAXS 20000
typedef struct{int p[3],h[3],g;}S;
static int enc(int m,const S*s){int r=s->g>0;for(int j=0;j<B;j++)r=r*H+s->h[j];for(int i=0;i<W;i++)r=r*N[m][i]+s->p[i];return r;}
static S dec(int m,int r){S s;for(int i=W-1;i>=0;i--){s.p[i]=r%N[m][i];r/=N[m][i];}for(int j=B-1;j>=0;j--){s.h[j]=r%H;r/=H;}s.g=r?1:-1;return s;}
static inline int room(int m,const S*s,int j){int x=full;for(int i=0;i<W;i++)x&=F[m][i][s->p[i]][j];return x;}
static void fall(int m,S*s){for(int j=0;j<B;j++){int r=room(m,s,j),h=s->h[j];while(h+s->g>=0&&h+s->g<H&&(r>>(h+s->g)&1))h+=s->g;s->h[j]=h;}}
static int fits(int m,const S*s){for(int j=0;j<B;j++)if(!(room(m,s,j)>>s->h[j]&1))return 0;return 1;}
static int rest(int m,const S*s){if(!fits(m,s))return 0;S t=*s;fall(m,&t);return !memcmp(t.h,s->h,4*B);}
static int adj[2][MAXS][80],na[2][MAXS];static char ok[2][MAXS];
static void add(int m,int a,int b){for(int k=0;k<na[m][a];k++)if(adj[m][a][k]==b)return;if(na[m][a]>=80)exit(7);adj[m][a][na[m][a]++]=b;}
static void graph(int m){int T=2;for(int j=0;j<B;j++)T*=H;for(int i=0;i<W;i++)T*=N[m][i];if(T>MAXS)exit(9);
 for(int a=0;a<T;a++){na[m][a]=0;S s=dec(m,a);ok[m][a]=rest(m,&s);if(!ok[m][a])continue;
  S f=s;f.g=-s.g;fall(m,&f);add(m,a,enc(m,&f));
  for(int i=0;i<W;i++)for(int d=-1;d<=1;d+=2){static S q[4000];int z=1;q[0]=s;for(int y=0;y<z;y++){S c=q[y];int t=c.p[i]+d;if(ring[i])t=(t+N[m][i])%N[m][i];else if(t<0||t>=N[m][i])continue;
    c.p[i]=t;if(!fits(m,&c))continue;S e=c;fall(m,&e);add(m,a,enc(m,&e));
    S v=e;int lo[3];for(int j=0;j<B;j++)lo[j]=lag?c.h[j]:e.h[j];for(int j=0;j<B;j++)v.h[j]=lo[j];
    for(;;){int dup=0;for(int k=0;k<z;k++)if(!memcmp(&q[k],&v,sizeof v)){dup=1;break;}if(!dup){if(z>=4000)exit(6);q[z++]=v;}
      int j=0;for(;j<B;j++){if(v.h[j]!=e.h[j]){v.h[j]+=s.g;break;}v.h[j]=lo[j];}if(j==B)break;}}}}}
static int D[2][MAXS],Q[MAXS];
static void bfs(int m,int s){int T=2;for(int j=0;j<B;j++)T*=H;for(int i=0;i<W;i++)T*=N[m][i];for(int a=0;a<T;a++)D[m][a]=-1;int h=0,t=0;Q[t++]=s;D[m][s]=0;while(h<t){int x=Q[h++];for(int k=0;k<na[m][x];k++){int y=adj[m][x][k];if(D[m][y]<0){D[m][y]=D[m][x]+1;Q[t++]=y;}}}}
static void show(void){for(int i=0;i<W;i++){printf("%s[",ring[i]?"ring":"path");for(int t=0;t<n[i];t++){for(int j=0;j<B;j++){for(int h=0;h<H;h++)putchar(F[0][i][t][j]>>h&1?'0'+h:'.');putchar(j<B-1?'/':t<n[i]-1?' ':']');}}putchar(' ');}}
static int bad(void){for(int i=0;i<W;i++)for(int t=0;t<(ring[i]?n[i]:n[i]-1);t++){int a=0,b=0;for(int j=0;j<B;j++){int x=F[0][i][t][j],y=F[0][i][(t+1)%n[i]][j];if(x&~y)b=1;if(y&~x)a=1;}if(a&&b)return 1;}return 0;}
int main(int c,char**v){lag=atoi(v[1]);B=atoi(v[2]);H=atoi(v[3]);W=atoi(v[4]);int K=0;for(int i=0;i<W;i++){n[i]=atoi(v[5+2*i]);ring[i]=atoi(v[6+2*i]);K+=n[i];}full=(1<<H)-1;
 int M=K*B;long tot=0,cn=0,sh=0,nw=0;int best=0,bestn=0;int ma[24];for(int k=0;k<M;k++)ma[k]=1;long long skip=0;int exs=0,exn=0;double br=0;
 for(;;){int k=0;for(int i=0;i<W;i++)for(int t=0;t<n[i];t++)for(int j=0;j<B;j++)F[0][i][t][j]=ma[k++];
  /* symmetry: bars sorted by their columns */
  int sym=0;for(int j=0;j+1<B&&!sym;j++)for(int t=0;t<K;t++){int d=ma[t*B+j]-ma[t*B+j+1];if(d<0){break;}if(d>0){sym=1;break;}}
  tot++;
  if(!sym&&bad()){cn++;for(int i=0;i<W;i++){N[0][i]=n[i];N[1][i]=ring[i]?2*n[i]:2*n[i]-1;for(int t=0;t<N[1][i];t++)for(int j=0;j<B;j++)F[1][i][t][j]=F[0][i][t/2][j]&(t%2?F[0][i][(t/2+1)%n[i]][j]:full);}
   graph(0);graph(1);int T=2;for(int j=0;j<B;j++)T*=H;for(int i=0;i<W;i++)T*=n[i];int gs=0,gn=0;
   for(int a=0;a<T;a++)if(ok[0][a]){S s=dec(0,a);S s2=s;for(int i=0;i<W;i++)s2.p[i]*=2;bfs(0,a);bfs(1,enc(1,&s2));
    for(int b=0;b<T;b++)if(ok[0][b]){S e=dec(0,b);for(int i=0;i<W;i++)e.p[i]*=2;int d0=D[0][b],d1=D[1][enc(1,&e)];if(d0>=0&&(d1<0||d1>d0))exit(5);if(d1<0)continue;
     if(d0<0){if(!gn||d1<gn)gn=d1;if(exn<(getenv("EX")?atoi(getenv("EX")):1)){exn++;printf("NEW  ");show();S f=dec(0,b);printf(" from (");for(int i=0;i<W;i++)printf("%d",s.p[i]);putchar(' ');for(int j=0;j<B;j++)printf("%d",s.h[j]);printf("%c) to (",s.g>0?'^':'v');for(int i=0;i<W;i++)printf("%d",f.p[i]);putchar(' ');for(int j=0;j<B;j++)printf("%d",f.h[j]);printf("%c) in %d\n",f.g>0?'^':'v',d1);}}
     else if(d1<d0){if(d0-d1>gs)gs=d0-d1;if(d0-d1>best||exs<1){exs++;if(d0-d1>best)best=d0-d1;printf("SAVE %d->%d ",d0,d1);show();S f=dec(0,b);printf(" from (");for(int i=0;i<W;i++)printf("%d",s.p[i]);putchar(' ');for(int j=0;j<B;j++)printf("%d",s.h[j]);printf("%c) to (",s.g>0?'^':'v');for(int i=0;i<W;i++)printf("%d",f.p[i]);putchar(' ');for(int j=0;j<B;j++)printf("%d",f.h[j]);printf("%c)\n",f.g>0?'^':'v');}}}}
   if(gs)sh++;if(gn)nw++;}
  for(k=M-1;k>=0;k--){if(++ma[k]<=full)break;ma[k]=1;}if(k<0)break;}
 printf("lag %d bars %d heights %d wheels",lag,B,H);for(int i=0;i<W;i++)printf(" %d%s",n[i],ring[i]?"o":"|");printf(": boards %ld, with a conflict %ld, shorter in %ld (most %d), new place in %ld\n",tot,cn,sh,best,nw);}
