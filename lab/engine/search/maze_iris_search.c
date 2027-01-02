// Maze Iris. Searches one slotted ring that drives three blades. Run: maze_iris_search 3 24 4 3 1 20 2  (seconds, clicks, rows, blades, seed, moves, longest loose wall)
// MAZE IRIS: one ring with one through-cut labyrinth, J blades riding in it at equal angles. Slots must form a forest (no loose islands).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
static int N=24,R=4,J=3;static unsigned char eth[64][8],er[64][8];
static uint64_t rs=88172645463325252ULL;static inline uint32_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (uint32_t)(rs>>16);}
static int nst,*dist,*queue,*pred;static int pr[8];static int par[512];
static int fnd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
static int forest(){for(int i=0;i<N*R;i++)par[i]=i;for(int i=0;i<N;i++)for(int q=0;q<R;q++){if(eth[i][q]){int a=fnd(i*R+q),b=fnd(((i+1)%N)*R+q);if(a==b)return 0;par[a]=b;}if(q<R-1&&er[i][q]){int a=fnd(i*R+q),b=fnd(i*R+q+1);if(a==b)return 0;par[a]=b;}}return 1;}
static int HL=3;
/* solid cells between slots: rims and the J solid spokes are anchors; every other cell must hang within HL cells of an anchor */
static int stiff(){static int dd[512],qq[512];int qt=0;int W=N/J;for(int i=0;i<N*(R-1);i++)dd[i]=-1;
  for(int j=0;j<J;j++){int c=(j*W+W/2)%N;for(int q=0;q<R;q++)if(eth[c][q])return 0;for(int q=0;q<R-1;q++){dd[c*(R-1)+q]=0;qq[qt++]=c*(R-1)+q;}}
  for(int i=0;i<N;i++){if(!eth[i][0]&&dd[i*(R-1)]<0){dd[i*(R-1)]=1;qq[qt++]=i*(R-1);}if(!eth[i][R-1]&&dd[i*(R-1)+R-2]<0){dd[i*(R-1)+R-2]=1;qq[qt++]=i*(R-1)+R-2;}}
  for(int h=0;h<qt;h++){int c=qq[h],i=c/(R-1),q=c%(R-1),d=dd[c];
    #define GO(x) if(dd[x]<0){dd[x]=d+1;qq[qt++]=x;}
    if(q+1<R-1&&!eth[i][q+1])GO(c+1) if(q>0&&!eth[i][q])GO(c-1) int j=(i+1)%N;if(!er[j][q])GO(j*(R-1)+q) int l=(i+N-1)%N;if(!er[i][q])GO(l*(R-1)+q)}
  for(int i=0;i<N*(R-1);i++)if(dd[i]<0||dd[i]>HL)return 0;return 1;}
static int bfs(unsigned use,int *reach,int*gs,int*nopen,double*mob){for(int i=0;i<nst;i++)dist[i]=-1;int qh=0,qt=0;queue[qt++]=0;dist[0]=0;pred[0]=-1;int best=-1;*gs=-1;int r[8];int go=0;long mb=0;
  while(qh<qt){int s=queue[qh++];int th=s%N,x=s/N;int out=1;for(int j=0;j<J;j++){r[j]=x%R;x/=R;if((use>>j&1)&&r[j]!=R-1)out=0;}
    if(out){go++;if(best<0){best=dist[s];*gs=s;}}
    int base=s-th;for(int d=-1;d<=1;d+=2){int t=th;for(int k=0;k<N-1;k++){int e=d>0?t:(t+N-1)%N;int ok=1;for(int j=0;j<J;j++)if((use>>j&1)&&!eth[(e+j*(N/J))%N][r[j]]){ok=0;break;}if(!ok)break;if(k==0)mb++;t=(t+d+N)%N;int ns=base+t;if(dist[ns]<0){dist[ns]=dist[s]+1;pred[ns]=s;queue[qt++]=ns;}}}
    for(int j=0;j<J;j++)if(use>>j&1){int a=(th+j*(N/J))%N;for(int d=-1;d<=1;d+=2){int q=r[j];int ns=s;int f=1;while(1){int e=d>0?q:q-1;if(e<0||e>=R-1)break;if(!er[a][e])break;if(f){mb++;f=0;}q+=d;ns+=d*pr[j]*N;if(dist[ns]<0){dist[ns]=dist[s]+1;pred[ns]=s;queue[qt++]=ns;}}}}
  }*reach=qt;*nopen=go;*mob=(double)mb/qt;return best;}
static double randplay(int tr,int cap){double tot=0;for(int q=0;q<tr;q++){int th=0,r[8]={0};int n=0;for(;;){int out=1;for(int j=0;j<J;j++)if(r[j]!=R-1)out=0;if(out||n>=cap)break;int w=rnd()%(J+1);int d=(rnd()&1)?1:-1;int k=0;
   if(w==J){int t=th;for(int z=0;z<N-1;z++){int e=d>0?t:(t+N-1)%N;int ok=1;for(int j=0;j<J;j++)if(!eth[(e+j*(N/J))%N][r[j]])ok=0;if(!ok)break;t=(t+d+N)%N;k++;}if(!k)continue;th=(th+d*(1+(int)(rnd()%k))+N*4)%N;}
   else{int a=(th+w*(N/J))%N;int x=r[w];while(1){int e=d>0?x:x-1;if(e<0||e>=R-1||!er[a][e])break;x+=d;k++;}if(!k)continue;r[w]+=d*(1+(int)(rnd()%k));}n++;}tot+=n;}return tot/tr;}
int main(int c,char**v){int secs=atoi(v[1]);N=atoi(v[2]);R=atoi(v[3]);J=atoi(v[4]);rs^=(uint64_t)atoi(v[5])*0x9E3779B97F4A7C15ULL;int TG=atoi(v[6]);if(c>7)HL=atoi(v[7]);pr[0]=1;for(int i=1;i<8;i++)pr[i]=pr[i-1]*R;nst=N*pr[J];dist=malloc(4*nst);queue=malloc(4*nst);pred=malloc(4*nst);
 time_t w0=time(0);double gb=-1e9;long it=0;int H[400]={0};unsigned all=(1u<<J)-1;
 while(time(0)-w0<secs){
  memset(eth,0,sizeof eth);memset(er,0,sizeof er);for(int k=0;k<N*R*2;k++){int i=rnd()%N,q=rnd()%R;if(rnd()%100<62){eth[i][q]=1;if(!forest()||!stiff())eth[i][q]=0;}else if(q<R-1){er[i][q]=1;if(!forest()||!stiff())er[i][q]=0;}}
  int rc,gs,go;double mb;
  #define SC(cu,rc,mb) ((cu<0?-4000+rc:-abs(cu-TG)*100)+rc/4.0+mb*60)
  int cur=bfs(all,&rc,&gs,&go,&mb);double sc=SC(cur,rc,mb);int stall=0;
  while(stall<900&&time(0)-w0<secs){it++;unsigned char a[64][8],b[64][8];memcpy(a,eth,sizeof a);memcpy(b,er,sizeof b);int k=1+rnd()%4;while(k--){int i=rnd()%N,q=rnd()%R;if(rnd()&1)eth[i][q]^=1;else if(q<R-1)er[i][q]^=1;}
   if(!forest()||!stiff()){memcpy(eth,a,sizeof a);memcpy(er,b,sizeof b);continue;}
   int r2,g2,o2;double m2;int cc=bfs(all,&r2,&g2,&o2,&m2);double s2=SC(cc,r2,m2);if(s2>=sc){if(s2>sc)stall=0;else stall++;sc=s2;cur=cc;}else{memcpy(eth,a,sizeof a);memcpy(er,b,sizeof b);stall++;}}
  cur=bfs(all,&rc,&gs,&go,&mb);if(cur>=0&&cur<400)H[cur]++;
  if(sc>gb&&cur>0){gb=sc;int pairs[3]={-9,-9,-9};if(J==3){int x,y,z;double w;pairs[0]=bfs(3,&x,&y,&z,&w);pairs[1]=bfs(5,&x,&y,&z,&w);pairs[2]=bfs(6,&x,&y,&z,&w);}
   printf("random play %.0f | glides %d reach %d open-states %d choices %.2f | with one blade left out: %d %d %d\n",randplay(200,100000),cur,rc,go,mb,pairs[0],pairs[1],pairs[2]);for(int q=R-1;q>=0;q--){for(int i=0;i<N;i++)printf("%s",eth[i][q]?"o-":"o ");printf("\n");if(q){for(int i=0;i<N;i++)printf("%s",er[i][q-1]?"| ":"  ");printf("\n");}}fflush(stdout);}}
 printf("iters %ld hist",it);for(int i=0;i<400;i++)if(H[i])printf(" %d:%d",i,H[i]);printf("\n");}
