// Strongbox. Searches the 12 edge tables for a wanted depth. Run: strongbox_search 3 18 1 1 1 1  (seconds, moves, three weights, seed)
// STRONGBOX: cube of six sliding faces. Goal: the lid T can slide right off when R=+m (tooth in the lid's tunnel) and F,K are both lowered (<=-1).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
static int m=2,W=5;static int f[12][9];
static uint64_t rs=88172645463325252ULL;static inline uint32_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (uint32_t)(rs>>16);}
static int nst,*dist,*queue,*pred;static int pw[7];static int homeS;
static inline int val(int s,int i){return (s/pw[i])%W-m;}
static int legal(const int*c){return c[0]<=f[0][c[2]+m]&&-c[0]<=f[1][c[3]+m]&&c[1]<=f[2][c[2]+m]&&-c[1]<=f[3][c[3]+m]&&
   c[2]<=f[4][c[4]+m]&&-c[2]<=f[5][c[5]+m]&&c[3]<=f[6][c[4]+m]&&-c[3]<=f[7][c[5]+m]&&
   c[4]<=f[8][c[0]+m]&&-c[4]<=f[9][c[1]+m]&&c[5]<=f[10][c[0]+m]&&-c[5]<=f[11][c[1]+m];}
static inline int isgoal(const int*c){return c[2]==m&&c[4]<=-1&&c[5]<=-1;}
static int bfs(int src,int*reach,int*ecc,double*mob,int*gs,int*ngoal){for(int i=0;i<nst;i++)dist[i]=-1;int qh=0,qt=0;queue[qt++]=src;dist[src]=0;pred[src]=-1;int c[6];int best=-1;long mb=0;*gs=-1;int ng=0;
  while(qh<qt){int s=queue[qh++];for(int i=0;i<6;i++)c[i]=val(s,i);if(isgoal(c)){ng++;if(best<0){best=dist[s];*gs=s;}}
    for(int i=0;i<6;i++){int can=0;for(int d=-1;d<=1;d+=2){int o=c[i];int t=s;for(;;){c[i]+=d;if(c[i]<-m||c[i]>m)break;if(!legal(c))break;can=1;t+=d*pw[i];if(dist[t]<0){dist[t]=dist[s]+1;pred[t]=s;queue[qt++]=t;}}c[i]=o;}mb+=can;}}
  *reach=qt;*ecc=dist[queue[qt-1]];*mob=(double)mb/qt;*ngoal=ng;return best;}
static int rf(){int r=rnd()%100;return r<25?-1:r<45?0:r<65?1:2;}
static int bumps(){int b=0;for(int e=0;e<12;e++)for(int q=0;q<W;q++)b+=f[e][q]<m;return b;}
// expected number of random pushes until the lid is free (Monte Carlo): random face, random legal destination
static double randplay(int trials,int cap){double tot=0;for(int tr=0;tr<trials;tr++){int c[6]={0};int n=0;while(n<cap&&!isgoal(c)){int i=rnd()%6,d=(rnd()&1)?1:-1;int o=c[i],k=0;int lo=0;for(;;){c[i]+=d;if(c[i]<-m||c[i]>m||!legal(c)){c[i]-=d;break;}k++;}if(k==0){c[i]=o;continue;}lo=1+rnd()%k;c[i]=o+d*lo;n++;}tot+=n;}return tot/trials;}
int main(int c,char**v){double secs=atof(v[1]);int target=atoi(v[2]);double RW=atof(v[3]),MW=atof(v[4]),BW=atof(v[5]);rs^=(uint64_t)atoi(v[6])*0x9E3779B97F4A7C15ULL;W=2*m+1;pw[0]=1;for(int i=1;i<7;i++)pw[i]=pw[i-1]*W;nst=pw[6];dist=malloc(4*nst);queue=malloc(4*nst);pred=malloc(4*nst);homeS=0;for(int i=0;i<6;i++)homeS+=m*pw[i];
 clock_t t0=clock();long it=0;double gb=-1e9;int H[400]={0};int n=0;
 #define SC(cu,r,ec,mb) ((cu<0?ec*10-3000:-abs(cu-target)*100)+RW*r/nst+mb*MW-BW*bumps())
 while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){
  for(int e=0;e<12;e++)for(int q=0;q<W;q++)f[e][q]=rf();for(int e=0;e<12;e++)if(f[e][m]<0)f[e][m]=0;f[0][2*m]=m;
  int r,ec,g,ng;double mb;int cur=bfs(homeS,&r,&ec,&mb,&g,&ng);double sc=SC(cur,r,ec,mb);int stall=0;
  while(stall<500&&(double)(clock()-t0)/CLOCKS_PER_SEC<secs){it++;int gg[12][9];memcpy(gg,f,sizeof f);int k=1+rnd()%3;while(k--){int e=rnd()%12,q=rnd()%W;f[e][q]=rf();if(q==m&&f[e][q]<0)f[e][q]=0;f[0][2*m]=m;}
   int r2,e2,g2,n2;double m2;int cc=bfs(homeS,&r2,&e2,&m2,&g2,&n2);double s2=SC(cc,r2,e2,m2);if(s2>=sc){if(s2>sc)stall=0;else stall++;sc=s2;cur=cc;}else{memcpy(f,gg,sizeof f);stall++;}}
  if(cur>0&&cur<400)H[cur]++;n++;
  if(sc>gb&&cur>0){gb=sc;cur=bfs(homeS,&r,&ec,&mb,&g,&ng);int p[500],L=0,s=g;while(s>=0){p[L++]=s;s=pred[s];}
   printf("open in %d glides | reach %d, farthest %d, movable faces %.2f, goal states %d, bumps %d, random play %.0f pushes\n",cur,r,ec,mb,ng,bumps(),randplay(60,40000));
   for(int e=0;e<12;e++){printf(" [");for(int q=0;q<W;q++)printf("%d%s",f[e][q],q<W-1?",":"");printf("]");}printf("\n ");
   const char*nm="TBRLKF";for(int i=L-2;i>=0;i--){for(int q=0;q<6;q++)if(val(p[i],q)!=val(p[i+1],q))printf(" %c%+d",nm[q],val(p[i],q));}printf("\n");fflush(stdout);}}
 printf("iters %ld climbs %d hist",it,n);for(int i=0;i<400;i++)if(H[i])printf(" %d:%d",i,H[i]);printf("\n");}
