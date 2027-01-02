// Bearings. Makes cylinder mazes and prices being lost on the map. Run: bearings_search 12 5 2 50 1  (columns, rows, mazes, improvement steps, seed)
// BEARINGS: hidden cylinder maze N columns x R rows. Row 0 is a ring road.
// Player has the exact map but not its rotation. Belief = set of possible true columns P in row r.
// V = worst case attempts (moves + bumps) to get out with optimal play. E = expected, uniform prior.
// L = clairvoyant (map already aligned) worst over start column.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 12
#ifndef CAP
#define CAP 22
#endif
#define MAXR 8
static int N,R;
static uint32_t rng=1;
static uint32_t rnd(){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
static int ri(int n){return rnd()%n;}
// openE[r]: bit c set if (c,r)-(c+1,r) open. openU[r]: bit c set if (c,r)-(c,r+1) open. top row openU = exit
static int oE[MAXR],oU[MAXR];
static int full;
static int rotl(int x){return ((x<<1)|(x>>(N-1)))&full;}
static int rotr(int x){return ((x>>1)|(x<<(N-1)))&full;}
static int V[MAXR][1<<MAXN];
static float EV[MAXR][1<<MAXN];
#define INF 1000000
static int solveV(void){
  int S=1<<N;
  for(int r=0;r<R;r++)for(int p=0;p<S;p++)V[r][p]=INF;
  int ch=1,it=0;
  while(ch&&it<400){ch=0;it++;
    for(int r=R-1;r>=0;r--)for(int P=1;P<S;P++){
      int best=V[r][P];
      // right
      int o=P&oE[r],b=P&~oE[r];int v=0;
      if(o){int q=V[r][rotl(o)];if(q>v)v=q;} if(b){int q=V[r][b];if(q>v)v=q;} if(v+1<best)best=v+1;
      // left: open if edge c-1 open
      int le=rotl(oE[r]); o=P&le;b=P&~le;v=0;
      if(o){int q=V[r][rotr(o)];if(q>v)v=q;} if(b){int q=V[r][b];if(q>v)v=q;} if(v+1<best)best=v+1;
      // up
      o=P&oU[r];b=P&~oU[r];v=0;
      if(o){ if(r<R-1){int q=V[r+1][o];if(q>v)v=q;} } if(b){int q=V[r][b];if(q>v)v=q;} if(v+1<best)best=v+1;
      // down
      if(r>0){o=P&oU[r-1];b=P&~oU[r-1];v=0;
        if(o){int q=V[r-1][o];if(q>v)v=q;} if(b){int q=V[r][b];if(q>v)v=q;} if(v+1<best)best=v+1;}
      if(best<V[r][P]){V[r][P]=best;ch=1;}
    }}
  return V[0][full];
}
static double solveE(void){
  int S=1<<N; static int pc[1<<MAXN]; for(int i=1;i<S;i++)pc[i]=pc[i>>1]+(i&1);
  for(int r=0;r<R;r++)for(int p=0;p<S;p++)EV[r][p]=p?1e6f:0;
  for(int it=0;it<300;it++){double d=0;
    for(int r=R-1;r>=0;r--)for(int P=1;P<S;P++){
      float best=EV[r][P];float n=pc[P];int o,b;float v;
      o=P&oE[r];b=P&~oE[r]; v=1; if(o)v+=pc[o]/n*EV[r][rotl(o)]; if(b)v+=pc[b]/n*EV[r][b]; if(v<best)best=v;
      int le=rotl(oE[r]);o=P&le;b=P&~le; v=1; if(o)v+=pc[o]/n*EV[r][rotr(o)]; if(b)v+=pc[b]/n*EV[r][b]; if(v<best)best=v;
      o=P&oU[r];b=P&~oU[r]; v=1; if(o&&r<R-1)v+=pc[o]/n*EV[r+1][o]; if(b)v+=pc[b]/n*EV[r][b]; if(v<best)best=v;
      if(r>0){o=P&oU[r-1];b=P&~oU[r-1]; v=1; if(o)v+=pc[o]/n*EV[r-1][o]; if(b)v+=pc[b]/n*EV[r][b]; if(v<best)best=v;}
      if(best<EV[r][P]-1e-4){d=1;EV[r][P]=best;}
    } if(d==0)break;}
  return EV[0][full];
}
static int dist[MAXR][MAXN];
static int clair(double*avg){ // BFS from exit
  int q[MAXR*MAXN*2],h=0,t=0; memset(dist,-1,sizeof dist);
  for(int c=0;c<N;c++) if(oU[R-1]>>c&1){dist[R-1][c]=1;q[t++]=(R-1)*64+c;}
  while(h<t){int z=q[h++],r=z/64,c=z%64,d=dist[r][c]; int c1=(c+1)%N,c0=(c+N-1)%N;
    if((oE[r]>>c&1)&&dist[r][c1]<0){dist[r][c1]=d+1;q[t++]=r*64+c1;}
    if((oE[r]>>c0&1)&&dist[r][c0]<0){dist[r][c0]=d+1;q[t++]=r*64+c0;}
    if(r<R-1&&(oU[r]>>c&1)&&dist[r+1][c]<0){dist[r+1][c]=d+1;q[t++]=(r+1)*64+c;}
    if(r>0&&(oU[r-1]>>c&1)&&dist[r-1][c]<0){dist[r-1][c]=d+1;q[t++]=(r-1)*64+c;}}
  int m=0;double s=0;for(int c=0;c<N;c++){if(dist[0][c]<0)return -1;if(dist[0][c]>m)m=dist[0][c];s+=dist[0][c];} if(avg)*avg=s/N;
  for(int r=0;r<R;r++)for(int c=0;c<N;c++)if(dist[r][c]<0)return -1;
  return m;}
// explorer with no map: depth first, random order but prefers up; counts attempts incl. bumps
static int vis[MAXR][MAXN];
static int cnt;
static int dfs(int r,int c,int from){
  vis[r][c]=1; int ord[4]={0,1,2,3}; // 0 up 1 left 2 right 3 down
  for(int i=3;i>0;i--){int j=ri(i+1);int t=ord[i];ord[i]=ord[j];ord[j]=t;}
  if(ri(2)){for(int i=0;i<4;i++)if(ord[i]==0){ord[i]=ord[0];ord[0]=0;break;}}
  for(int i=0;i<4;i++){int a=ord[i];int nr=r,nc=c,op=0;
    if(a==0){nr=r+1;op=oU[r]>>c&1;} if(a==1){nc=(c+N-1)%N;op=oE[r]>>nc&1;} if(a==2){nc=(c+1)%N;op=oE[r]>>c&1;} if(a==3){if(r==0)continue;nr=r-1;op=oU[r-1]>>c&1;}
    if(nr<R&&vis[nr][nc])continue; cnt++; if(!op)continue; if(nr==R)return 1; if(dfs(nr,nc,a))return 1; cnt++;}
  return 0;}
static double nomap(int reps){double s=0;for(int k=0;k<reps;k++){memset(vis,0,sizeof vis);cnt=0;int c=ri(N);dfs(0,c,-1);s+=cnt;}return s/reps;}
static int par[MAXR*MAXN];static int fnd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
static void randmaze(int extra){
  for(int r=0;r<R;r++)oE[r]=oU[r]=0; oE[0]=full; for(int i=0;i<R*N;i++)par[i]=i; for(int c=0;c<N;c++)par[c]=0;
  int ed[MAXR*MAXN*2],m=0; for(int r=0;r<R;r++)for(int c=0;c<N;c++){if(r>0)ed[m++]=r*64+c; if(r<R-1)ed[m++]=4096+r*64+c;}
  for(int i=m-1;i>0;i--){int j=ri(i+1);int t=ed[i];ed[i]=ed[j];ed[j]=t;}
  for(int i=0;i<m;i++){int e=ed[i],u=e>=4096,r=(e&4095)/64,c=e%64;int a=r*N+c,b=u?(r+1)*N+c:r*N+(c+1)%N;int x=fnd(a),y=fnd(b);
    if(x!=y){par[x]=y; if(u)oU[r]|=1<<c; else oE[r]|=1<<c;} else if(extra>0&&ri(8)==0){extra--; if(u)oU[r]|=1<<c; else oE[r]|=1<<c;}}
  oU[R-1]=1<<ri(N);}
static void show(void){ // unrolled, top row first
  for(int r=R-1;r>=0;r--){ for(int c=0;c<N;c++)printf("+%s",(oU[r]>>c&1)?"  ":"--");printf("+\n");
    for(int c=0;c<N;c++){int w=oE[r]>>((c+N-1)%N)&1;printf("%s  ",w?" ":"|");}printf("%s\n",(oE[r]>>(N-1)&1)?" ":"|");}
  for(int c=0;c<N;c++)printf("+--");printf("+\n");}
int main(int ac,char**av){N=atoi(av[1]);R=atoi(av[2]);int trials=atoi(av[3]);int climb=atoi(av[4]);rng=atoi(av[5])*2654435761u+7;full=(1<<N)-1;
  // population of plain random mazes
  double sV=0,sL=0,sE=0,sA=0,sD=0;int mn=INF,mx=0;int cntm=0;
  for(int t=0;t<trials;t++){randmaze(3);double av1;int L=clair(&av1);if(L<0)continue;int v=solveV();if(v>=INF)continue;double e=solveE();double nm=nomap(200);cntm++;sV+=v;sL+=L;sE+=e;sA+=av1;sD+=nm;if(v<mn)mn=v;if(v>mx)mx=v;}
  printf("N=%d R=%d random mazes=%d: aligned-map avg path %.1f (worst start %.1f) | lost, perfect play expected %.1f, guaranteed %.1f (range %d..%d) | no map wandering avg %.1f\n",N,R,cntm,sA/cntm,sL/cntm,sE/cntm,sV/cntm,mn,mx,sD/cntm);
  // hill climb on guaranteed - aligned worst
  int bE[MAXR],bU[MAXR];double bs=-1;
  randmaze(3);
  for(int t=0;t<climb;t++){int sEo[MAXR],sUo[MAXR];memcpy(sEo,oE,sizeof oE);memcpy(sUo,oU,sizeof oU);
    if(t){int k=1+ri(3);while(k--){int r=ri(R);int c=ri(N);if(ri(2)){if(r>0)oE[r]^=1<<c;}else if(r<R-1)oU[r]^=1<<c;else{oU[R-1]=1<<ri(N);}}}
    double a;int L=clair(&a);double s=-1;if(L>0&&a<=CAP){int v=solveV();if(v<INF){s=(v-L);if(s+2>=bs){double e=solveE();s=0.5*(v-L)+(e-a);}else s=-1;}}
    if(s>=bs&&s>0){bs=s;memcpy(bE,oE,sizeof oE);memcpy(bU,oU,sizeof oU);}else{memcpy(oE,sEo,sizeof oE);memcpy(oU,sUo,sizeof oU);}
  }
  memcpy(oE,bE,sizeof oE);memcpy(oU,bU,sizeof oU);double a;int L=clair(&a);int v=solveV();double e=solveE();
  printf("tuned maze: aligned avg %.1f worst %d | lost expected %.1f guaranteed %d | no map %.1f\n",a,L,e,v,nomap(2000));show();
}
