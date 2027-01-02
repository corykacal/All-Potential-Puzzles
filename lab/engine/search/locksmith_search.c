// Locksmith. Searches rails for a wanted number of strokes. Run: locksmith_search 5 3 3 4 1 12  (pegs, slots, depth, seconds, seed, strokes)
// LOCKSMITH certificate. Same exact in-slot motion as keydeep.c, plus: slot deletion, forced setback R of the visible cue
// h = pegs not yet matching home, and "half-ramp fiddling" (stop on a ramp so only SOME of the pegs click over, then reverse).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
static uint32_t rng=1;static uint32_t rnd(){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}static int ri(int n){return rnd()%n;}
static int K,T,H,S,home,mask,fid;
static uint8_t C[5][8][8];static int fR[5][8],fL[5][8];
static void prep(void){for(int t=0;t<T;t++)for(int c=0;c<H;c++){fR[t][c]=fL[t][c]=0;for(int i=0;i<K;i++){if(C[t][c][i]==1)fR[t][c]|=1<<i;if(C[t][c][i]==2)fL[t][c]|=1<<i;}}}
static inline int fc(int t,int c,int s){return (s|fR[t][c])&~fL[t][c];}
#define MX 64
static int E[128][MX],W[128][MX],I[128][MX],nE[128];
static void add(int s,int v,int k,int inf){for(int j=0;j<nE[s];j++)if(E[s][j]==v){if(k<W[s][j]){W[s][j]=k;I[s][j]=inf;}return;}int n=nE[s]++;E[s][n]=v;W[s][n]=k;I[s][n]=inf;}
static void gen(int s){nE[s]=0;for(int t=0;t<T;t++){if(!(mask>>t&1))continue;for(int side=0;side<2;side++){int c=side?H-1:0;if(fc(t,c,s)!=s)continue;
  static int8_t v[8][128][2];memset(v,0,sizeof v);int cur[4096],nx[4096],nc=1;cur[0]=c*256+s*2+(side?0:1);
  for(int k=1;k<9&&nc;k++){int nn=0;for(int i=0;i<nc;i++){int x=cur[i]>>8,b=(cur[i]>>1)&127,di=cur[i]&1,d=di?1:-1;
      while(1){if(x<0||x>=H){add(s,b,k,t*4+side*2+di);break;}if(v[x][b][di])break;v[x][b][di]=1;
        nx[nn++]=x*256+b*2+(1-di); // stop here, reverse
        int y=x+d;if(y>=0&&y<H){int nb=fc(t,y,b),F=nb^b;if(fid&&F)for(int q=(F-1)&F;q;q=(q-1)&F)nx[nn++]=x*256+fc(t,x,b^q)*2+(1-di);b=nb;}
        x=y;}
      if(nn>3900)nn=3900;}
    // reversed travellers start by leaving their cell in the new direction
    int m=0;for(int i=0;i<nn;i++)cur[m++]=nx[i];nc=m;}}}}
static int D[128];
static int solve(int from,int*nr,int*ok,long*ways){prep();static int seen[128];memset(seen,0,sizeof seen);int q[256],h=0,t=0;q[t++]=from;seen[from]=1;
  while(h<t){int s=q[h++];gen(s);for(int j=0;j<nE[s];j++)if(!seen[E[s][j]]){seen[E[s][j]]=1;q[t++]=E[s][j];}}*nr=t;
  for(int i=0;i<S;i++)D[i]=-1;D[home]=0;int ch=1;while(ch){ch=0;for(int i=0;i<t;i++){int s=q[i];if(s==home)continue;for(int j=0;j<nE[s];j++){int n=E[s][j];if(n!=s&&D[n]>=0){int x=D[n]+W[s][j];if(D[s]<0||x<D[s]){D[s]=x;ch=1;}}}}}
  *ok=1;for(int i=0;i<t;i++)if(D[q[i]]<0)*ok=0;
  if(ways){static long w[128];memset(w,0,sizeof w);w[home]=1;for(int L=1;L<=D[from];L++)for(int i=0;i<t;i++)if(D[q[i]]==L)for(int j=0;j<nE[q[i]];j++){int n=E[q[i]][j];if(n!=q[i]&&D[n]==L-W[q[i]][j])w[q[i]]+=w[n];}*ways=w[from];}
  return D[from];}
static int pc(int x){return __builtin_popcount(x);}
static int setback(int from,int r){ // cheapest success whose cue never rises more than r above its best so far; uses E/W from last solve
  static int d[128][9];for(int i=0;i<S;i++)for(int b=0;b<9;b++)d[i][b]=1<<28;int h0=pc(from^home);d[from][h0]=0;int ch=1;while(ch){ch=0;for(int s=0;s<S;s++)for(int b=0;b<=h0;b++)if(d[s][b]<(1<<28)&&s!=home)for(int j=0;j<nE[s];j++){int n=E[s][j],h=pc(n^home);if(h>b+r)continue;int nb=h<b?h:b;if(d[s][b]+W[s][j]<d[n][nb]){d[n][nb]=d[s][b]+W[s][j];ch=1;}}}
  int m=1<<28;for(int b=0;b<9;b++)if(d[home][b]<m)m=d[home][b];return m==1<<28?-1:m;}

static int pick(int*nr,int*ok,long*w){int o;int n;solve(home,&n,&o,0);*nr=n;*ok=o;if(!o||n<3)return -1;int b=-1,bd=0;for(int i=0;i<S;i++)if(D[i]>bd){bd=D[i];b=i;}if(b<0)return -1;int x,y;solve(b,&x,&y,w);*ok=y;return b;}
int main(int ac,char**av){K=atoi(av[1]);T=atoi(av[2]);H=atoi(av[3]);int secs=atoi(av[4]);rng=atoi(av[5])*2654435761u+3;int target=atoi(av[6]);S=1<<K;int full=(1<<T)-1;
  clock_t t0=clock();double gb=-1e9;static uint8_t G[5][8][8],B[5][8][8],O[5][8][8];int gh=0;long evals=0;
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){for(int t=0;t<T;t++)for(int c=0;c<H;c++)for(int i=0;i<K;i++)C[t][c][i]=ri(3)?0:1+ri(2);home=ri(S);double bs=-1e9;int bh=home;
    for(int it=0;it<2500;it++){memcpy(O,C,sizeof C);int oh=home;if(it){int k=1+ri(3);while(k--){if(ri(14)==0)home^=1<<ri(K);else C[ri(T)][ri(H)][ri(K)]=ri(2)?0:1+ri(2);}}
      evals++;int nr,ok;long w=0;mask=full;fid=0;int st=pick(&nr,&ok,&w);double sc;
      if(st<0||!ok)sc=-60;else{int m=D[st];int r0=setback(st,0),r1=setback(st,1);sc=-abs(m-target)+(w==1?1:0)+(r0<0?1.5:0)+(r1<0?1.5:0)+0.03*nr;
        if(sc>0.5){for(int t=0;t<T;t++){mask=full&~(1<<t);int a,b;int x=solve(st,&a,&b,0);sc+=x<0?0.5:x>m?0.3:-0.5;}mask=full;fid=1;int a,b;int x=solve(st,&a,&b,0);sc+=(b?0.7:-0.7)-0.25*(m-x);fid=0;}}
      int rails=0;for(int t=0;t<T;t++)for(int c=0;c<H;c++)for(int i=0;i<K;i++)rails+=C[t][c][i]!=0;sc-=0.01*rails;
      if(sc>=bs){bs=sc;memcpy(B,C,sizeof C);bh=home;}else{memcpy(C,O,sizeof C);home=oh;}}
    if(bs>gb){gb=bs;memcpy(G,B,sizeof B);gh=bh;}}
  memcpy(C,G,sizeof C);home=gh;int nr,ok;long w;mask=full;fid=0;int st=pick(&nr,&ok,&w),m=D[st];
  printf("pegs=%d slots=%d depth=%d evals=%ld: %d strokes, %ld shortest way(s), a solved key can reach %d of %d shapes incl. the start, all can get home=%d\n",K,T,H,evals,m,w,nr,S,ok);
  printf("   strokes home from each shape:");int hist[200]={0};for(int i=0;i<S;i++)if(D[i]>=0)hist[D[i]]++;for(int i=0;i<200;i++)if(hist[i])printf(" %dx%d",i,hist[i]);puts("");
  printf("   cheapest win if cue may worsen by at most r:");for(int r=0;r<=K;r++)printf(" r%d:%d",r,setback(st,r));puts("  (-1 = impossible)");
  printf("   start ");for(int i=0;i<K;i++)putchar(st>>i&1?'R':'L');int s=st;while(s!=home){for(int j=0;j<nE[s];j++){int n=E[s][j];if(n!=s&&D[n]==D[s]-W[s][j]){printf(" %c%s%s ",'A'+I[s][j]/4,(I[s][j]&2)?"^":"v",W[s][j]==1?"":W[s][j]==2?"(back)":"(wiggle)");s=n;break;}}for(int i=0;i<K;i++)putchar(s>>i&1?'R':'L');printf("[%d]",pc(s^home));}puts(" = home");
  printf("   without slot:");for(int t=0;t<T;t++){mask=full&~(1<<t);int a,b;printf(" %c:%d",'A'+t,solve(st,&a,&b,0));}mask=full;fid=1;int a,b;int x=solve(st,&a,&b,0);printf("   half-ramp fiddling: %d strokes, %d shapes, all can get home=%d\n",x,a,b);
  for(int t=0;t<T;t++){printf("   slot %c ",'A'+t);for(int i=0;i<K;i++){for(int c=0;c<H;c++)putchar(".lr"[C[t][c][i]]);putchar(' ');}puts("");}}
