#include "hs.h"
/* general solver: a wheel is a ring of stops, each with a mask of closed readers (bars 0-2, marble 3); edges to the next stops */
typedef struct{int n;int mask[200];int nf[200],f[200][20],nb[200],bk[200][20];int click[9];}Wh;
typedef struct{uint64_t k;int d;}He;static He*ht;static int hcap=1<<22;static uint64_t*hq;
static uint64_t mix(uint64_t x){x^=x>>31;x*=0x9E3779B97F4A7C15ULL;x^=x>>29;return x;}
static int *hpos;
static int put(uint64_t k,int d,int*cnt){uint64_t h=mix(k)&(hcap-1);while(ht[h].k!=~0ULL){if(ht[h].k==k)return 0;h=(h+1)&(hcap-1);}ht[h].k=k;ht[h].d=d;hq[*cnt]=k;hpos[*cnt]=h;(*cnt)++;return 1;}
static int getd(uint64_t k){uint64_t h=mix(k)&(hcap-1);while(ht[h].k!=k)h=(h+1)&(hcap-1);return ht[h].d;}
static void ginit(void){ht=malloc(sizeof(He)*hcap);for(int i=0;i<hcap;i++)ht[i].k=~0ULL;hq=malloc(8L*hcap);hpos=malloc(4L*hcap);}
static int lv[3][3][27];
static void edge(Wh*w,int a,int b){w->f[a][w->nf[a]++]=b;w->bk[b][w->nb[b]++]=a;if(w->nf[a]>19||w->nb[b]>19)exit(8);}
/* mode 0 clicks only, 1 half stops, 2 every order of the edges with overlap, 3 as 2 but the marble hole closes first and opens last, 4 also every order without overlap */
static void wheel(const Bd*b,int i,int mode,Wh*w){memset(w,0,sizeof*w);for(int t=0;t<9;t++){int m=0;for(int j=0;j<3;j++)if(!notch(b,i,j,t))m|=1<<j;if(t!=b->hole[i])m|=8;w->mask[t]=m;w->click[t]=t;}w->n=9;
 for(int t=0;t<9;t++){int A=w->mask[t],B=w->mask[(t+1)%9],u=(t+1)%9;if(mode==0){edge(w,t,u);continue;}if(mode==1){int g=w->n++;w->mask[g]=A|B;edge(w,t,g);edge(w,g,u);continue;}
  /* node per (closed set of closers, closed set of openers): state (X subset of B\A already closed, Y subset of A\B still closed) */
  int cl=B&~A,op=A&~B;int id[16][16];memset(id,-1,sizeof id);
  for(int X=cl;;X=(X-1)&cl){for(int Y=op;;Y=(Y-1)&op){int ok=1;if(X==0&&Y==op){id[X][Y]=t;ok=0;}else if(X==cl&&Y==0){id[X][Y]=u;ok=0;}
     else{if(mode<4&&!(Y==op||X==cl))ok=0;if(mode==3){if((cl&8)&&!(X&8))ok=0;if((op&8)&&!(Y&8))ok=0;}}
     if(ok){id[X][Y]=w->n;w->mask[w->n++]=(A&B)|X|Y;}if(!Y)break;}if(!X)break;}
  for(int X=0;X<16;X++)for(int Y=0;Y<16;Y++)if(id[X][Y]>=0)for(int X2=0;X2<16;X2++)for(int Y2=0;Y2<16;Y2++)if(id[X2][Y2]>=0&&(X2&X)==X&&(Y2&Y)==Y2&&(X2!=X||Y2!=Y)){int a=id[X][Y],c=id[X2][Y2];if(a!=c&&!(a==u))edge(w,a,c);}
 }}
typedef struct{int p[3],o[3],k,w;}St;
static int SIDE=0;static int *stamp,gen;static int rep[3][27];
static int fresh(const St*s,int i){if(!stamp)stamp=calloc(200L*19683*4,4);long x=s->p[i];x=x*4+s->k;for(int j=0;j<3;j++)x=x*27+s->o[j];if(stamp[x]==gen)return 0;stamp[x]=gen;return 1;}
static uint64_t pk(const St*s){uint64_t r=s->w+1;r=r*4+s->k;for(int j=0;j<3;j++)r=r*27+s->o[j];for(int i=0;i<3;i++)r=r*200+s->p[i];return r;}
static St up(uint64_t r){St s;for(int i=2;i>=0;i--){s.p[i]=r%200;r/=200;}for(int j=2;j>=0;j--){s.o[j]=r%27;r/=27;}s.k=r%4;s.w=r/4-1;return s;}
static Wh W[3];
static int gf(const St*s,int j){int o=s->o[j];if(!s->w)return o;for(;;){int p=o+s->w;if(p<0||p>H)return o;for(int i=0;i<3;i++)if(lv[i][j][p]&&(W[i].mask[s->p[i]]>>j&1))return o;o=p;}}
static int gd(const St*s){int k=s->k;if(s->w==1)while(k<3&&!(W[k].mask[s->p[k]]>>3&1))k++;else if(s->w)while(k>0&&!(W[k-1].mask[s->p[k-1]]>>3&1))k--;return k;}
static St settle(St s){St r=s;for(int j=0;j<3;j++)r.o[j]=gf(&s,j);r.k=gd(&s);return r;}
/* spin: 0 settle at each stop, 1 any subset may lag */
static int gsolve(const Bd*b,int mode,int spin,int early,int*count,uint64_t*path,int*plen){for(int i=0;i<3;i++){for(int j=0;j<3;j++)for(int o=0;o<=H;o++)lv[i][j][o]=inside(b,i,j,o);wheel(b,i,mode,&W[i]);}
 St s={{0,0,0},{0,0,0},0,1};int t=0,h=0,best=-1;for(int j=0;j<3;j++)for(int i=0;i<3;i++)if(lv[i][j][0]&&(W[i].mask[0]>>j&1)){*count=0;return -2;}
 s=settle(s);put(pk(&s),0,&t);static St q[2000000];for(int j=0;j<3;j++)for(int o=0;o<=H;o++){rep[j][o]=o==0;for(int i=0;i<3&&o;i++)if(inside(b,i,j,o)!=inside(b,i,j,o-1))rep[j][o]=1;}uint64_t win=0;
 static int par[1<<22];par[0]=-1;int wi=-1;
 while(h<t){int me=h;uint64_t x=hq[h++];s=up(x);int d=getd(x);if(s.k==3&&best<0){best=d;win=x;wi=me;if(early)break;}
  int t0=t;for(int w2=-1;w2<2;w2++)if(w2!=s.w&&(w2||SIDE)){St f=s;f.w=w2;f=settle(f);put(pk(&f),d+1,&t);}
  for(int i=0;i<3;i++)for(int dir=0;dir<2;dir++){int a=0,z=0;q[z++]=s;gen++;fresh(&s,i);
   while(a<z){St c=q[a++];int n=dir?W[i].nf[c.p[i]]:W[i].nb[c.p[i]];for(int e=0;e<n;e++){St v=c;v.p[i]=dir?W[i].f[c.p[i]][e]:W[i].bk[c.p[i]][e];int ok=1;for(int j=0;j<3;j++)if(lv[i][j][v.o[j]]&&(W[i].mask[v.p[i]]>>j&1))ok=0;if(!ok)continue;
     St g=settle(v);put(pk(&g),d+1,&t);int m=0;for(int j=0;j<3;j++)if(g.o[j]!=v.o[j])m|=1<<j;if(g.k!=v.k)m|=8;
     if(spin<2){for(int u=spin?m:0;;u=(u-1)&m){St y=g;for(int j=0;j<3;j++)if(u>>j&1)y.o[j]=v.o[j];if(u>>3&1)y.k=v.k;if(fresh(&y,i))q[z++]=y;if(!u)break;}}
     else{int L[3][30],n[3];for(int j=0;j<3;j++){n[j]=0;for(int o=v.o[j];;o+=s.w){if(o==v.o[j]||o==g.o[j]||rep[j][o])L[j][n[j]++]=o;if(o==g.o[j])break;}}
      for(int A=0;A<n[0];A++)for(int B=0;B<n[1];B++)for(int C=0;C<n[2];C++)for(int K=v.k;;K+=s.w){St y=g;y.o[0]=L[0][A];y.o[1]=L[1][B];y.o[2]=L[2][C];y.k=K;if(fresh(&y,i)){q[z++]=y;if(z>1999000)exit(7);}if(K==g.k)break;}}}}}
  for(int y=t0;y<t;y++)par[y]=me;}
 if(path&&wi>=0){int n=0;for(int y=wi;y>=0;y=par[y])path[n++]=hq[y];*plen=n;}
 *count=t;for(int y=0;y<t;y++)ht[hpos[y]].k=~0ULL;return best;}
