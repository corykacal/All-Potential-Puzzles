// Exact sliding of three linked bodies on a network of slots. 1 unit = 1 mm.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#define P 36
#define RR 64
#define QQ 48
#define MAXC 8
#define MAXR 6
static uint8_t T[3][3][2*RR+1][2*QQ+1];
typedef struct{int C,R,riv; uint8_t h[MAXC][MAXR],v[MAXC][MAXR]; int s[3];} Board; // h[c][r]: slot from c to c+1, v[c][r]: from r to r+1; s: start cells c*8+r
typedef struct{int16_t x[3],y[3];} St;
static double WT[3]={1.09,1.0,0.80}, CX[3]={0.6,0.2,0.3}; static int HALF=19,LINKS=1,SHAPES=1;
static void load(void){FILE*f=fopen("table.bin","rb"); if(!f||fread(T,1,sizeof T,f)!=sizeof T) exit(3); fclose(f);}
static inline int hit(int i,int j,const int*x,const int*y){int dx=x[j]-x[i],dy=y[j]-y[i]; if(dx<-RR||dx>RR||dy<-QQ||dy>QQ) return 0; 
  if(!SHAPES) return abs(dx)<P&&abs(dy)<P; return T[i][j][dx+RR][dy+QQ];}
static int open_(const Board*b,int x,int y,int d){ // may the stem move 1 mm
  if(d<2){ if(y%P) return 0; int r=y/P; int c= d==0? x/P : (x-1)/P; if(d==1&&x==0) return 0; if(c>=b->C-1) return 0; return b->h[c][r]; }
  if(x%P) return 0; int c=x/P; int r= d==2? y/P : (y-1)/P; if(d==3&&y==0) return 0; if(r>=b->R-1) return 0; return b->v[c][r]; }
static int link_(const int*x,const int*y,int f,int l){return LINKS&&x[l]-x[f]==P&&y[l]==y[f];}
static int fallen(const Board*b,const int*x,const int*y){ // 1-based mask of pieces that drop
  double a=b->riv*P-HALF,z=b->riv*P+HALF; int g[3]={0,1,2};
  if(link_(x,y,1,0)) g[1]=g[0]; if(link_(x,y,2,1)) g[2]=g[1]; if(link_(x,y,2,0)) g[2]=g[0];
  int m=0; for(int k=0;k<3;k++){ double w=0,s=0,lo=1e9,hi=-1e9; int q=0; for(int i=0;i<3;i++) if(g[i]==k){ q|=1<<i; w+=WT[i]; s+=WT[i]*(x[i]+CX[i]);
      double l=x[i]-11,r=x[i]+12; if(l<a){ if(l<lo)lo=l; double e=r<a?r:a; if(e>hi)hi=e;} if(r>z){ if(r>hi)hi=r; double e=l>z?l:z; if(e<lo)lo=e;} }
    if(q&&(s/w<lo||s/w>hi)) m|=q; } return m;}
static int D[4][2]={{1,0},{-1,0},{0,1},{0,-1}};
// returns mask of fallen (0 if fine). stop>0: stop after that many mm
static int tilt(const Board*b,St*s,int d,int stop){int x[3],y[3]; for(int i=0;i<3;i++)x[i]=s->x[i],y[i]=s->y[i]; int f=0;
  for(int t=0;!stop||t<stop;t++){int m[3]; for(int i=0;i<3;i++) m[i]=open_(b,x[i],y[i],d);
    int clear=1; for(int i=0;i<3;i++)for(int j=i+1;j<3;j++) if(m[i]!=m[j]&&abs(x[i]-x[j])<60&&abs(y[i]-y[j])<45) clear=0;
    for(int ch=!clear;ch;){ch=0; int nx[3],ny[3]; for(int i=0;i<3;i++) nx[i]=x[i]+m[i]*D[d][0],ny[i]=y[i]+m[i]*D[d][1];
      for(int i=0;i<3;i++) for(int j=0;j<3;j++) if(i!=j&&m[i]&&!m[j]&&hit(i,j,nx,ny)){m[i]=0;ch=1;break;} }
    if(!(m[0]|m[1]|m[2])) break; for(int i=0;i<3;i++) x[i]+=m[i]*D[d][0],y[i]+=m[i]*D[d][1];
    int near=0,lim=b->riv*P-30; for(int i=0;i<3;i++) near|=x[i]>lim; if(near&&(f=fallen(b,x,y))) break; }
  for(int i=0;i<3;i++)s->x[i]=x[i],s->y[i]=y[i]; return f;}
static int won(const Board*b,const St*s){for(int i=0;i<3;i++) if(s->x[i]<(b->riv)*P+30) return 0; return 1;}
#define HS (1<<20)
static St hk[HS]; static int hv[HS]; static int hstamp[HS],stamp=0;
static int find(const St*s,int*isnew,int val){uint64_t k=0; for(int i=0;i<3;i++) k=k*1000003u+s->x[i]*311u+s->y[i]; k*=0x9E3779B97F4A7C15ull; unsigned p=k>>44;
  while(hstamp[p]==stamp){ if(!memcmp(&hk[p],s,sizeof(St))){*isnew=0;return hv[p];} p=(p+1)&(HS-1);} hstamp[p]=stamp; hk[p]=*s; hv[p]=val; *isnew=1; return val;}
#define MS 200000
static St q[MS]; static int dist[MS],par[MS],pd[MS],nx_[MS][4]; static int nst;
static void startst(const Board*b,St*s){memset(s,0,sizeof*s); for(int i=0;i<3;i++) s->x[i]=(b->s[i]/8)*P,s->y[i]=(b->s[i]%8)*P;}
// full search of complete tilts. returns shortest or -1. nx_: -1 no change, -2 fall
static int bfs(const Board*b,int all,int*goal){stamp++; St s; startst(b,&s); int nw; find(&s,&nw,0); q[0]=s; dist[0]=0; par[0]=-1; nst=1; int best=-1; *goal=-1;
  for(int a=0;a<nst;a++){ if(won(b,&q[a])){ for(int d=0;d<4;d++) nx_[a][d]=-1; if(best<0){best=dist[a];*goal=a; if(!all) return best;} continue; }
    for(int d=0;d<4;d++){ s=q[a]; if(tilt(b,&s,d,0)){nx_[a][d]=-2;continue;} if(!memcmp(&s,&q[a],sizeof s)){nx_[a][d]=-1;continue;}
      int id=find(&s,&nw,nst); if(nw){ if(nst>=MS) return -1; q[nst]=s; dist[nst]=dist[a]+1; par[nst]=a; pd[nst]=d; nst++; } nx_[a][d]=id; } }
  return best;}
