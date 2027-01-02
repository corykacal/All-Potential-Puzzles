#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
/* Hourglass board: rims[3] bits (1=notch), combs[3] bits (1=tooth), holes */
typedef struct{int rim[3],comb[3],hole[3];}Bd;
static const int Q=9;enum{H=26};
static const int LV[11]={-26,-13,0,13,26,39,52,65,78,91,104}; /* 2*6.5*(c-2) in quarter... units of half mm: 6.5mm=13 half mm */
static int inside(const Bd*b,int i,int j,int o){for(int c=0;c<11;c++)if(b->comb[j]>>c&1){int d=LV[c]+o-52*i;if(d<0)d=-d;if(d<11)return 1;}return 0;}
static inline int notch(const Bd*b,int i,int j,int t){return b->rim[i]>>((3*j-t+9)%9)&1;}
static int8_t *dist;static int *qu;static long cap=18L*18*18*2*4*16*16*16;
typedef struct{int N,R,spin;int nh[3];int8_t hv[3][16],idx[3][27];uint8_t lev[3][3][27];uint8_t opn[3][3][18];int hole[3];}S;
static void setup(S*s,const Bd*b,int half,int spin){s->R=half?2:1;s->N=9*s->R;s->spin=spin;
 for(int i=0;i<3;i++){s->hole[i]=b->hole[i]*s->R;for(int j=0;j<3;j++){for(int o=0;o<=H;o++)s->lev[i][j][o]=inside(b,i,j,o);
  for(int t=0;t<s->N;t++){int q=t/s->R;s->opn[i][j][t]=notch(b,i,j,q)&&(!(t%s->R)||notch(b,i,j,(q+1)%9));}}}
 for(int j=0;j<3;j++){int n=0;memset(s->idx[j],-1,27);for(int o=0;o<=H;o++){int r=o==0||o==H;for(int i=0;i<3&&!r;i++)r=!s->lev[i][j][o]&&(s->lev[i][j][o-1]||s->lev[i][j][o+1]);if(r){s->idx[j][o]=n;s->hv[j][n++]=o;}}s->nh[j]=n;if(n>16)exit(9);}}
static inline int fall(const S*s,const int*th,int j,int o,int w){for(;;){int p=o-w; /* w=1 upright: offset grows in the python; keep same sign */ p=o+w;if(p<0||p>H)return o;for(int i=0;i<3;i++)if(s->lev[i][j][p]&&!s->opn[i][j][th[i]])return o;o=p;}}
static inline int drop(const S*s,const int*th,int k,int w){if(w==1)while(k<3&&th[k]==s->hole[k])k++;else while(k>0&&th[k-1]==s->hole[k-1])k--;return k;}
static inline int enc(const S*s,const int*th,const int*o,int k,int w){int r=(w==1);r=r*4+k;for(int j=0;j<3;j++)r=r*16+s->idx[j][o[j]];for(int i=0;i<3;i++)r=r*18+th[i];return r;}
typedef struct{int o[3],k;}Sub;
static int neigh(const S*s,int x,int*out){int th[3],o[3],k,w;for(int i=2;i>=0;i--){th[i]=x%18;x/=18;}for(int j=2;j>=0;j--){o[j]=s->hv[j][x%16];x/=16;}k=x%4;w=x/4?1:-1;int c=0;
 {int f[3];for(int j=0;j<3;j++)f[j]=fall(s,th,j,o[j],-w);out[c++]=enc(s,th,f,drop(s,th,k,-w),-w);}
 for(int i=0;i<3;i++)for(int d=-1;d<=1;d+=2){Sub A[400];int na=1;memcpy(A[0].o,o,12);A[0].k=k;int t0=th[i];
  for(int q=0;q<s->N-1&&na;q++){int t=(th[i]+d+s->N)%s->N;th[i]=t;Sub B[400];int nb=0;
   for(int a=0;a<na;a++){int ok=1;for(int j=0;j<3;j++)if(s->lev[i][j][A[a].o[j]]&&!s->opn[i][j][t])ok=0;if(!ok)continue;
    Sub f;int m=0;for(int j=0;j<3;j++){f.o[j]=fall(s,th,j,A[a].o[j],w);if(f.o[j]!=A[a].o[j])m|=1<<j;}f.k=drop(s,th,A[a].k,w);if(f.k!=A[a].k)m|=8;
    out[c++]=enc(s,th,f.o,f.k,w);
    for(int u=s->spin?m:0;;u=(u-1)&m){Sub z=f;for(int j=0;j<3;j++)if(u>>j&1)z.o[j]=A[a].o[j];if(u>>3&1)z.k=A[a].k;int dup=0;for(int y=0;y<nb;y++)if(!memcmp(&B[y],&z,sizeof z)){dup=1;break;}if(!dup)B[nb++]=z;if(!u)break;}}
   memcpy(A,B,sizeof(Sub)*nb);na=nb;}
  th[i]=t0;}
 return c;}
static void init(void){dist=malloc(cap);memset(dist,-1,cap);qu=malloc(4*4000000);}
/* returns fewest moves (or -1), number of positions; stops at the win if early; par receives parents if not null */
static int *par;
static int solve(const Bd*b,int half,int spin,int early,int*count,int*path,int*plen){S s;setup(&s,b,half,spin);int th[3]={0,0,0},o[3];
 for(int j=0;j<3;j++)for(int i=0;i<3;i++)if(s.lev[i][j][0]&&!s.opn[i][j][0]){*count=0;return -2;}
 for(int j=0;j<3;j++)o[j]=fall(&s,th,j,0,1);int k=drop(&s,th,0,1);
 int st=enc(&s,th,o,k,1),h=0,t=0,best=-1,win=-1;qu[t++]=st;dist[st]=0;static int out[200000];if(path)par[st]=-1;
 while(h<t){int x=qu[h++];if((x/(4096*5832))%4==3&&best<0){best=dist[x];win=x;if(early)break;}
  int c=neigh(&s,x,out);for(int y=0;y<c;y++)if(dist[out[y]]<0){dist[out[y]]=dist[x]+1;if(path)par[out[y]]=x;qu[t++]=out[y];}}
 *count=t;if(path&&win>=0){int n=0;for(int x=win;x>=0;x=par[x])path[n++]=x;*plen=n;}
 for(int y=0;y<t;y++)dist[qu[y]]=-1;return best;}
static int parse(const char*p,int*v,int n){*v=0;for(int i=0;i<n;i++)if(p[i]=='u'||p[i]=='T')*v|=1<<i;return 0;}
static const char*R0[3]={"u-uuuuuu-","u-uu-uu--","uu-uuuu-u"},*B0[3]={"T.T.T....TT","TT....TT..T",".T.TTT....T"};static const int H0[3]={2,2,7};
static void base(Bd*b){for(int i=0;i<3;i++){parse(R0[i],&b->rim[i],9);parse(B0[i],&b->comb[i],11);b->hole[i]=H0[i];}}
static void show(const Bd*b){for(int i=0;i<3;i++){for(int q=0;q<9;q++)putchar(b->rim[i]>>q&1?'u':'-');putchar(' ');}printf("| ");for(int i=0;i<3;i++){for(int q=0;q<11;q++)putchar(b->comb[i]>>q&1?'T':'.');putchar(' ');}printf("| %d %d %d",b->hole[0],b->hole[1],b->hole[2]);}
/* closed set at click t; bit 3 = marble. only bars that have both free and blocked heights at the wheel, or any that differ */
static int closed(const Bd*b,int i,int t,int marble){int c=0;for(int j=0;j<3;j++)if(!notch(b,i,j,t)){int any=0,all=1;for(int o=0;o<=H;o++){int l=inside(b,i,j,o);any|=l;all&=l;}if(any&&!all)c|=1<<j;}if(marble&&t!=b->hole[i])c|=8;return c;}
static int pop(int x){return __builtin_popcount(x);}
/* gaps that break the nested rule / gray rule */
static int bad(const Bd*b,int gray,int marble){int n=0;for(int i=0;i<3;i++)for(int t=0;t<9;t++){int p=closed(b,i,t,marble),q=closed(b,i,(t+1)%9,marble);if(gray)n+=pop(p^q)>1;else n+=(p&~q)&&(q&~p);}return n;}
