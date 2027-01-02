#define CAP 420
#include "eval.h"
// usage: s2 seed hole seconds T0 T1 [F B]
static Asm L[9000]; static int NA, HOLE; static int ord[9000]; static float val[9000], nval[9000];
static const int PM[6][3]={{0,1,2},{1,2,0},{2,0,1},{0,2,1},{2,1,0},{1,0,2}};
typedef struct{float v;int b,H;uint8_t m[ST][7];}Q; static Q qs[9000]; static int nq;
static int unlike(const uint8_t a[ST][7],const uint8_t b[ST][7],int cap){int w=0;for(int f=0;f<ST;f++)for(int i=0;i<4;i++)w+=abs(a[f][i]-b[f][i]);if(w>=cap)return cap;int best=cap;for(int p=0;p<6;p++){int d=w;for(int f=0;f<ST;f++)for(int j=0;j<3;j++)d+=abs(a[f][4+j]-b[f][4+PM[p][j]]);if(d<best)best=d;}return best;}
static double value(const Card*C){int H=C->H;if(H<4)return 0;int m=0,used=0,thin=0;for(int f=0;f<ST;f++){if(C->mx[f]>m)m=C->mx[f];if(f&&!C->mn[f])thin++;}for(int p=0;p<7;p++)used+=C->use[p]>0;
 double v=H==4?.1:H==5?.3:1,o=(double)m/H-.5;if(o>0)v*=exp(-6*o);int need=H<9?6:7;for(int p=used;p<need;p++)v*=.75;for(int p=1;p<thin;p++)v*=.6;if(thin)v*=.9;return v;}
static int band(int H){return H<11?0:H<17?1:H<23?2:3;}
static int cmp(const void*a,const void*b){float x=((Q*)a)->v,y=((Q*)b)->v;return x<y?1:x>y?-1:0;}
static double total(double*by,int*g){qsort(qs,nq,sizeof(Q),cmp);double s[4]={0};if(g)memset(g,0,16);static int kept[9000];int nk=0;for(int i=0;i<nq;i++){int mind=4;for(int k=0;k<nk&&mind>0;k++)if(abs(qs[i].H-qs[kept[k]].H)<4){int d=unlike(qs[i].m,qs[kept[k]].m,mind);if(d<mind)mind=d;}
  static const double F[5]={.03,.1,.25,.5,1};double v=qs[i].v*F[mind];if(mind==4||(mind==3&&!qs[i].b)){kept[nk++]=i;v=qs[i].v;if(g&&qs[i].v>=.89)g[qs[i].b]++;}s[qs[i].b]+=v;}
 static const double W[4]={1,1.3,1.8,2.5};double t=0;for(int b=0;b<4;b++){t+=W[b]*(s[b]<10?s[b]:10+.3*(s[b]-10));if(by)by[b]=s[b];}return t;}
static double score(const Box*X,double thr,double*by,int*g){nq=0;double t=0;int checked=0;for(int q=0;q<NA;q++){int i=ord[q];nval[i]=0;if(!checked&&val[i]<=0){checked=1;if(thr>0&&total(0,0)+t+.12*thr+.5<thr)return -1;}
  Card C;if(solve(X,&L[i],HOLE,CAP,&C)<0){if(C.why>=2)t+=.01;continue;}double v=value(&C);nval[i]=v;if(v<=.02)continue;t+=.02;Q*z=&qs[nq++];z->v=v;z->H=C.H;z->b=band(C.H);memcpy(z->m,C.shape,sizeof z->m);}
 return t+total(by,g);}
static void accept_order(void){memcpy(val,nval,sizeof(float)*NA);int a=0;static int o[9000];int z=NA;for(int i=0;i<NA;i++)if(val[i]>0)o[a++]=i;else o[--z]=i;memcpy(ord,o,sizeof(int)*NA);}
static void mutate(Box*X){for(int c=1+(ri(3)==0)+(ri(6)==0);c--;){double x=rf();if(x<.24){int i=ri(X->F),g=X->rim[i]^1<<ri(6),n=__builtin_popcount(g);if(n>=1&&n<=5)X->rim[i]=g;}else if(x<.31){int i=ri(X->F),g=X->rim[i],k=1+ri(5);X->rim[i]=(g<<k|g>>(6-k))&63;}else if(x<.43)X->pk[ri(X->F)]=ri(6);else if(x<.91)X->tee[ri(X->B)][ri(4)]=TOOTH[ri(7)];else if(x<.95){int j=ri(X->B),a=ri(4),b=ri(4);uint8_t t=X->tee[j][a];X->tee[j][a]=X->tee[j][b];X->tee[j][b]=t;}else{int l=ri(4),a=ri(X->B),b=ri(X->B);uint8_t t=X->tee[a][l];X->tee[a][l]=X->tee[b][l];X->tee[b][l]=t;}}}
int main(int c,char**v){init();int seed=atoi(v[1]);rs^=seed*2654435761ull*977;for(int i=0;i<20;i++)rnd();HOLE=atoi(v[2]);double sec=atof(v[3]),T0=atof(v[4]),T1=atof(v[5]),by[4];int g[4],F=c>6?atoi(v[6]):4,B=c>7?atoi(v[7]):3;Box A;double a=-1,t0=now();long it=0;Box tmp={.F=F,.B=B};NA=assemblies(&tmp,L);for(int i=0;i<NA;i++)ord[i]=i;
 for(int q=0;q<400;q++){Box X;random_box(&X,F,B);double s=score(&X,0,by,g);if(s>a){a=s;A=X;}}score(&A,0,by,g);accept_order();
 Box best=A;double bs=a;double fr;while((fr=(now()-t0)/sec)<1){it++;double T=T0*pow(T1/T0,fr);Box X=A;mutate(&X);double thr=a+T*log(rf()+1e-12),s=score(&X,thr,by,g);if(s>=thr){A=X;a=s;accept_order();if(a>bs){bs=a;best=A;}}}
 score(&best,0,by,g);printf("%.1f seed %d hole %d it %ld good %d %d %d %d soft %.1f %.1f %.1f %.1f  ",bs,seed,HOLE,it,g[0],g[1],g[2],g[3],by[0],by[1],by[2],by[3]);show(&best);puts("");}
