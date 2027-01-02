#include <stdio.h>
#include <time.h>
#include "tab.c"
typedef struct{int n;double p[6],L[6],w[6];int pl[6];double S;double q[12];}D;
static unsigned long long z=1; static unsigned rn(){z^=z<<13;z^=z>>7;z^=z<<17;return z>>20;} static int R(int a,int b){return a+rn()%(b-a+1);}
static u8 W[6*128*13],Hh[36*169],W5[6*128*5],H5[36*25];
static int run(D*d,int T,int whole,int*states){ double dx=4; double m=0; for(int i=0;i<d->n;i++)if(d->L[i]>m)m=d->L[i]; int k=ceil((d->S+m+6)/dx); double x0=-k*dx; int X=(int)((d->q[3]-d->S-x0)/dx)+1,n=d->n; if(X>128)return -9;
  tables(n,d->p,d->L,d->w,d->pl,d->S,d->q,X,x0,dx,T,1.0,.6,W,Hh); int U=(T-1)/2; u8*w=W,*h=Hh; int TT=T;
  if(whole){ int lo[5]={0,0,U,U,T-1},hi[5]={0,U,U,T-1,T-1}; for(int i=0;i<n*X;i++)for(int a=0;a<5;a++){u8 b=0;for(int t=lo[a];t<=hi[a];t++)b|=W[i*T+t];W5[i*5+a]=b;}
    for(int i=0;i<n*n;i++)for(int a=0;a<5;a++)for(int b=0;b<5;b++){u8 v=0;for(int t=lo[a];t<=hi[a];t++)for(int u=lo[b];u<=hi[b];u++)v|=Hh[(i*T+t)*T+u];H5[(i*5+a)*5+b]=v;} w=W5;h=H5;TT=5;U=2;}
  int f0=-1,f1=-1; for(int x=0;x<X;x++){ if(x0+x*dx<6)continue; int ok=1; for(int i=0;i<n;i++)ok&=!w[(i*X+x)*TT+U]; if(ok){if(f0<0)f0=x;f1=x;} } if(f0<0)return -5;
  for(int x=f0;x<=f1;x++)for(int i=0;i<n;i++)if(w[(i*X+x)*TT+U])return -5;
  int ga[6],pa[600]; for(int i=0;i<n;i++)ga[i]=U; return bfs(n,X,TT,w,h,0,ga,f0,f1,ga,states,pa,600,0,0); }
static int okd(D*d){ int n=d->n; double*q=d->q; if(d->p[0]<d->w[0]+3||d->p[n-1]>d->S-d->w[n-1]-2||q[0]<12||q[0]>52||q[3]>196||q[3]<q[0]+d->S||d->S<76)return 0; for(int i=0;i<n;i++)if(d->L[i]<24||d->L[i]>62)return 0; for(int i=0;i+1<n;i++)if(d->p[i+1]-d->p[i]<d->w[i]+d->w[i+1]+2)return 0;
  double wm=0; for(int i=0;i<n;i++)if(d->w[i]>wm)wm=d->w[i]; for(int k=0;k<q[5];k++){double*g=q+6+3*k; if(g[0]<q[0]+16||g[0]>q[3]-14||g[2]<wm*2+1||g[2]>q[2]||g[1]<10||g[1]>40)return 0;} return 1;}
static void fixh(D*d){double m=0,wm=0;for(int i=0;i<d->n;i++){if(d->L[i]>m)m=d->L[i];if(d->w[i]>wm)wm=d->w[i];} d->q[2]=m+4; d->q[1]=wm+2;}
static void des(D*d,int n,int nd,int wl,int wh){ d->n=n; d->S=R(20,31)*4; for(int i=0;i<n;i++){d->p[i]=R(5,(int)d->S/2-5)*2;d->L[i]=R(12,31)*2;d->pl[i]=R(0,1);} double w=R(wl,wh); for(int i=0;i<n;i++)d->w[i]=w;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(d->p[j]<d->p[i]){double t=d->p[i];d->p[i]=d->p[j];d->p[j]=t;} double*q=d->q; q[0]=R(3,12)*4; q[3]=R(36,49)*4; q[4]=R(2,6)*4; q[5]=nd; for(int k=0;k<nd;k++){q[6+3*k]=R(10,46)*4;q[7+3*k]=R(5,16)*2;q[8+3*k]=R(5,24)*2;} fixh(d);}
static void mut(D*d){ int n=d->n,c=R(1,3); double*q=d->q; while(c--){int k=R(0,10),i=R(0,n-1); double s=(R(0,1)*2-1)*R(1,3)*2; if(k<=2)d->p[i]+=s; else if(k<=5)d->L[i]+=s; else if(k==6)d->pl[i]^=1; else if(k==7)q[0]+=s>0?4:-4; else if(k==8){double v=s>0?4:-4;q[3]+=v;if(R(0,1))d->S+=v;} else if(k==9){d->S+=s>0?4:-4;} else if(q[5]>0){int j=R(0,(int)q[5]-1);q[6+3*j+R(0,2)]+=s;} } fixh(d);}
static double score(D*d,double cur,int*f,int*w,int*st){ *f=*w=0; if(!okd(d))return -9; int T=d->n>3?9:13,s0; *w=run(d,T,1,&s0); if(*w<9||*w*1.1<cur)return *w*.5; *f=run(d,T,0,st); return *f>0?*f+.1*(*w>*f?*f:*w):0; }
int main(int c,char**v){ z=atoi(v[1])*7919+13; int n=atoi(v[2]),nd=atoi(v[4]),wl=atoi(v[5]),wh=atoi(v[6]); double TT=atof(v[3]); time_t t0=time(0); long tried=0; double rec=atof(v[7]);
  #define EL difftime(time(0),t0)
  while(EL<TT){ D b,e; double cur=-10; int f,w,st; for(int k=0;k<400;k++){des(&e,n,nd,wl,wh); double s=score(&e,cur,&f,&w,&st); tried++; if(s>cur){cur=s;b=e;}} int stall=0;
    while(stall<700&&EL<TT){ e=b; mut(&e); double s=score(&e,cur,&f,&w,&st); tried++; if(s>=cur){stall=s>cur?0:stall+1; cur=s;b=e;} else stall++; }
    score(&b,0,&f,&w,&st); if(f>=rec){ printf("%d %d %d | ([",f,w,st); for(int i=0;i<n;i++)printf("%g,",b.p[i]); printf("],["); for(int i=0;i<n;i++)printf("%g,",b.L[i]); printf("],["); for(int i=0;i<n;i++)printf("%g,",b.w[i]); printf("],["); for(int i=0;i<n;i++)printf("%d,",b.pl[i]); printf("],%g,(%g,%g,%g,%g,%g,[",b.S,b.q[0],b.q[1],b.q[2],b.q[3],b.q[4]); for(int k=0;k<nd;k++)printf("(%g,%g,%g),",b.q[6+3*k],b.q[7+3*k],b.q[8+3*k]); printf("]))\n"); fflush(stdout);} }
  fprintf(stderr,"tried %ld\n",tried); }
