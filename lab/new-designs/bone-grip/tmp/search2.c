// studded cuff + 4 fingertips. coarse grid search over stud layouts
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define NC 30
#define NL 5
#define SUB 4
static double PX=18,Y0=20,P=9,RSUM=7.0,RMAX=46;
static int mode; // coupling
static unsigned long long rs=88172645463325252ULL; static unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs>>11;}
static double ur(){return (rnd()%1000000)/1e6;}
typedef struct{double r,a;}Stud;
static unsigned char node[4][NL][NC], tc[4][NL][NC], tf[4][NL][NC]; // tc: c->c+1 ok , tf: a->a+1 ok
static double colx[4];
static int ok(Stud*s,int n,double x,double y,double c){ // c degrees: studs rotated by c
  for(int k=0;k<n;k++){double t=(s[k].a+c)*M_PI/180; double X=s[k].r*sin(t),Y=s[k].r*cos(t); double d=(X-x)*(X-x)+(Y-y)*(Y-y); double m=RSUM; if(d<m*m)return 0;} return 1;}
static void tables(Stud*s,int n){double D=360.0/NC;
  for(int i=0;i<4;i++)for(int a=0;a<NL;a++)for(int c=0;c<NC;c++){double y=Y0+P*a; 
    int q=1; for(int u=0;u<=SUB&&q;u++) q=ok(s,n,colx[i],y,(c+(double)u/SUB)*D); tc[i][a][c]=q; node[i][a][c]=ok(s,n,colx[i],y,c*D);
    if(a<NL-1){q=1;for(int u=0;u<=SUB&&q;u++) q=ok(s,n,colx[i],y+P*u/SUB,c*D); tf[i][a][c]=q;}}
}
// coupling: lim[k][0]: max a[k+1]-a[k], lim[k][1]: max a[k]-a[k+1]
static int lim[3][2];
static int drag(int*a,int k,int d,int c){ // move finger k by d with drag; returns 0 if blocked
  int b[4]={a[0],a[1],a[2],a[3]}; int mv[4]={0,0,0,0}; mv[k]=1; 
  for(int pass=0;pass<4;pass++) for(int e=0;e<3;e++){int l=b[e]+(mv[e]?d:0), r=b[e+1]+(mv[e+1]?d:0); if(r-l>lim[e][0]){ if(d>0&&!mv[e])mv[e]=1; else if(d<0&&!mv[e+1])mv[e+1]=1; } if(l-r>lim[e][1]){ if(d>0&&!mv[e+1])mv[e+1]=1; else if(d<0&&!mv[e])mv[e]=1; }}
  for(int i=0;i<4;i++)if(mv[i]){int n=b[i]+d; if(n<0||n>=NL)return 0; if(d>0? !tf[i][b[i]][c] : !tf[i][n][c])return 0; }
  for(int i=0;i<4;i++)if(mv[i])a[i]+=d; return 1;}
#define NS (625*NC)
static int dist[NS],par[NS],q[NS],qn; static int plab[NS];
static int enc(int*a,int c){return (((a[0]*5+a[1])*5+a[2])*5+a[3])*NC+c;}
static void dec(int s,int*a,int*c){*c=s%NC;s/=NC;a[3]=s%5;s/=5;a[2]=s%5;s/=5;a[1]=s%5;a[0]=s/5;}
static int cstep(int*a,int c,int d){int e=d>0?c:(c+NC-1)%NC; for(int i=0;i<4;i++)if(!tc[i][a[i]][e])return -1; return (c+d+NC)%NC;}
static int solve(int start){ // stroke BFS
  memset(dist,-1,sizeof dist); qn=0; q[qn++]=start; dist[start]=0;par[start]=-1; int h=0;
  while(h<qn){int s=q[h++],a[4],c;dec(s,a,&c); if(a[0]==4&&a[1]==4&&a[2]==4&&a[3]==4)return s;
    for(int d=-1;d<=1;d+=2){int c2=c; for(int k=0;k<NC;k++){c2=cstep(a,c2,d); if(c2<0)break; int t=enc(a,c2); if(dist[t]<0){dist[t]=dist[s]+1;par[t]=s;plab[t]=d*10+0;q[qn++]=t;}}}
    for(int k=0;k<4;k++)for(int d=-1;d<=1;d+=2){int b[4]={a[0],a[1],a[2],a[3]}; while(drag(b,k,d,c)){int t=enc(b,c); if(dist[t]<0){dist[t]=dist[s]+1;par[t]=s;plab[t]=d*10+(d>0?1:-1)*(k+1);q[qn++]=t;}}}
  } return -1;}
static int bestStart; 
static int score1(Stud*s,int n,int*len){tables(s,n); // all starts c with all a=0 legal; connected comps; take max over components? use a given start: choose max
  int best=-1; bestStart=-1; static char seen[NC]; memset(seen,0,NC);
  for(int c=0;c<NC;c++){int l=1;for(int i=0;i<4;i++)l&=node[i][0][c]; if(!l||seen[c])continue; int a[4]={0,0,0,0}; int g=solve(enc(a,c)); 
    if(g>=0&&dist[g]>best){best=dist[g];bestStart=c;} }
  *len=best; return best;}
static int TGT=99; static int score(Stud*s,int n,int*len){int a,b; RSUM=7.9; score1(s,n,&a); if(a<0){*len=-1;return -1;} int bs=bestStart; RSUM=6.1; score1(s,n,&b); *len=a<b?a:b; if(bestStart!=bs)*len-=3; if(a!=b)*len-=1; if(*len>TGT)*len=2*TGT-*len; bestStart=bs; return *len;}
int main(int argc,char**argv){ mode=atoi(argv[1]); rs^=(unsigned long long)atoi(argv[2])*7919*104729; int secs=atoi(argv[3]); int nmax=argc>4?atoi(argv[4]):9; if(argc>5)TGT=atoi(argv[5]); int keep=argc>6?atoi(argv[6]):0;
  for(int i=0;i<4;i++)colx[i]=(i-1.5)*PX;
  int L[6][3][2]={{{9,9},{9,9},{9,9}},{{1,1},{1,1},{1,1}},{{0,9},{0,9},{0,9}},{{1,9},{1,9},{1,9}},{{0,9},{9,9},{9,0}},{{2,2},{2,2},{2,2}}}; memcpy(lim,L[mode],sizeof lim);
  extern long time(long*); long t0=time(0); int gb=-1; long ev=0;
  while(time(0)-t0<secs){ Stud s[16]; int n=0; int want=5+rnd()%(nmax-4);
    #define NEW(S) {S.r=21+ (RMAX-21)*sqrt(ur()); S.a=ur()*360;}
    for(int tr=0;n<want&&tr<200;tr++){NEW(s[n]);int q=1;for(int k=0;k<n;k++){double dx=s[k].r*cos(s[k].a*M_PI/180)-s[n].r*cos(s[n].a*M_PI/180),dy=s[k].r*sin(s[k].a*M_PI/180)-s[n].r*sin(s[n].a*M_PI/180);if(dx*dx+dy*dy<100)q=0;}if(q)n++;}
    int cur,len;cur=score(s,n,&len); ev++; int stale=0; Stud B[16];memcpy(B,s,sizeof s);int bn=n,bs=bestStart;
    while(stale<1200&&time(0)-t0<secs){Stud u[16];memcpy(u,s,sizeof s);int m=n; int op=rnd()%10;
      if(op<2&&m<nmax){NEW(u[m]);m++;} else if(op<4&&m>4){int k=rnd()%m;u[k]=u[--m];} else if(op<7){int k=rnd()%m;NEW(u[k]);} else {int k=rnd()%m;u[k].r+=(ur()-.5)*6;u[k].a+=(ur()-.5)*24;if(u[k].r<21)u[k].r=21;if(u[k].r>RMAX)u[k].r=RMAX;}
      int q=1;for(int i=0;i<m&&q;i++)for(int k=0;k<i;k++){double dx=u[k].r*cos(u[k].a*M_PI/180)-u[i].r*cos(u[i].a*M_PI/180),dy=u[k].r*sin(u[k].a*M_PI/180)-u[i].r*sin(u[i].a*M_PI/180);if(dx*dx+dy*dy<100){q=0;break;}} if(!q)continue;
      int v=score(u,m,&len);ev++; if(v>cur||(v==cur&&m<=n)||(v==cur-1&&rnd()%40==0)){ int cur0=cur; if(v>cur)stale=0; cur=v;memcpy(s,u,sizeof u);n=m; if(v>gb||(keep&&v>=keep&&v>cur0)){if(v>gb)gb=v;bs=bestStart;printf("%d studs=%d start=%d ev=%ld :",v,n,bs,ev);for(int k=0;k<n;k++)printf(" %.1f,%.1f",s[k].r,s[k].a<0?s[k].a+360:fmod(s[k].a,360));printf("\n");fflush(stdout);} } stale++; }
  } fprintf(stderr,"evals %ld\n",ev); }
