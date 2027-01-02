#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define NC 30
#define NL 5
#define SUB 3
#define NM 24
static double PX=18,Y0=20,P=9,RMAX=46,RMIN=21;
static unsigned long long rs=88172645463325252ULL; static unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs>>11;}
static double ur(){return (rnd()%1000000)/1e6;}
typedef struct{double r,a;}Stud;
static unsigned tc[4][NL],tf[4][NL],nd[4][NL]; static double colx[4];
static int lim[3][2];
static void tables(Stud*s,int n,double R){double D=2*M_PI/NC; double X[16],Y[16];
  memset(tc,0,sizeof tc);memset(tf,0,sizeof tf);memset(nd,0,sizeof nd);
  // work in stud frame: rotate tip by -c
  for(int i=0;i<4;i++)for(int a=0;a<NL;a++)for(int c=0;c<NC;c++){
    int q=1; for(int u=0;u<=SUB&&q;u++){double t=(c+(double)u/SUB)*D,y=Y0+P*a,x=colx[i]; for(int k=0;k<n;k++){double b=s[k].a*M_PI/180+t,dx=s[k].r*sin(b)-x,dy=s[k].r*cos(b)-y; if(dx*dx+dy*dy<R*R){q=0;break;}} if(u==0&&q)nd[i][a]|=1u<<c;} if(q)tc[i][a]|=1u<<c;
    if(a<NL-1){q=1;for(int u=0;u<=SUB&&q;u++){double t=c*D,y=Y0+P*(a+(double)u/SUB),x=colx[i]; for(int k=0;k<n;k++){double b=s[k].a*M_PI/180+t,dx=s[k].r*sin(b)-x,dy=s[k].r*cos(b)-y; if(dx*dx+dy*dy<R*R){q=0;break;}}} if(q)tf[i][a]|=1u<<c;}}
}
static signed char T[625][4]; static int mvset[625][8]; static int mvto[625][8]; // drag closure: set of moved fingers and target, -1 impossible
static int okc[625];
static void init(){for(int s=0;s<625;s++){int v=s;T[s][3]=v%5;v/=5;T[s][2]=v%5;v/=5;T[s][1]=v%5;T[s][0]=v/5; int*dummy;(void)dummy; int good=1;for(int e=0;e<3;e++){if(T[s][e+1]-T[s][e]>lim[e][0]||T[s][e]-T[s][e+1]>lim[e][1])good=0;} okc[s]=good;}
  for(int s=0;s<625;s++)for(int m=0;m<8;m++){int k=m/2,d=m%2?-1:1; int mv=1<<k; for(int p=0;p<4;p++)for(int e=0;e<3;e++){int L=mv>>e&1,Rr=mv>>(e+1)&1; int l=T[s][e]+(L?d:0),r=T[s][e+1]+(Rr?d:0); if(r-l>lim[e][0]){if(d>0)mv|=1<<e;else mv|=1<<(e+1);} if(l-r>lim[e][1]){if(d>0)mv|=1<<(e+1);else mv|=1<<e;}}
    int t=0,ok=1; for(int i=0;i<4;i++){int v=T[s][i]+((mv>>i&1)?d:0); if(v<0||v>4)ok=0; t=t*5+v;} mvset[s][m]=mv; mvto[s][m]=ok&&okc[s]?t:-1;}}
static int dist[625][NC]; static int q[625*NC]; static int par[625][NC],lab[625][NC];
static int reach,nexp;
static int fstep(int s,int m,int c){int t=mvto[s][m]; if(t<0)return -1; int d=m%2?-1:1,mv=mvset[s][m]; for(int i=0;i<4;i++)if(mv>>i&1){int lo=d>0?T[s][i]:T[t][i]; if(!(tf[i][lo]>>c&1))return -1;} return t;}
static int solve(int full){memset(dist,-1,sizeof dist);int n=0,h=0; for(int i=0;i<4;i++)if(!(nd[i][0]&1))return -1; q[n++]=0;dist[0][0]=0;par[0][0]=-1;int won=-1;
  while(h<n){int z=q[h++],s=z/NC,c=z%NC,dd=dist[s][c]+1; if(s==624){if(won<0)won=z; if(!full)break; }
    unsigned M=tc[0][T[s][0]]&tc[1][T[s][1]]&tc[2][T[s][2]]&tc[3][T[s][3]];
    for(int c2=c,k=0;k<NC&&(M>>c2&1);k++){c2=(c2+1)%NC; if(dist[s][c2]<0){dist[s][c2]=dd;par[s][c2]=z;lab[s][c2]=100;q[n++]=s*NC+c2;}}
    for(int c2=c,k=0;k<NC;k++){int e=(c2+NC-1)%NC; if(!(M>>e&1))break; c2=e; if(dist[s][c2]<0){dist[s][c2]=dd;par[s][c2]=z;lab[s][c2]=101;q[n++]=s*NC+c2;}}
    for(int m=0;m<8;m++){int t=s; while((t=fstep(t,m,c))>=0){ if(dist[t][c]<0){dist[t][c]=dd;par[t][c]=z;lab[t][c]=m;q[n++]=t*NC+c;}}}
  } reach=n; return won<0?-1:dist[won/NC][won%NC];}
static int TGT=99;
static int score(Stud*s,int n){tables(s,n,8.0);int a=solve(0);if(a<0)return -1;int m=a>TGT?2*TGT-a:a; tables(s,n,6.0);int b=solve(0); if(b!=a)m=(b<a?b:a)-2; return m;}
static double sep(Stud a,Stud b){double dx=a.r*cos(a.a*M_PI/180)-b.r*cos(b.a*M_PI/180),dy=a.r*sin(a.a*M_PI/180)-b.r*sin(b.a*M_PI/180);return dx*dx+dy*dy;}
int main(int argc,char**argv){int mode=atoi(argv[1]); rs^=(unsigned long long)atoi(argv[2])*7919*104729;int secs=atoi(argv[3]),nmax=atoi(argv[4]);TGT=atoi(argv[5]);int keep=atoi(argv[6]);
  for(int i=0;i<4;i++)colx[i]=(i-1.5)*PX; for(int k=0;k<5;k++)rnd();
  int L[6][3][2]={{{9,9},{9,9},{9,9}},{{1,1},{1,1},{1,1}},{{0,9},{0,9},{0,9}},{{1,9},{1,9},{1,9}},{{0,9},{9,9},{9,0}},{{2,2},{2,2},{2,2}}}; memcpy(lim,L[mode],sizeof lim); init();
  if(keep<0){ // evaluate stdin layouts
  }
  time_t t0=time(0);long ev=0;int gb=-1;
  while(time(0)-t0<secs){Stud s[16];int n=0,want=4+rnd()%(nmax-3);
    for(int tr=0;n<want&&tr<300;tr++){s[n].r=RMIN+(RMAX-RMIN)*sqrt(ur());s[n].a=ur()*360;int ok=1;for(int k=0;k<n;k++)if(sep(s[k],s[n])<121)ok=0;if(ok)n++;}
    int cur=score(s,n),stale=0;ev++;
    while(stale<1500&&time(0)-t0<secs){Stud u[16];memcpy(u,s,sizeof s);int m=n,op=rnd()%10;
      if(op<2&&m<nmax){u[m].r=RMIN+(RMAX-RMIN)*sqrt(ur());u[m].a=ur()*360;m++;}else if(op<4&&m>3){int k=rnd()%m;u[k]=u[--m];}else if(op<6){int k=rnd()%m;u[k].r=RMIN+(RMAX-RMIN)*sqrt(ur());u[k].a=ur()*360;}
      else{int k=rnd()%m;u[k].r+=(ur()-.5)*7;u[k].a+=(ur()-.5)*24;if(u[k].r<RMIN)u[k].r=RMIN;if(u[k].r>RMAX)u[k].r=RMAX;}
      int ok=1;for(int i=0;i<m&&ok;i++)for(int k=0;k<i;k++)if(sep(u[i],u[k])<121){ok=0;break;} if(!ok)continue;
      int v=score(u,m);ev++;int c0=cur; if(v>cur||(v==cur&&(m<=n||rnd()%8==0))){if(v>cur)stale=0;cur=v;memcpy(s,u,sizeof u);n=m; if(v>gb||(keep&&v>=keep&&v>c0)){if(v>gb)gb=v;printf("%d n=%d :",v,n);for(int k=0;k<n;k++)printf(" %.1f,%.1f",s[k].r,fmod(s[k].a+720,360));printf("\n");fflush(stdout);}} stale++;}
  }fprintf(stderr,"evals %ld\n",ev);}
