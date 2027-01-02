// hill climb on fine model. args: F G seed secs nmax target Rlo Rhi seedfile
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef struct{double r,a;}Stud; static int F,G,N,NC,SA,SB; static unsigned char *by; static double X[4]={-27,-9,9,27};
static unsigned long long rs=88172645463325252ULL; static unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs>>11;} static double ur(){return (rnd()%1000000)/1e6;}
static unsigned char T[4][20][240],P[4][20][240]; static int *q; static short*d; static long M; static int lastn;
static void tab(Stud*s,int n,double R){double D=12.0/G,S=9.0/F; static double sn[4][240*3+1][16]; 
 for(int i=0;i<4;i++)for(int l=0;l<N;l++)for(int c=0;c<NC;c++){T[i][l][c]=1;P[i][l][c]=l<N-1;}
 for(int k=0;k<n;k++)for(int c3=0;c3<NC*3;c3++){double b=(s[k].a+c3*D/3)*M_PI/180,x=s[k].r*sin(b),y=s[k].r*cos(b); int c=c3/3;
  for(int i=0;i<4;i++){double dx=fabs(x-X[i]);if(dx>=R)continue;double h=sqrt(R*R-dx*dx); // blocked y interval
   for(int l=0;l<N;l++){double yy=20+S*l; if(fabs(yy-y)<h){T[i][l][c]=0;if(c3%3==0)T[i][l][(c+NC-1)%NC]=0;}
     if(c3%3==0&&l<N-1&&yy+S>y-h&&yy<y+h)P[i][l][c]=0;}}}}
static int solve(){memset(d,-1,M*2);long h=0,e=0;for(int i=0;i<4;i++)if(!T[i][0][0]&&!T[i][0][NC-1])return -1;q[e++]=0;d[0]=0;by[0]=0;
#define ENC(v,c) ((((long)(v[0])*N+v[1])*N+v[2])*N+v[3])*NC+c
 while(h<e){long z=q[h++];int c=z%NC;long s=z/NC;int v[4];for(int i=3;i>=0;i--){v[i]=s%N;s/=N;} int dd=d[z]+1; if(v[0]==N-1&&v[1]==N-1&&v[2]==N-1&&v[3]==N-1){lastn=e;return d[z];}
  unsigned char*t0=T[0][v[0]],*t1=T[1][v[1]],*t2=T[2][v[2]],*t3=T[3][v[3]];long B=ENC(v,0);
  if(!by[z])for(int g=1;g>=-1;g-=2){int c2=c;for(int k=0;k<NC;k++){int w=g>0?c2:(c2+NC-1)%NC;if(!(t0[w]&t1[w]&t2[w]&t3[w]))break;c2=(c2+g+NC)%NC;long t=B+c2;if(d[t]<0){d[t]=dd;by[t]=1;q[e++]=t;}}}
  for(int k=0;k<4;k++)for(int g=1;g>=-1;g-=2){int b[4];memcpy(b,v,16);for(;;){int mv=1<<k;
    for(int i=k;i<3;i++){if(b[i]+g-b[i+1]>SB||b[i+1]-b[i]-g>SA)mv|=2<<i;else break;} for(int i=k;i>0;i--){if(b[i-1]-b[i]-g>SB||b[i]+g-b[i-1]>SA)mv|=1<<(i-1);else break;}
    int ok=1;for(int i=0;i<4&&ok;i++)if(mv>>i&1){int lo=g>0?b[i]:b[i]-1;if(lo<0||lo>=N-1||!P[i][lo][c])ok=0;}if(!ok)break;for(int i=0;i<4;i++)if(mv>>i&1)b[i]+=g;long t=ENC(b,c);if(d[t]<0){d[t]=dd;by[t]=0;q[e++]=t;}}}}
 return -1;}
static double sep(Stud a,Stud b){double dx=a.r*cos(a.a*M_PI/180)-b.r*cos(b.a*M_PI/180),dy=a.r*sin(a.a*M_PI/180)-b.r*sin(b.a*M_PI/180);return dx*dx+dy*dy;}
static double Rlo,Rhi;static int TG;static int sc(Stud*s,int n){tab(s,n,Rhi);int a=solve();if(a<0)return -1;int a1=a>TG?2*TG-a:a;if(Rlo>=Rhi)return 2*a1;tab(s,n,Rlo);int b=solve();int b1=b>TG?2*TG-b:b;return a1<b1?a1+a1+(a1==b1):2*b1;}
int main(int ac,char**av){F=atoi(av[1]);G=atoi(av[2]);rs^=(unsigned long long)atoi(av[3])*7919*104729;double secs=atoi(av[4]);int nmax=atoi(av[5]);TG=atoi(av[6]);Rlo=atof(av[7]);Rhi=atof(av[8]);N=4*F+1;NC=30*G;M=(long)N*N*N*N*NC;d=malloc(2*M);by=malloc(M);SA=atoi(getenv("SA"));SB=atoi(getenv("SB"));q=malloc(4*M);for(int i=0;i<9;i++)rnd();
 static Stud S[400][16];int sn[400],ns=0;if(ac>9){FILE*f=fopen(av[9],"r");char L[999];while(fgets(L,999,f)&&ns<400){char*p=strchr(L,':');if(!p)continue;p++;int n=0,u;double r,a;while(sscanf(p," %lf,%lf%n",&r,&a,&u)==2&&n<16){S[ns][n].r=r;S[ns][n++].a=a;p+=u;}if(n<=nmax)sn[ns++]=n;}fclose(f);}
 double sp=2*4+3; sp*=sp; time_t t0=time(0);int gb=-1;long ev=0;
 while(time(0)-t0<secs){Stud s[16];int n=0;if(ns&&rnd()%4){int k=rnd()%ns;n=sn[k];memcpy(s,S[k],sizeof s);}else{int w=4+rnd()%(nmax-3);for(int t=0;n<w&&t<300;t++){s[n].r=21+25*sqrt(ur());s[n].a=ur()*360;int ok=1;for(int k=0;k<n;k++)if(sep(s[k],s[n])<sp)ok=0;if(ok)n++;}}
  int cur=sc(s,n),st=0;ev++;while(st<250&&time(0)-t0<secs){Stud u[16];memcpy(u,s,sizeof s);int m=n,op=rnd()%10;if(op<2&&m<nmax){u[m].r=21+25*sqrt(ur());u[m++].a=ur()*360;}else if(op<3&&m>3){int k=rnd()%m;u[k]=u[--m];}else if(op<5){int k=rnd()%m;u[k].r=21+25*sqrt(ur());u[k].a=ur()*360;}else{int k=rnd()%m;u[k].r+=(ur()-.5)*6;u[k].a+=(ur()-.5)*20;if(u[k].r<21)u[k].r=21;if(u[k].r>46)u[k].r=46;}
   int ok=1;for(int i=0;i<m&&ok;i++)for(int k=0;k<i;k++)if(sep(u[i],u[k])<sp){ok=0;break;}if(!ok)continue;int v=sc(u,m);ev++;st++;if(v>cur||(v==cur&&m<=n)){if(v>cur)st=0;cur=v;memcpy(s,u,sizeof u);n=m;if(v>gb){gb=v;printf("%d n=%d pos=%d :",v,n,lastn);for(int k=0;k<n;k++)printf(" %.1f,%.1f",s[k].r,fmod(s[k].a+720,360));printf("\n");fflush(stdout);}}}}
 fprintf(stderr,"evals %ld\n",ev);}
