// Bone Grip with half-way stops: tip steps of 9/F mm, cuff steps of 12/G degrees. args: F G Rsum r a r a ... ; prints fewest strokes, positions seen
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static int F,G,N,NC; static double R; static double r[16],a[16]; static int n; static double X[4]={-27,-9,9,27};
static int fr(int i,double y,double c){for(int k=0;k<n;k++){double b=(a[k]+c)*M_PI/180,dx=r[k]*sin(b)-X[i],dy=r[k]*cos(b)-y;if(dx*dx+dy*dy<R*R)return 0;}return 1;}
static char *T[4],*P[4];
int main(int ac,char**av){F=atoi(av[1]);G=atoi(av[2]);R=atof(av[3]);for(int k=4;k+1<ac;k+=2){r[n]=atof(av[k]);a[n++]=atof(av[k+1]);}
 N=4*F+1;NC=30*G;double D=12.0/G,S=9.0/F;
 for(int i=0;i<4;i++){T[i]=calloc(N*NC,1);P[i]=calloc(N*NC,1);for(int l=0;l<N;l++)for(int c=0;c<NC;c++){int t=1,p=1;for(int u=0;u<=6;u++){t&=fr(i,20+S*l,(c+u/6.0)*D);if(l<N-1)p&=fr(i,20+S*(l+u/6.0),c*D);}T[i][l*NC+c]=t;P[i][l*NC+c]=p&&l<N-1;}}
 long M=(long)N*N*N*N*NC;short*d=malloc(M*2);memset(d,-1,M*2);int*q=malloc(4L*M);long h=0,e=0;q[e++]=0;d[0]=0;
#define ENC(v,c) ((((long)(v[0])*N+v[1])*N+v[2])*N+v[3])*NC+c
 while(h<e){long z=q[h++];int c=z%NC;long s=z/NC;int v[4];for(int i=3;i>=0;i--){v[i]=s%N;s/=N;} int dd=d[z]+1; if(v[0]==N-1&&v[1]==N-1&&v[2]==N-1&&v[3]==N-1){printf("%d %ld\n",d[z],e);return 0;}
  for(int g=1;g>=-1;g-=2){int c2=c;for(int k=0;k<NC;k++){int w=g>0?c2:(c2+NC-1)%NC;int ok=1;for(int i=0;i<4;i++)ok&=T[i][v[i]*NC+w];if(!ok)break;c2=(c2+g+NC)%NC;long t=ENC(v,c2);if(d[t]<0){d[t]=dd;q[e++]=t;}}}
  for(int k=0;k<4;k++)for(int g=1;g>=-1;g-=2){int b[4];memcpy(b,v,16);for(;;){int mv=1<<k;for(int p=0;p<3;p++)for(int i=0;i<3;i++){int l=b[i]+g*(mv>>i&1),m=b[i+1]+g*(mv>>(i+1)&1);if(abs(l-m)>F)mv|=3<<i;}
    int ok=1;for(int i=0;i<4;i++)if(mv>>i&1){int lo=g>0?b[i]:b[i]-1;if(lo<0||lo>=N-1||!P[i][lo*NC+c])ok=0;}if(!ok)break;for(int i=0;i<4;i++)if(mv>>i&1)b[i]+=g;long t=ENC(b,c);if(d[t]<0){d[t]=dd;q[e++]=t;}}}}
 printf("-1 %ld\n",e);}
