// rotors (curled arms) on fixed posts + one ship whose masts slide along x. Rooms = rotation-connected classes at each ship place.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define N 3
typedef unsigned char u8;
static int T,D; // angles, ship stations
static float dstep,rm,clr;
static int nd[N]; static float X[N][256],Y[N][256],R[N][256],P[N][2];
static int nm; static float M[8]; static int ns; static float S[16][3];
static u8 *A[N],*B[3]; // A[i][d*T+t]; B[pair][t1*T+t2]
static int par[1<<22];
static int find(int a){while(par[a]!=a){par[a]=par[par[a]];a=par[a];}return a;}
static float CX[N][256][256],CY[N][256][256]; static float ext[N];
// out: room id per (d,cell); returns number of rooms; roomd[]; edges list
int rooms(int T_,int D_,float d0,float ds,float rm_,float clr_,const int*nd_,const float*disc,const float*piv,int nm_,const float*ma,int ns_,const float*st,
   int maxrooms,int*roomd,int*roomsize,int*roomcell,int maxe,int*ea,int*eb,int*ne,int *out){
  T=T_;D=D_;int T3=T*T*T; if(T3>(1<<22))return -1;
  const float*q=disc; for(int i=0;i<N;i++){nd[i]=nd_[i];ext[i]=0;P[i][0]=piv[2*i];P[i][1]=piv[2*i+1];for(int k=0;k<nd[i];k++){X[i][k]=*q++;Y[i][k]=*q++;R[i][k]=*q++;float e=hypotf(X[i][k],Y[i][k])+R[i][k];if(e>ext[i])ext[i]=e;}}
  for(int i=0;i<N;i++){A[i]=malloc(D*T);for(int t=0;t<T;t++){float c=cosf(2*M_PI*t/T),s=sinf(2*M_PI*t/T);
     for(int k=0;k<nd[i];k++){CX[i][t][k]=P[i][0]+c*X[i][k]-s*Y[i][k];CY[i][t][k]=P[i][1]+s*X[i][k]+c*Y[i][k];}
     int ok=1; for(int j=0;j<ns_&&ok;j++){ if(st[4*j+3]==i) continue; for(int k=0;k<nd[i];k++){float dx=CX[i][t][k]-st[4*j],dy=CY[i][t][k]-st[4*j+1],r=R[i][k]+st[4*j+2]+clr_; if(dx*dx+dy*dy<r*r){ok=0;break;}}}
     for(int d=0;d<D;d++){int o=ok; for(int m=0;m<nm_&&o;m++){float mx=ma[m]+d0+d*ds; for(int k=0;k<nd[i];k++){float dx=CX[i][t][k]-mx,dy=CY[i][t][k],r=R[i][k]+rm_+clr_; if(dx*dx+dy*dy<r*r){o=0;break;}}} A[i][d*T+t]=o;}}}
  int pi[3][2]={{0,1},{0,2},{1,2}};
  for(int p=0;p<3;p++){int i=pi[p][0],j=pi[p][1];B[p]=malloc(T*T);float pd=hypotf(P[i][0]-P[j][0],P[i][1]-P[j][1]);
    for(int a=0;a<T;a++)for(int b=0;b<T;b++){int o=1; if(pd<ext[i]+ext[j]+clr_) for(int k=0;k<nd[i]&&o;k++){float x=CX[i][a][k],y=CY[i][a][k],r=R[i][k]+clr_;int hit=0;for(int l=0;l<nd[j];l++){float dx=x-CX[j][b][l],dy=y-CY[j][b][l],rr=r+R[j][l];hit|=dx*dx+dy*dy<rr*rr;}if(hit)o=0;} B[p][a*T+b]=o;}}
  int nr=0,E=0; int*prev=malloc(4*(size_t)T3),*cur=malloc(4*(size_t)T3); int rc=0;
  for(int d=0;d<D;d++){
    for(int a=0,c=0;a<T;a++)for(int b=0;b<T;b++){int o=A[0][d*T+a]&&A[1][d*T+b]&&B[0][a*T+b];for(int e=0;e<T;e++,c++)par[c]=(o&&A[2][d*T+e]&&B[1][a*T+e]&&B[2][b*T+e])?c:-1;}
    for(int a=0,c=0;a<T;a++)for(int b=0;b<T;b++)for(int e=0;e<T;e++,c++)if(par[c]>=0){
      int n1=((a+1)%T)*T*T+b*T+e,n2=a*T*T+((b+1)%T)*T+e,n3=a*T*T+b*T+(e+1)%T;
      if(par[n1]>=0){int x=find(c),y=find(n1);if(x!=y)par[x]=y;} if(par[n2]>=0){int x=find(c),y=find(n2);if(x!=y)par[x]=y;} if(par[n3]>=0){int x=find(c),y=find(n3);if(x!=y)par[x]=y;}}
    for(int c=0;c<T3;c++)cur[c]=-1;
    int first=nr;
    for(int c=0;c<T3;c++)if(par[c]>=0){int r=find(c);if(cur[r]<0){ if(nr>=maxrooms){rc=-2;goto end;} roomd[nr]=d;roomsize[nr]=0;roomcell[nr]=c;cur[r]=nr++; } cur[c]=cur[r]; roomsize[cur[r]]++;}
    if(d>0){ int le=E; // edges prev-cur
      static int lastb[1<<20]; for(int c=0;c<T3;c++)if(cur[c]>=0&&prev[c]>=0){int a=prev[c],b=cur[c]; int dup=0; for(int k=E-1;k>=le;k--)if(ea[k]==a&&eb[k]==b){dup=1;break;} if(!dup){if(E>=maxe){rc=-3;goto end;}ea[E]=a;eb[E]=b;E++;}}}
    if(out)memcpy(out+(size_t)d*T3,cur,4*(size_t)T3);
    int*t=prev;prev=cur;cur=t;
  }
  rc=nr; end: *ne=E; for(int i=0;i<N;i++)free(A[i]); for(int p=0;p<3;p++)free(B[p]); free(prev);free(cur); return rc;
}
