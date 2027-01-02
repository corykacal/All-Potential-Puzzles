// bitset sweeps: least ship strokes from the open sea to every setting, arms turning freely. N arms, T=128 angles.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned char u8; typedef unsigned __int128 W;
#define T 128
static inline W rl(W x,int k){return (x<<k)|(x>>(128-k));} static inline W rr(W x,int k){return (x>>k)|(x<<(128-k));}
static inline W fill(W s,W m){ if(!s)return 0; W a=s,p=m; for(int k=1;k<128;k<<=1){a|=p&rl(a,k);p&=rl(p,k);} W b=s;p=m; for(int k=1;k<128;k<<=1){b|=p&rr(b,k);p&=rr(p,k);} return a|b;}
static float CX[4][T][160],CY[4][T][160];
static void spin(int i,float px,float py,int n,const float*q){for(int t=0;t<T;t++){float c=cosf(2*M_PI*t/T),s=sinf(2*M_PI*t/T);for(int k=0;k<n;k++){CX[i][t][k]=px+c*q[3*k]-s*q[3*k+1];CY[i][t][k]=py+s*q[3*k]+c*q[3*k+1];}}}
void ship_table(float px,float py,int n,const float*q,int D,float d0,float ds,float rm,float clr,int nm,const float*ma,int ns,const float*st,u8*A){
  spin(0,px,py,n,q);
  for(int t=0;t<T;t++){int ok=1;for(int j=0;j<ns&&ok;j++){int h=0;for(int k=0;k<n;k++){float dx=CX[0][t][k]-st[3*j],dy=CY[0][t][k]-st[3*j+1],r=q[3*k+2]+st[3*j+2]+clr;h|=dx*dx+dy*dy<r*r;}if(h)ok=0;}
    for(int d=0;d<D;d++){int o=ok;for(int m=0;m<nm&&o;m++){float mx=ma[m]+d0+d*ds;int h=0;for(int k=0;k<n;k++){float dx=CX[0][t][k]-mx,dy=CY[0][t][k],r=q[3*k+2]+rm+clr;h|=dx*dx+dy*dy<r*r;}if(h)o=0;}A[d*T+t]=o;}}}
void pair_table(const float*pi,int n,const float*q,const float*pj,int m,const float*u,float clr,u8*B){
  spin(0,pi[0],pi[1],n,q);spin(1,pj[0],pj[1],m,u);float e1=0,e2=0;for(int k=0;k<n;k++){float e=hypotf(q[3*k],q[3*k+1])+q[3*k+2];if(e>e1)e1=e;}for(int k=0;k<m;k++){float e=hypotf(u[3*k],u[3*k+1])+u[3*k+2];if(e>e2)e2=e;}
  float pd=hypotf(pi[0]-pj[0],pi[1]-pj[1]); memset(B,1,T*T); if(pd>e1+e2+clr)return; float ur[160];for(int l=0;l<m;l++)ur[l]=u[3*l+2];
  for(int a=0;a<T;a++)for(int k=0;k<n;k++){float x=CX[0][a][k],y=CY[0][a][k],r=q[3*k+2]+clr; float dp=hypotf(x-pj[0],y-pj[1]); if(dp>e2+r)continue;
    for(int b=0;b<T;b++)if(B[a*T+b]){int h=0;for(int l=0;l<m;l++){float dx=x-CX[1][b][l],dy=y-CY[1][b][l],z=r+ur[l];h|=dx*dx+dy*dy<z*z;}if(h)B[a*T+b]=0;}}}
// N=3: A0,A1,A2 each D*T ; B01,B02,B12. depth[d*T3] optional. returns number of strokes layers; newcount[k]
static int flood(W*s,const W*m){ // s subset m, close under arm turns; returns 1 if changed
  int any=0,ch=1; for(int a=0;a<T*T;a++)if(s[a]){W f=fill(s[a],m[a]);if(f!=s[a]){s[a]=f;any=1;}}
  while(ch){ch=0;
    for(int dir=0;dir<2;dir++)for(int aa=0;aa<2*T;aa++){int a=dir?(2*T-1-aa)%T:aa%T;int an=dir?(a+1)%T:(a+T-1)%T;
      for(int b=0;b<T;b++){int i=a*T+b;W v=(s[an*T+b])&m[i]&~s[i];if(v){s[i]=fill(s[i]|v,m[i]);ch=1;}}}
    for(int a=0;a<T;a++)for(int dir=0;dir<2;dir++)for(int bb=0;bb<2*T;bb++){int b=dir?(2*T-1-bb)%T:bb%T;int bn=dir?(b+1)%T:(b+T-1)%T;int i=a*T+b;W v=s[a*T+bn]&m[i]&~s[i];if(v){s[i]=fill(s[i]|v,m[i]);ch=1;}}
    any|=ch;}
  return any;}
int layers(int D,const u8*A0,const u8*A1,const u8*A2,const u8*B01,const u8*B02,const u8*B12,int maxk,int minpop,long*count,int*first,u8*depth){
  size_t n=(size_t)T*T; W*L=aligned_alloc(64,D*n*16),*S=aligned_alloc(64,D*n*16); W*b02=malloc(T*16),*b12=malloc(T*16);memset(S,0,D*n*16);
  for(int a=0;a<T;a++){W x=0,y=0;for(int e=0;e<T;e++){x|=(W)B02[a*T+e]<<e;y|=(W)B12[a*T+e]<<e;}b02[a]=x;b12[a]=y;}
  for(int d=0;d<D;d++){W z=0;for(int e=0;e<T;e++)z|=(W)A2[d*T+e]<<e;for(int a=0;a<T;a++)for(int b=0;b<T;b++)L[d*n+a*T+b]=(A0[d*T+a]&&A1[d*T+b]&&B01[a*T+b])?z&b02[a]&b12[b]:0;}
  if(depth)memset(depth,0,D*n*T);
  memcpy(S+(D-1)*n,L+(D-1)*n,n*16); // all settings with the ship out
  int K=0; W*O=aligned_alloc(64,D*n*16); memset(O,0,D*n*16); 
  u8*dirty=malloc(D);
  for(int k=1;k<=maxk;k++){ int ch=0;
    if(k&1){for(int d=D-2;d>=0;d--){int c=0;W*s=S+d*n,*u=S+(d+1)*n,*m=L+d*n;for(size_t i=0;i<n;i++){W v=u[i]&m[i]&~s[i];if(v){s[i]|=v;c=1;}}if(c){flood(s,m);ch=1;}}}
    else for(int d=1;d<D;d++){int c=0;W*s=S+d*n,*u=S+(d-1)*n,*m=L+d*n;for(size_t i=0;i<n;i++){W v=u[i]&m[i]&~s[i];if(v){s[i]|=v;c=1;}}if(c){flood(s,m);ch=1;}}
    if(!ch)break;
    long pc=0;int f=-1;for(int d=0;d<D;d++)for(size_t i=0;i<n;i++){W v=S[d*n+i]&~O[d*n+i];if(v){pc+=__builtin_popcountll((unsigned long long)v)+__builtin_popcountll((unsigned long long)(v>>64));if(f<0)f=d;if(depth)for(int e=0;e<T;e++)if((v>>e)&1)depth[(d*n+i)*T+e]=k;}}
    memcpy(O,S,D*n*16);count[k]=pc;first[k]=f;if(pc>=minpop)K=k;}
  free(L);free(S);free(O);free(b02);free(b12);free(dirty);return K;}

// hands: one move = the ship together with one arm, the other two at rest. 
static long flo(W*S,const W*L,int D,int ax){ size_t n=T*T; long ch=0;
  if(ax==2){ for(int c=1;c;){c=0; for(int dir=0;dir<2;dir++)for(int dd=0;dd<D;dd++){int d=dir?D-1-dd:dd;int p=dir?d+1:d-1;for(size_t i=0;i<n;i++){size_t x=d*n+i;W v=S[x];if(p>=0&&p<D)v|=S[p*n+i]&L[x];if(v){v=fill(v,L[x]);if(v!=S[x]){S[x]=v;c=1;ch=1;}}}}} return ch;}
  int st=ax==0?T:1,ot=ax==0?1:T;
  for(int o=0;o<T;o++)for(int c=1;c;){c=0; for(int dir=0;dir<2;dir++)for(int dd=0;dd<D;dd++){int d=dir?D-1-dd:dd;int p=dir?d+1:d-1;W*s=S+d*n+o*ot;const W*m=L+d*n+o*ot;
      if(p>=0&&p<D){W*u=S+p*n+o*ot;for(int a=0;a<T;a++){W v=u[a*st]&m[a*st]&~s[a*st];if(v){s[a*st]|=v;c=1;}}}
      for(int aa=0;aa<2*T;aa++){int a=aa%T,an=(a+T-1)%T;W v=s[an*st]&m[a*st]&~s[a*st];if(v){s[a*st]|=v;c=1;}}
      for(int aa=2*T-1;aa>=0;aa--){int a=aa%T,an=(a+1)%T;W v=s[an*st]&m[a*st]&~s[a*st];if(v){s[a*st]|=v;c=1;}}}
      ch|=c;}
  return ch;}
int hands(int D,const u8*A0,const u8*A1,const u8*A2,const u8*B01,const u8*B02,const u8*B12,int maxk,int minpop,long*count,int*first,u8*depth){
  size_t n=(size_t)T*T,Z=D*n; W*L=aligned_alloc(64,Z*16),*S=aligned_alloc(64,Z*16),*Q=aligned_alloc(64,Z*16),*O=aligned_alloc(64,Z*16); W b02[T],b12[T];memset(S,0,Z*16);
  for(int a=0;a<T;a++){W x=0,y=0;for(int e=0;e<T;e++){x|=(W)B02[a*T+e]<<e;y|=(W)B12[a*T+e]<<e;}b02[a]=x;b12[a]=y;}
  for(int d=0;d<D;d++){W z=0;for(int e=0;e<T;e++)z|=(W)A2[d*T+e]<<e;for(int a=0;a<T;a++)for(int b=0;b<T;b++)L[d*n+a*T+b]=(A0[d*T+a]&&A1[d*T+b]&&B01[a*T+b])?z&b02[a]&b12[b]:0;}
  memcpy(S+(D-1)*n,L+(D-1)*n,n*16); int K=0; if(depth)memset(depth,0,Z*T);
  for(int k=1;k<=maxk;k++){ memcpy(O,S,Z*16); W*N_=aligned_alloc(64,Z*16); memcpy(N_,S,Z*16);
    for(int ax=0;ax<3;ax++){memcpy(Q,O,Z*16);flo(Q,L,D,ax);for(size_t i=0;i<Z;i++)N_[i]|=Q[i];}
    long pc=0;int f=-1;for(size_t x=0;x<Z;x++){W v=N_[x]&~O[x];if(v){pc+=__builtin_popcountll((unsigned long long)v)+__builtin_popcountll((unsigned long long)(v>>64));if(f<0)f=x/n;if(depth)for(int e=0;e<T;e++)if((v>>e)&1)depth[x*T+e]=k;}}
    memcpy(S,N_,Z*16);free(N_);count[k]=pc;first[k]=f;if(!pc)break;if(pc>=minpop)K=k;}
  free(L);free(S);free(Q);free(O);return K;}
static inline W fill1(W s,W m,int dir){W a=s,p=m;if(dir)for(int k=1;k<(int)(8*sizeof(W));k<<=1){a|=p&rl(a,k);p&=rl(p,k);}else for(int k=1;k<(int)(8*sizeof(W));k<<=1){a|=p&rr(a,k);p&=rr(p,k);}return a;}
static void cone(W*S,const W*L,int D,int sg){ size_t n=T*T;int sd=sg&1,sa=sg>>1&1,sb=sg>>2&1,se=sg>>3&1;
  for(int dd=0;dd<D;dd++){int d=sd?dd:D-1-dd,p=sd?d-1:d+1;W*s=S+d*n;const W*m=L+d*n;int any=0;
    if(p>=0&&p<D){W*u=S+p*n;for(size_t i=0;i<n;i++)s[i]|=u[i]&m[i];}
    for(size_t i=0;i<n;i++)if(s[i]){any=1;s[i]=fill1(s[i],m[i],se);}
    for(int c=any;c;){c=0;
      for(int aa=0;aa<2*T;aa++){int a=sa?aa%T:(2*T-1-aa)%T,an=sa?(a+T-1)%T:(a+1)%T;for(int b=0;b<T;b++){int i=a*T+b;W v=s[an*T+b]&m[i]&~s[i];if(v){s[i]=fill1(s[i]|v,m[i],se);c=1;}}}
      if(c||any)for(int a=0;a<T;a++)for(int bb=0;bb<2*T;bb++){int b=sb?bb%T:(2*T-1-bb)%T,bn=sb?(b+T-1)%T:(b+1)%T;int i=a*T+b;W v=s[a*T+bn]&m[i]&~s[i];if(v){s[i]=fill1(s[i]|v,m[i],se);c=1;}} any=0;}}}
// phases: least number of stretches in which no part turns back. Arms and ship may all move at once.
int phases(int D,const u8*A0,const u8*A1,const u8*A2,const u8*B01,const u8*B02,const u8*B12,int maxk,int minpop,long*count,int*first,u8*depth){
  size_t n=(size_t)T*T,Z=D*n; W*L=aligned_alloc(64,Z*16),*S=aligned_alloc(64,Z*16),*Q=aligned_alloc(64,Z*16),*N_=aligned_alloc(64,Z*16); W b02[T],b12[T];memset(S,0,Z*sizeof(W));
  for(int a=0;a<T;a++){W x=0,y=0;for(int e=0;e<T;e++){x|=(W)B02[a*T+e]<<e;y|=(W)B12[a*T+e]<<e;}b02[a]=x;b12[a]=y;}
  for(int d=0;d<D;d++){W z=0;for(int e=0;e<T;e++)z|=(W)A2[d*T+e]<<e;for(int a=0;a<T;a++)for(int b=0;b<T;b++)L[d*n+a*T+b]=(A0[d*T+a]&&A1[d*T+b]&&B01[a*T+b])?z&b02[a]&b12[b]:0;}
  memcpy(S+(D-1)*n,L+(D-1)*n,n*sizeof(W)); int K=0; if(depth)memset(depth,0,Z*T);
  for(int k=1;k<=maxk;k++){memcpy(N_,S,Z*sizeof(W));
    for(int sg=0;sg<16;sg++){ if(k==1&&(sg&1))continue; memcpy(Q,S,Z*sizeof(W));cone(Q,L,D,sg);for(size_t i=0;i<Z;i++)N_[i]|=Q[i];}
    long pc=0;int f=-1;for(size_t x=0;x<Z;x++){W v=N_[x]&~S[x];if(v){for(int w=0;w<(int)sizeof(W)*8;w+=32)pc+=__builtin_popcount((unsigned)(v>>w));if(f<0)f=x/n;if(depth)for(int e=0;e<T;e++)if((v>>e)&1)depth[x*T+e]=k;}}
    W*t=S;S=N_;N_=t;count[k]=pc;first[k]=f;if(!pc)break;if(pc>=minpop)K=k;}
  free(L);free(S);free(Q);free(N_);return K;}
