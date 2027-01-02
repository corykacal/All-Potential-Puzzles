// prime field: states (x,y,z) traces of (b0,b1,b0b1) in SL2; work with b0=x,b1=y in quaternion-like algebra basis 1,A,B,AB
// find periodic orbits with N(8) (up to sign) at every state; report N(30), and order of D(12)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; static int p;
typedef struct {int c[4];} E;
static int X,Y,Z;
static inline int md(ll a){ a%=p; return a<0?a+p:a; }
static E mulE(E u,E v){ // u*v with A,B algebra
  // w = L_u v ; L_A, L_B
  ll x=X,y=Y,z=Z; E r; 
  // LA*v
  ll a0=-v.c[1], a1=v.c[0]+x*v.c[1], a2=-v.c[3], a3=v.c[2]+x*v.c[3]; a0=md(a0);a1=md(a1);a2=md(a2);a3=md(a3);
  // LB*v: B*1=B; B*A=(z-xy)+yA+xB-AB ; B*B=yB-1; B*AB=A-x+zB
  ll b0=(z-x*y%p)*v.c[1]-v.c[2]-x*v.c[3], b1=y*v.c[1]+v.c[3], b2=v.c[0]+x*v.c[1]+y*v.c[2]+z*v.c[3], b3=-v.c[1];
  b0=md(b0);b1=md(b1);b2=md(b2);b3=md(b3);
  // LAB v = LA*(LB v)
  ll c0=-b1,c1=b0+x*b1,c2=-b3,c3=b2+x*b3; c0=md(c0);c1=md(c1);c2=md(c2);c3=md(c3);
  r.c[0]=md(u.c[0]*(ll)v.c[0]+u.c[1]*a0+u.c[2]*b0+u.c[3]*c0);
  r.c[1]=md(u.c[0]*(ll)v.c[1]+u.c[1]*a1+u.c[2]*b1+u.c[3]*c1);
  r.c[2]=md(u.c[0]*(ll)v.c[2]+u.c[1]*a2+u.c[2]*b2+u.c[3]*c2);
  r.c[3]=md(u.c[0]*(ll)v.c[3]+u.c[1]*a3+u.c[2]*b3+u.c[3]*c3);
  return r; }
static int tr(E u){ return md(2LL*u.c[0]+(ll)X*u.c[1]+(ll)Y*u.c[2]+(ll)Z*u.c[3]); }
static E bar(E u){ int t=tr(u); E r; r.c[0]=md((ll)t-u.c[0]); for(int i=1;i<4;i++) r.c[i]=md(-(ll)u.c[i]); return r; }
static E pw(E u,int n){ E r={{1,0,0,0}}; while(n){ if(n&1) r=mulE(r,u); u=mulE(u,u); n>>=1; } return r; }
static int scal(E u){ return u.c[1]==0&&u.c[2]==0&&u.c[3]==0; }
static int Nt(int x,int y,int z,int t,int *ord){ X=x;Y=y;Z=z; E a={{0,1,0,0}},b={{0,0,1,0}}; E A=a; E pr={{1,0,0,0}};
  for(int i=1;i<t;i++){ pr=mulE(pr,b); E c=mulE(bar(b),mulE(a,a)); a=b;b=c; }
  E m=mulE(pr,bar(pw(A,t-1))); 
  if(ord){ E r=m; int n=1; while(!scal(r)){ r=mulE(r,m); n++; if(n>4*p+10) break;} *ord=n; }
  return scal(m); }
static inline void step(int *x,int *y,int *z){ ll a=*x,b=*y,c=*z; ll nx=b; ll ny=a*md(a*b-c)-b; ll nz=a*a-2; *x=md(nx);*y=md(ny);*z=md(nz);} 
int main(int argc,char**argv){ int lo=atoi(argv[1]),hi=atoi(argv[2]);
 for(p=lo;p<=hi;p++){ int pr=p>2; for(int d=2;d*d<=p;d++) if(p%d==0) pr=0; if(!pr) continue;
  ll n8=0,ncyc=0,n30=0; 
  for(int x=0;x<p;x++)for(int y=0;y<p;y++)for(int z=0;z<p;z++){
    int disc=md((ll)x*x+(ll)y*y+(ll)z*z-(ll)x*y%p*z-4); if(!disc) continue;
    if(!Nt(x,y,z,8,0)) continue; n8++;
    int a=x,b=y,c=z; int ok=1,ok30=1; ll per=0; 
    do{ if(!Nt(a,b,c,8,0)){ok=0;break;} if(ok30&&!Nt(a,b,c,30,0)) ok30=0; step(&a,&b,&c); per++; if(per>(ll)p*p*p+5){ok=0;break;} }while(a!=x||b!=y||c!=z);
    if(ok){ ncyc++; if(ok30)n30++; if(ncyc<=3||ok30){ int o12; Nt(x,y,z,12,&o12); printf("   p=%d tr=(%d,%d,%d) period %lld ok30=%d ord D12=%d\n",p,x,y,z,per,ok30,o12);} }
  }
  printf("p=%d: N8 states %lld, in closed cycles %lld, with N30 %lld\n",p,n8,ncyc,n30); fflush(stdout);
 }}
