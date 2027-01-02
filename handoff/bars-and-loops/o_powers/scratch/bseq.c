// b-sequence search in S_N: b_{i+2} = b_{i+1}^{-1} b_i^2, require b_i^{t-1} = b_{i+1}...b_{i+t-1} for t = 8, 30
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <immintrin.h>
typedef __m128i P;
static int N;
static inline P mul(P a, P b){ // (a*b)(i) = a(b(i))
  return _mm_shuffle_epi8(a,b);
}
static inline P inv(P a){
  unsigned char x[16],y[16]; _mm_storeu_si128((P*)x,a);
  for(int i=0;i<16;i++) y[x[i]]=i;
  return _mm_loadu_si128((P*)y);
}
static inline int eq(P a,P b){ return _mm_movemask_epi8(_mm_cmpeq_epi8(a,b))==0xffff; }
static P ID;
static P pw(P a,int n){ P r=ID; while(n){ if(n&1) r=mul(r,a); a=mul(a,a); n>>=1;} return r; }
static long cnt_nc,cnt8,cnt8cyc,cnt8_30,cntall;
static void show(P a){ unsigned char x[16]; _mm_storeu_si128((P*)x,a); for(int i=0;i<N;i++) printf("%d%s",x[i],i+1<N?",":""); }
// check W_8 for state
static inline P next(P b0,P b1){ return mul(inv(b1),mul(b0,b0)); }
static int W(P b0,P b1,int t){ // b0^(t-1) == b1...b_{t-1}
  P a=b0,b=b1; P pr=ID; 
  for(int i=1;i<t;i++){ pr=mul(pr,b); P c=next(a,b); a=b;b=c; }
  return eq(pr,pw(b0,t-1));
}
static int order(P a){ P x=a; int n=1; while(!eq(x,ID)){x=mul(x,a);n++;} return n; }
static void test(P b0,P b0sq,P b0p7,P b1){
  // quick W8: b1^3 b3^2 b5^2 = b0^7
  P b1i=inv(b1);
  P b2=mul(b1i,b0sq);
  P b1s=mul(b1,b1);
  P b3=mul(inv(b2),b1s);
  P b4=mul(inv(b3),mul(b2,b2));
  P b3s=mul(b3,b3);
  P b5=mul(inv(b4),b3s);
  P w=mul(mul(mul(b1s,b1),b3s),mul(b5,b5));
  if(!eq(w,b0p7)) return;
  if(eq(mul(b0,b1),mul(b1,b0))) return;
  cnt8++;
  P a=b0,b=b1; long per=0; int ok30=1, ok=1;
  do{ 
    if(!W(a,b,8)){ok=0;break;}
    if(ok30 && !W(a,b,30)) ok30=0;
    P c=next(a,b); a=b;b=c; per++;
    if(per>10000000){ok=0;break;}
  }while(!(eq(a,b0)&&eq(b,b1)));
  if(!ok) return;
  cnt8cyc++;
  if(cnt8cyc<=40||ok30){ printf("  N=%d period %ld ok30=%d orders b0=%d b1=%d b0=",N,per,ok30,order(b0),order(b1)); show(b0); printf(" b1="); show(b1);printf("\n"); fflush(stdout);}
  if(ok30) cnt8_30++;
}
static void run(int *parts,int np){
  unsigned char x[16]; for(int i=0;i<16;i++)x[i]=i;
  int p=0; for(int i=0;i<np;i++){ for(int j=0;j<parts[i];j++) x[p+j]=p+(j+1)%parts[i]; p+=parts[i]; }
  P b0=_mm_loadu_si128((P*)x);
  P b0sq=mul(b0,b0), b0p7=pw(b0,7);
  // all permutations by Heap's algorithm
  unsigned char a[16]; for(int i=0;i<16;i++)a[i]=i; int c[16]={0};
  test(b0,b0sq,b0p7,_mm_loadu_si128((P*)a));
  int i=0;
  while(i<N){ if(c[i]<i){ int s=(i&1)?c[i]:0; unsigned char t=a[s];a[s]=a[i];a[i]=t; cntall++; test(b0,b0sq,b0p7,_mm_loadu_si128((P*)a)); c[i]++; i=0;} else {c[i]=0;i++;} }
}
static void part(int n,int k,int *parts,int np){
  if(!n){ 
    run(parts,np); return; }
  for(int i=k;i<=n;i++){ parts[np]=i; part(n-i,i,parts,np+1);} }
int main(int argc,char**argv){
  unsigned char x[16]; for(int i=0;i<16;i++)x[i]=i; ID=_mm_loadu_si128((P*)x);
  int lo=atoi(argv[1]),hi=atoi(argv[2]);
  for(N=lo;N<=hi;N++){ cnt8=cnt8cyc=cnt8_30=0; int parts[16]; part(N,1,parts,0);
    printf("N=%d: noncommuting with W8 at state0: %ld, closed under shift: %ld, with W30: %ld\n",N,cnt8,cnt8cyc,cnt8_30); fflush(stdout);}
}
