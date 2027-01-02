// For each prime p and all traces (x,z): is Q8 (all 8 elements) read at even addresses? prints p,x,z,orders,T
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct{int a,b,c,d;}M;
static int p; static int inv_[2000];
static M mul(M A,M B){M r={(A.a*B.a+A.b*B.c)%p,(A.a*B.b+A.b*B.d)%p,(A.c*B.a+A.d*B.c)%p,(A.c*B.b+A.d*B.d)%p};return r;}
static int isI(M A){return A.a==1&&A.b==0&&A.c==0&&A.d==1;}
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int ordt(int x){M A={0,p-1,1,x},R=A;int n=1;while(!isI(R)){R=mul(R,A);n++;if(n>2*p+5)return -1;}return n;}
static unsigned char *seen; // indexed by (g00,g01,g10): trace zero elements: g00^2+g01 g10=-1
int main(int argc,char**argv){int lo=atoi(argv[1]),hi=atoi(argv[2]);
 for(p=lo;p<hi;p++){int pr=p>4;for(int q=2;q*q<=p;q++)if(p%q==0)pr=0;if(!pr)continue;
  for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv_[i]=j;
  int *od=malloc(sizeof(int)*p);for(int x=0;x<p;x++)od[x]=((x*x-4)%p==0)?0:ordt(x);
  // index trace zero elements by (g00,g01) -> g10 determined if g01!=0; if g01==0 then g00^2=-1, g10 arbitrary: index separately
  seen=calloc((size_t)p*p*2,1);
  long *lst=malloc(sizeof(long)*p*p*2);
  for(int x=0;x<p;x++)if(od[x])for(int z=0;z<p;z++)if(od[z]&&x!=z){
   int n=od[x],m=od[z];int pn=n%2?n:n/2,pm=m%2?m:m/2;long T=(long)pn/gcd(pn,pm)*pm*p;
   int sx=(n%2==0&&(T/pn)%2)?-1:1,sz=(m%2==0&&(T/pm)%2)?-1:1;if(sx*sz!=-1)continue;
   M Z={0,p-1,1,z},Y={1,((x-z)%p+p)%p,0,1},W=mul(Y,Z),X={W.d,(p-W.b)%p,(p-W.c)%p,W.a};
   M A=mul(X,X),Ci;{M C=mul(Z,Z);Ci=(M){C.d,(p-C.b)%p,(p-C.c)%p,C.a};}
   int na=n%2?n:n/2,nc=m%2?m:m/2,g=gcd(na,nc);
   static int ua[4000],ub[4000],wa[4000],wb[4000];
   int a=1,b=0;for(int i=0;i<na;i++){ua[i]=a;ub[i]=b;int a2=(A.a*a+A.b*b)%p,b2=(A.c*a+A.d*b)%p;a=a2;b=b2;}
   a=1;b=0;for(int i=0;i<nc;i++){wa[i]=a;wb[i]=b;int a2=(Ci.a*a+Ci.b*b)%p,b2=(Ci.c*a+Ci.d*b)%p;a=a2;b=b2;}
   int L=0;
   for(int c=0;c<nc;c++)for(int i=c%g;i<na;i+=g){
     int D=((wa[c]*ub[i]-wb[c]*ua[i])%p+p)%p;if(!D)continue;int di=inv_[D];
     int g00=(ua[i]*ub[i]+wa[c]*wb[c])%p*di%p;int g01=(p-(ua[i]*ua[i]+wa[c]*wa[c])%p)%p*di%p;int g10=(ub[i]*ub[i]+wb[c]*wb[c])%p*di%p;
     long id=g01?(long)g00*p+g01:(long)p*p+ (long)(g00<p-g00?0:1)*p+g10; 
     // g01==0: g00 = +-sqrt(-1): index by which root and g10
     if(!seen[id]){seen[id]=1;lst[L++]=id;}
   }
   int found=0;int G[6];
   // list elements with negatives
   static int e0[200000],e1[200000],e2[200000];int K=0;
   int sq=-1;for(int i=1;i<p;i++)if(i*i%p==p-1){sq=i;break;}
   for(int q=0;q<L;q++){long id=lst[q];int g00,g01,g10;
     if(id<(long)p*p){g00=id/p;g01=id%p;g10=(p-(g00*g00+1)%p)%p*inv_[g01]%p;}
     else{long r=id-(long)p*p;int w=r/p;g10=r%p;int lowr=sq<p-sq?sq:p-sq;g00=w?p-lowr:lowr;g01=0;}
     int n0=(p-g00)%p,n1=(p-g01)%p,n2=(p-g10)%p;
     long nid=n1?(long)n0*p+n1:(long)p*p+(long)(n0<p-n0?0:1)*p+n2;
     if(seen[nid]){e0[K]=g00;e1[K]=g01;e2[K]=g10;K++;}}
   for(int i=0;i<K&&!found;i++)for(int j=i+1;j<K&&!found;j++){
     if((2*e0[i]*e0[j]+e1[i]*e2[j]+e2[i]*e1[j])%p)continue;
     int k0=(e0[i]*e0[j]+e1[i]*e2[j])%p,k1=((e0[i]*e1[j]-e1[i]*e0[j])%p+p)%p,k2=((e2[i]*e0[j]-e0[i]*e2[j])%p+p)%p;
     long id=k1?(long)k0*p+k1:(long)p*p+(long)(k0<p-k0?0:1)*p+k2;
     int n0=(p-k0)%p,n1=(p-k1)%p,n2=(p-k2)%p;
     long nid=n1?(long)n0*p+n1:(long)p*p+(long)(n0<p-n0?0:1)*p+n2;
     if(seen[id]&&seen[nid]){found=1;G[0]=e0[i];G[1]=e1[i];G[2]=e2[i];G[3]=e0[j];G[4]=e1[j];G[5]=e2[j];}}
   if(found){int e=p-1;while(e%2==0)e/=2;printf("%d slots %d x %d z %d orders %d %d T %ld i %d %d %d j %d %d %d\n",p,(p*p-1)/e,x,z,pn,pm,T,G[0],G[1],G[2],G[3],G[4],G[5]);}
   for(int q=0;q<L;q++)seen[lst[q]]=0;
  }
  free(seen);free(lst);free(od);fflush(stdout);}
}
