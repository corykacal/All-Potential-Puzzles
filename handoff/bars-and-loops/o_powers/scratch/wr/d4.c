// find a prime, controls of odd sign period, and a dihedral group of order 8 in PSL2(p), all of it read projectively
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef struct {int a,b,c,d;} M;
static int p;
static M mul(M x,M y){M r={(int)(((ll)x.a*y.a+(ll)x.b*y.c)%p),(int)(((ll)x.a*y.b+(ll)x.b*y.d)%p),(int)(((ll)x.c*y.a+(ll)x.d*y.c)%p),(int)(((ll)x.c*y.b+(ll)x.d*y.d)%p)};return r;}
static M inv(M x){M r={x.d,(p-x.b)%p,(p-x.c)%p,x.a};return r;}
static M norm(M x){int f=x.a?x.a:x.b; if(f>p/2){x.a=(p-x.a)%p;x.b=(p-x.b)%p;x.c=(p-x.c)%p;x.d=(p-x.d)%p;}return x;}
static ll key(M x){x=norm(x);return x.a? ((ll)x.a*p+x.b)*p+x.c : ((ll)x.b)*p+x.d;}
static int isone(M x){x=norm(x);return x.a==1&&x.b==0&&x.c==0&&x.d==1;}
static int order(M x){M y=x;int n=1;while(!isone(y)){y=mul(y,x);n++;}return n;}
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int main(int ac,char**av){int lo=atoi(av[1]),hi=atoi(av[2]);
 for(p=lo;p<=hi;p++){int pr=1;for(int q=2;q*q<=p;q++)if(p%q==0)pr=0; if(!pr||(p%8!=1&&p%8!=7))continue;
  static int ord[5000];for(int x=0;x<p;x++){ord[x]=0;if((((ll)x*x-4)%p+p)%p==0)continue;M m={0,p-1,1,x};ord[x]=order(m);}
  int b1=1,b2=1; // largest odd orders dividing (p-1)/2 and (p+1)/2
  int n=(p-1)/2,m=(p+1)/2;while(n%2==0)n/=2;while(m%2==0)m/=2;
  if(n==1||m==1)continue;
  for(int swap=0;swap<2;swap++){
   int o1=swap?m:n,o2=swap?n:m;int tries=0;
   for(int x=0;x<p&&tries<6;x++)if(ord[x]==o1)for(int z=0;z<p&&tries<6;z++)if(ord[z]==o2){tries++;
    M Z={0,p-1,1,z},Y={1,((x-z)%p+p)%p,0,1};M X=inv(mul(Y,Z));
    ll T=(ll)o1*o2*p; size_t size=(size_t)p*p*p/2+p*p+10; int*at=malloc(size*sizeof(int));memset(at,255,size*sizeof(int));
    M a={1,0,0,1},b=a,c=a; M*inv0=malloc(sizeof(M)*(p*(ll)p+10));ll ni=0; M*four=malloc(sizeof(M)*(p*(ll)p+10));ll nf=0;
    for(ll t=0;t<T;t++){M d=mul(mul(a,b),c);ll k=key(d);if(at[k]<0){at[k]=(int)t;int tr=(d.a+d.d)%p;if(tr==0)inv0[ni++]=norm(d);else if((ll)tr*tr%p==2)four[nf++]=norm(d);}a=mul(a,X);b=mul(b,Y);c=mul(c,Z);}
    int found=0;
    for(ll i=0;i<nf&&!found;i++){M h=four[i],h2=mul(h,h),h3=mul(h2,h);if(at[key(h2)]<0||at[key(h3)]<0)continue;
     for(ll j=0;j<ni;j++){M f=inv0[j];M g=mul(f,h);if((g.a+g.d)%p)continue;if(at[key(g)]<0)continue;if(at[key(mul(f,h2))]<0||at[key(mul(f,h3))]<0)continue;
      M e1=mul(f,h2); if(isone(mul(f,inv(h2))))continue;
      printf("p %d x %d z %d orders %d %d T %lld h %d %d %d %d f %d %d %d %d at %d %d %d %d %d %d %d\n",p,x,z,o1,o2,T,h.a,h.b,h.c,h.d,f.a,f.b,f.c,f.d,at[key(h)],at[key(h2)],at[key(h3)],at[key(f)],at[key(g)],at[key(e1)],at[key(mul(f,h3))]);
      found=1;break;}}
    free(at);free(inv0);free(four);if(found){fflush(stdout);return 0;}
   }}
  fprintf(stderr,"%d done\n",p);
 }}
