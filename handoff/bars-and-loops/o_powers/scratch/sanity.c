// random permutations: does D(4) = d with d^2 = 1, d != 1 and Y commuting with X^-1 d X occur, and for order 3: D(4)=d, D(12)=d^-1
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned char P[16]; static int n;
static uint64_t s=88172645463325252ULL; static uint64_t rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
static void mul(P r,const P a,const P b){P t;for(int i=0;i<n;i++)t[i]=a[b[i]];memcpy(r,t,16);}
static void inv(P r,const P a){P t;for(int i=0;i<n;i++)t[a[i]]=i;memcpy(r,t,16);}
static int one(const P a){for(int i=0;i<n;i++)if(a[i]!=i)return 0;return 1;}
static void pw(P r,const P a,int k){P x,o;memcpy(x,a,16);for(int i=0;i<n;i++)o[i]=i;while(k){if(k&1)mul(o,o,x);mul(x,x,x);k>>=1;}memcpy(r,o,16);}
static void D(P r,const P x,const P y,const P z,int t){P a,b,c;pw(a,x,t);pw(b,y,t);pw(c,z,t);mul(a,a,b);mul(r,a,c);}
int main(int c,char**v){for(n=5;n<=11;n++){long two=0,twoc=0,three=0,threec=0;for(long it=0;it<1500000;it++){P x,y,z,d,e,f;for(int i=0;i<n;i++)x[i]=y[i]=i;for(int i=n-1;i>0;i--){int j=rnd()%(i+1);unsigned char t=x[i];x[i]=x[j];x[j]=t;j=rnd()%(i+1);t=y[i];y[i]=y[j];y[j]=t;}
 mul(z,x,y);inv(z,z);D(d,x,y,z,4);if(one(d))continue;P g,xi;inv(xi,x);mul(g,xi,d);mul(g,g,x);P a,b;mul(a,g,y);mul(b,y,g);int com=!memcmp(a,b,n);
 mul(e,d,d);if(one(e)){two++;twoc+=com;}
 mul(f,e,d);if(one(f)){D(a,x,y,z,12);if(!memcmp(a,e,n)){three++;threec+=com;}}}
 printf("n %d order2 %ld with Y commuting %ld order3 %ld with Y commuting %ld\n",n,two,twoc,three,threec);}}
