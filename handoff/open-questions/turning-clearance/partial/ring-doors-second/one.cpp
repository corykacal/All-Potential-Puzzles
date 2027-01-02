#include "eng.hpp"
// one door only, on ring A (edge e), passes shape 0; blocked shape 1. two rings crossing twice. all supplies.
int main(int c,char**v){ int hi=atoi(v[1]); u64 cap=atoll(v[2]); long t=0,w=0;
 for(int s=6;s<=hi;s++)for(int a=3;a<=s-3;a++){int b=s-a,n=s-2; for(int i=1;i<=a/2;i++)for(int j=1;j<=b/2;j++)for(int g=1;g<n;g++){int x=n-g; if(exp(lgamma(n+1)-lgamma(g+1)-lgamma(x+1))>cap)continue; Board B=two(a,i,b,j,{g,x});
  for(int e=0;e<a;e++){ u32 k=B.comps({{0,e,1}}); int e2=(e+1)%a; bool t0=(e==0||e2==0),ti=(e==i||e2==i); bool bad=false; string why;
    if(!t0&&!ti){ if(x>=2)bad=true; }
    else { // private places of A minus far end
      int h= (t0&&ti)? a-2 : a-3; if(x>=2&&g<=h)bad=true;
      int p; if(t0) p= e==0? i : a-i; else p= e==i? a-i : i; int G=__gcd(b,j);
      if(p==1){ if(G>1&&x>=b/G)bad=true; }
      if(2*j==b&&2*p<=a&&x>=2)bad=true; }
    t++; if((k>1)!=bad){w++; if(w<60)printf("a%d i%d b%d j%d e%d pass %d blocked %d comps %u pred %s\n",a,i,b,j,e,g,x,k,bad?"bad":"good");} } } }
 printf("checked %ld wrong %ld\n",t,w);}
