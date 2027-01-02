#include "eng.hpp"
bool bad(int a,int p,int b,int q){ if(a==4&&b==4&&(p&1)&&(q&1))return true; if(2*p==a&&2*q<=b)return true; if(2*q==b&&2*p<=a)return true; if(p==1&&__gcd(b,q)>1)return true; if(q==1&&__gcd(a,p)>1)return true; return false;}
int main(int c,char**v){ int lo=atoi(v[1]),hi=atoi(v[2]); u64 cap=atoll(v[3]); int pins=atoi(v[4]); long t=0,w=0; int mb=c>5?atoi(v[5]):0;
 for(int s=lo;s<=hi;s++)for(int a=3;a<=s-3;a++){int b=s-a; if(a>b)continue; int n=s-2; 
  for(int bells=1;bells<=n-pins-1;bells++){ if(mb==0&&bells!=a-2)continue; int mu=n-pins-bells; if(mu<1)continue; double m=lgamma(n+1)-lgamma(bells+1)-lgamma(mu+1)-lgamma(pins+1); if(exp(m)>cap)continue;
   for(int p=1;p<a;p++)for(int q=1;q<b;q++){ if(a==b&&q<p&&mb==0)continue; Board B=two(a,p,b,q,{bells,mu,pins}); u32 k=B.comps({{0,0,5},{1,0,6}}); t++; if((k>1)!=bad(a,p,b,q)){w++; printf("a=%d p=%d b=%d q=%d bells=%d mush=%d pins=%d comps=%u predicted bad=%d\n",a,p,b,q,bells,mu,pins,k,bad(a,p,b,q));fflush(stdout);} } } }
 printf("checked %ld wrong %ld\n",t,w);}
