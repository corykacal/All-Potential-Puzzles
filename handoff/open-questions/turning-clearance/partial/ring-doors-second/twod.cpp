#include "eng.hpp"
int main(int c,char**v){ int hi=atoi(v[1]); u64 cap=atoll(v[2]); long t=0,w=0; map<string,int>H;
 for(int s=6;s<=hi;s++)for(int a=3;a<=s/2;a++){int b=s-a,n=s-2; for(int p=1;p<a;p++)for(int q=1;q<b;q++){ if(a==b&&q<p)continue; for(int al=1;al<n;al++)for(int be=1;be+al<=n;be++){int pi=n-al-be; double lg=lgamma(n+1)-lgamma(al+1)-lgamma(be+1)-lgamma(pi+1); if(exp(lg)>cap)continue;
   vector<int>cnt={al,be}; if(pi)cnt.push_back(pi); Board B=two(a,p,b,q,cnt); u32 k=B.comps({{0,0,5},{1,0,6}}); int G=__gcd(b,q),F=__gcd(a,p);
   bool bad= al>=a+1||be>=b+1||(al>=a&&q==1)||(be>=b&&p==1); if(2*p==a&&2*q<=b&&al>=2)bad=true; if(2*q==b&&2*p<=a&&be>=2)bad=true; if(p==1&&G>1&&be>=b/G)bad=true; if(q==1&&F>1&&al>=a/F)bad=true; if(a==4&&b==4&&(p&1)&&(q&1)&&al==2&&be==2)bad=true;
   t++; if((k>1)!=bad){w++; printf("a%d p%d b%d q%d bells %d mush %d pins %d comps %u pred %s\n",a,p,b,q,al,be,pi,k,bad?"bad":"good");} } } }
 printf("checked %ld wrong %ld\n",t,w);}
