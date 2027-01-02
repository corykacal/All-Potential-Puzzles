#include "eng.hpp"
// doors at crossing 0; A path heights: door edge (0->1), c=ring[0] has height a, d=ring[p] height p. 
int main(int c,char**v){ int lo=atoi(v[1]),lim=atoi(v[2]); u64 cap=atoll(v[3]); int pins=c>4?atoi(v[4]):2;
 for(int s=lo+2;s<=lim+2;s++)for(int a=3;a<=s/2;a++){int b=s-a; string line; long bad=0;
  for(int p=1;p<a;p++)for(int q=1;q<b;q++){ if(a==b&&q<p)continue; int n=a+b-2; double m=lgamma(n+1)-lgamma(a-1)-lgamma(b-1)-lgamma(pins+1); if(exp(m)>cap)continue;
   Board B=two(a,p,b,q,{a-2,b-pins,pins}); u32 k=B.comps({{0,0,5},{1,0,6}}); if(k>1){bad++; line+=" ("+to_string(p)+","+to_string(q)+"):"+to_string(k);} }
  printf("a=%d b=%d bad=%ld%s\n",a,b,bad,line.c_str()); fflush(stdout);} }
