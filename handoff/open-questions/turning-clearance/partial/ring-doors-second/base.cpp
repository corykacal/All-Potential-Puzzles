#include "eng.hpp"
int main(int c,char**v){ int lim=atoi(v[1]); u64 cap=atoll(v[2]); long tot=0,good=0,dis=0; 
 for(int s=6;s<=lim+2;s++)for(int a=3;a<=s/2;a++){int b=s-a; for(int i=1;i<=a/2;i++)for(int j=1;j<=b/2;j++){ 
   // bells a-2, mushrooms b-2, pins 2
   Board B; {double m=0;int n=a+b-2; m=lgamma(n+1)-lgamma(a-1)-lgamma(b-1)-log(2); if(exp(m)>cap){continue;}}
   B=two(a,i,b,j,{a-2,b-2,2}); int g=0,t=0,d=0; string ex;
   for(int e=0;e<a;e++)for(int f=0;f<b;f++){ auto r=B.big({{0,e,5},{1,f,6}}); bool ok=r.first==1; 
     auto &A=B.ring[0],&Q=B.ring[1]; bool same=false; for(int p:{A[e],A[(e+1)%a]})for(int q:{Q[f],Q[(f+1)%b]})if(p==q)same=true;
     t++;g+=ok; if(ok!=same){d++; char z[99];sprintf(z," [A%d B%d ok=%d comps=%u big=%.3f]",e,f,ok,r.first,double(r.second)/B.total); if(ex.size()<400)ex+=z;} }
   printf("a=%d i=%d b=%d j=%d states=%llu placements=%d good=%d disagree=%d%s\n",a,i,b,j,B.total,t,g,d,ex.c_str()); fflush(stdout); tot+=t;good+=g;dis+=d; } }
 printf("TOTAL placements %ld good %ld disagree %ld\n",tot,good,dis);}
