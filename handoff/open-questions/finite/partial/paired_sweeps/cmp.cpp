#include "fast.hpp"
#include "quad.hpp"
int main(){ mt19937 r(5); long bad=0; for(int t=0;t<3000;t++){ int n=4+r()%4; Fast f; Loss l; Quad q; f.init(n);l.init(n);q.init(n); int E=0; double p=0.1+0.05*(r()%6); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ if(r()%1000<1000*p){f.eg(i,j);l.eg(i,j);q.eg(i,j);E++;} if(r()%1000<1000*p){f.eh(i,j);l.eh(i,j);q.eh(i,j);E++;} } int g=q.gain(); for(int B=0;B<=E&&B<8;B++){ int want=E-g<=B?g:-1; int a=f.gain(B),b=l.gain(B); if((a<0)!=(want<0)||(b<0)!=(want<0)||(a>=0&&a!=g)||(b>=0&&b!=g))bad++; } } printf("bad %ld\n",bad);}
