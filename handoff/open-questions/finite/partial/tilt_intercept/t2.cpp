#include "lim.h"
int main(int c,char**v){ int seed=atoi(v[1]),n=atoi(v[2]),a=atoi(v[3]),b=atoi(v[4]),d=atoi(v[5]); double p=atof(v[6]); int km=atoi(v[7]); bool quiet=c>8; mt19937 g(seed); map<string,int> hist; int bad=0,badp=0,late=0,tot=0;
 for(int i=0;i<n;i++){ Board B=rnd(g,a,b,d,p); auto R=limitC(B,8,false,loops3), P=limitC(B,8,true,loops3); string s,sp; int ls=0,lp=0; for(int k=km>6?km-6:0;k<=km;k++){ auto r=exact(B,k); auto q=exact(B,k,true); ls=r.L-3*k; lp=q.L-3*k; s+=to_string(ls)+" "; sp+=to_string(lp)+" "; }
  tot++; if(ls!=R.C) bad++; if(lp!=P.C) badp++; string key=to_string(ls)+"/"+to_string(lp)+" vs "+to_string(R.C)+"/"+to_string(P.C); if(hist[key]++==0||ls!=R.C||lp!=P.C) printf("N=%d R=%d %s| %s  C=%d %s (%ld) P=%d %s %s\n",B.N,B.longest(),s.c_str(),sp.c_str(),R.C,R.w.c_str(),R.nodes,P.C,P.w.c_str(),B.show().c_str()),fflush(stdout); }
 for(auto&h:hist) printf("%d  %s\n",h.second,h.first.c_str()); printf("tot %d mismatch signed %d pos %d\n",tot,bad,badp); }
