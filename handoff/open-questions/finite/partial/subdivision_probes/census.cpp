#include "eng.h"
int main(int c,char**v){int H=atoi(v[1]),mt=atoi(v[2]),k=atoi(v[3]);vector<vector<int>>t;genTurns(H,mt,t);vector<Mech>P;for(auto&x:t)P.push_back(pathOf(expandT(x,H),tname(x)));
 int n=P.size();long cases=0,inc=0,bad=0,mx=0;
 auto test=[&](vector<const Mech*>S){Gr g=prod(S);for(auto&T:P){cases++;bool a=incl(g,T,H,0,1).inc,b=incl(g,T,H,0,0).inc,cc=incl(g,T,H,1,0).inc,e=incl(g,T,H,1,1).inc,h=homPath(g,T);inc+=a;if(!(a==b&&b==cc&&cc==h&&e==a)){bad++;printf("BAD S=");for(auto s:S)printf("%s ",s->name.c_str());printf("T=%s %d%d%d%d%d\n",T.name.c_str(),a,b,cc,e,h);}mx=max(mx,(long)g.n);}};
 for(int i=0;i<n;i++){if(k==1)test({&P[i]});else for(int j=i+1;j<n;j++){if(k==2)test({&P[i],&P[j]});else for(int l=j+1;l<n;l++)test({&P[i],&P[j],&P[l]});}}
 printf("H=%d turns<=%d paths=%d k=%d cases=%ld included=%ld disagreements=%ld maxproduct=%ld\n",H,mt,n,k,cases,inc,bad,mx);}
