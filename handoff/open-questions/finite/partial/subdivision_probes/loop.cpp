#include "eng.h"
// strict path plus one extra joint between two stations at neighbouring levels (one closed loop); sources: strict paths, pairs, and optionally one-spur tracks
int main(int c,char**v){int H=atoi(v[1]),L=atoi(v[2]),ks=atoi(v[3]),LS=atoi(v[4]);vector<vector<int>>t;genTurns(H,L,t);vector<Mech>T,S;for(auto&x:t){auto h=expandT(x,H);int n=h.size();for(int i=1;i<n-1;i++)for(int j=i+3;j<n-1;j++)if(abs(h[i]-h[j])==1){Mech m=pathOf(h,tname(x)+"~"+to_string(i)+"-"+to_string(j));m.edge(i,j);T.push_back(m);}}
 t.clear();genTurns(H,LS,t);for(auto&x:t){auto h=expandT(x,H);S.push_back(pathOf(h,tname(x)));if(ks==1)for(size_t i=1;i+1<h.size();i++)for(int d:{-1,1})if(h[i]+d>=1&&h[i]+d<H){Mech m=pathOf(h,tname(x)+"+"+to_string(i)+":"+to_string(h[i]+d));int z=m.add(h[i]+d);m.edge(i,z);S.push_back(m);}}
 printf("H %d targets %zu sources %zu\n",H,T.size(),S.size());long inc=0,bad=0;int best=1e9;
 auto test=[&](vector<const Mech*>s){Gr g=prod(s);for(auto&m:T){auto a=incl(g,m,H,0,0);if(!a.inc)continue;inc++;auto b=incl(g,m,H,1,0);if(b.inc)continue;auto a2=incl(g,m,H,0,1);auto b2=incl(g,m,H,1,1);bad++;int sz=m.n;for(auto q:s)sz+=q->n;if(sz<best){best=sz;printf("SEP size %d S=",sz);for(auto q:s)printf("%s ",q->name.c_str());printf("T=%s word %s firsthit: ord %d probed %d %s\n",m.name.c_str(),b.word.c_str(),a2.inc,b2.inc,b2.word.c_str());fflush(stdout);}}};
 for(size_t i=0;i<S.size();i++){if(ks==1)test({&S[i]});else for(size_t j=i+1;j<S.size();j++)test({&S[i],&S[j]});}
 printf("included %ld only probes %ld\n",inc,bad);}
