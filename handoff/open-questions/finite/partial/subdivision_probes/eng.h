#pragma once
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
struct Mech{int n=0,start=0,goal=0;vector<int>lev;vector<u64>up,dn;string name;
 int add(int l){lev.push_back(l);up.push_back(0);dn.push_back(0);return n++;}
 void edge(int a,int b){ if(lev[a]>lev[b])swap(a,b); up[a]|=1ull<<b; dn[b]|=1ull<<a;}};
inline Mech pathOf(const vector<int>&h,string nm=""){Mech m;for(int x:h)m.add(x);for(size_t i=0;i+1<h.size();i++)m.edge(i,i+1);m.start=0;m.goal=h.size()-1;m.name=nm;return m;}
inline vector<int> expandT(const vector<int>&t,int H){vector<int>h{0};auto go=[&](int x){while(h.back()<x)h.push_back(h.back()+1);while(h.back()>x)h.push_back(h.back()-1);};for(int x:t)go(x);go(H);return h;}
inline void genTurns(int H,int maxT,vector<vector<int>>&out){ // even number of turns
 function<void(vector<int>&)> rec=[&](vector<int>&t){ if(t.size()%2==0)out.push_back(t); if((int)t.size()==maxT)return; int last=t.empty()?0:t.back(); if(t.size()%2==0){for(int x=last+1;x<H;x++){t.push_back(x);rec(t);t.pop_back();}} else {for(int x=1;x<last;x++){t.push_back(x);rec(t);t.pop_back();}}};
 vector<int>t;rec(t);
 // drop peak followed by nothing is impossible: even count ends in a valley
}
inline string tname(const vector<int>&t){string s;for(int x:t)s+=char('0'+x);return s.empty()?"straight":s;}
inline u64 mv(const Mech&m,u64 R,bool U){u64 r=0;while(R){int i=__builtin_ctzll(R);R&=R-1;r|=U?m.up[i]:m.dn[i];}return r;}
inline u64 pr(const Mech&m,u64 R,bool U){u64 r=0;while(R){int i=__builtin_ctzll(R);R&=R-1;if(U?m.up[i]:m.dn[i])r|=1ull<<i;}return r;}
// general graph source with adjacency lists
struct Gr{int n,start,goal;vector<int>lev;vector<vector<int>>up,dn;};
inline Gr toGr(const Mech&m){Gr g;g.n=m.n;g.start=m.start;g.goal=m.goal;g.lev=m.lev;g.up.resize(m.n);g.dn.resize(m.n);for(int i=0;i<m.n;i++)for(int j=0;j<m.n;j++){if(m.up[i]>>j&1)g.up[i].push_back(j);if(m.dn[i]>>j&1)g.dn[i].push_back(j);}return g;}
inline Gr prod(const vector<const Mech*>&S){Gr g;map<vector<int>,int>id;vector<vector<int>>q;auto get=[&](const vector<int>&v){auto it=id.find(v);if(it!=id.end())return it->second;int k=q.size();id[v]=k;q.push_back(v);g.lev.push_back(S[0]->lev[v[0]]);g.up.emplace_back();g.dn.emplace_back();return k;};
 vector<int>s;for(auto m:S)s.push_back(m->start);get(s);
 for(size_t i=0;i<q.size();i++)for(int d=0;d<2;d++){vector<vector<int>>c{{}};for(size_t k=0;k<S.size();k++){u64 a=d?S[k]->up[q[i][k]]:S[k]->dn[q[i][k]];vector<vector<int>>e;for(auto&p:c)for(u64 b=a;b;b&=b-1){auto z=p;z.push_back(__builtin_ctzll(b));e.push_back(z);}c=e;}for(auto&z:c){int t=get(z);(d?g.up:g.dn)[i].push_back(t);}}
 vector<int>t;for(auto m:S)t.push_back(m->goal);auto it=id.find(t);g.goal=it==id.end()?-1:it->second;g.start=0;g.n=q.size();return g;}
// returns "" with ok=true if included, else separating word (U,D,u,d)
struct Res{bool inc;string word;long states;};
inline Res incl(const Gr&S,const Mech&T,int H,bool probes,bool firsthit){
 Res r{true,"",0}; if(S.goal<0)return r;
 struct N{int v;u64 R;int par;char c;};vector<N>q;set<pair<int,u64>>seen;auto push=[&](int v,u64 R,int p,char c){if(seen.insert({v,R}).second)q.push_back({v,R,p,c});};
 push(S.start,1ull<<T.start,-1,0);
 for(size_t i=0;i<q.size();i++){N x=q[i];if(x.v==S.goal&&!(x.R>>T.goal&1)){string w;for(int k=i;k>0;k=q[k].par)w+=q[k].c;reverse(w.begin(),w.end());return {false,w,(long)q.size()};}
  int l=S.lev[x.v]; if(firsthit&&(l==H||(l==0&&i>0)))continue;
  for(int d=0;d<2;d++){auto&A=(d?S.up:S.dn)[x.v]; if(A.empty())continue; u64 R=mv(T,x.R,d);
   for(int w:A){ push(w,R,i,d?'U':'D');}
   if(probes) push(x.v,pr(T,x.R,d),i,d?'u':'d');}}
 r.states=q.size();return r;}
// pointed homomorphism test by lower bound propagation from the start and goal (path T only)
inline bool homPath(const Gr&S,const Mech&T){ // arc consistency then check min assignment explicitly
 // useful part = component of start; if goal absent vacuous
 if(S.goal<0)return true; vector<u64>D(S.n);for(int v=0;v<S.n;v++){for(int i=0;i<T.n;i++)if(T.lev[i]==S.lev[v])D[v]|=1ull<<i;}
 D[S.start]=1ull<<T.start;D[S.goal]&=1ull<<T.goal;bool ch=true;while(ch){ch=false;for(int v=0;v<S.n;v++){for(int w:S.up[v]){u64 a=D[w]&mv(T,D[v],1),b=D[v]&mv(T,D[w],0);if(a!=D[w]||b!=D[v]){D[w]=a;D[v]=b;ch=true;}}}}
 for(int v=0;v<S.n;v++)if(!D[v])return false;
 for(int v=0;v<S.n;v++)for(int w:S.up[v]){int a=__builtin_ctzll(D[v]),b=__builtin_ctzll(D[w]);if(!(T.up[a]>>b&1)){fprintf(stderr,"min not hom\n");abort();}}
 return true;}
