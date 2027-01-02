// Two-Step. Places and grooves used by two_step_grid.h. Run: included, not run
#pragma once
// shared lattice + discrete move graph for the two-footed walker
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <random>
#include <cmath>
#include <chrono>
#include <algorithm>
using namespace std; typedef pair<int,int> P;
struct WArc{P c;int k;int u,v;}; struct WE{int to,a1,a2,type;};
struct Lat{ int rad; vector<P> nd; map<P,int> id; P e[6]={{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}}; vector<WArc> arcs; map<pair<P,int>,int> aid; vector<pair<int,int>> st; map<pair<int,int>,int> sid; vector<vector<WE>> g;
 static P add(P a,P b){return {a.first+b.first,a.second+b.second};} static P sub(P a,P b){return {a.first-b.first,a.second-b.second};}
 int arcBetween(P c,P a,P b){for(int k=0;k<6;k++){if((add(c,e[k])==a&&add(c,e[(k+1)%6])==b)||(add(c,e[k])==b&&add(c,e[(k+1)%6])==a)){auto it=aid.find({c,k});return it==aid.end()?-1:it->second;}}return -1;}
 Lat(int r_):rad(r_){ for(int q=-rad;q<=rad;q++)for(int r=-rad;r<=rad;r++)if(abs(q+r)<=rad){id[{q,r}]=nd.size();nd.push_back({q,r});}
  for(int q=-rad-1;q<=rad+1;q++)for(int r=-rad-1;r<=rad+1;r++)for(int k=0;k<6;k++){P c={q,r};P a=add(c,e[k]),b=add(c,e[(k+1)%6]);if(id.count(a)&&id.count(b)){aid[{c,k}]=arcs.size();arcs.push_back({c,k,id[a],id[b]});}}
  int N=nd.size();for(int i=0;i<N;i++)for(int k=0;k<6;k++){P b=add(nd[i],e[k]);if(id.count(b)){sid[{i,id[b]}]=st.size();st.push_back({i,id[b]});}} int S=st.size();g.resize(S);
  for(int s=0;s<S;s++){P a=nd[st[s].first],b=nd[st[s].second];P d=sub(b,a);int kd=0;for(int k=0;k<6;k++)if(e[k]==d)kd=k;for(int t=1;t<=5;t+=4){P b2=add(a,e[(kd+t)%6]);if(id.count(b2)){int A=arcBetween(a,b,b2);if(A>=0)g[s].push_back({sid[{id[a],id[b2]}],A,-1,0});}P a2=add(b,e[(kd+3+t)%6]);if(id.count(a2)){int A=arcBetween(b,a,a2);if(A>=0)g[s].push_back({sid[{id[a2],id[b]}],A,-1,0});}}
   for(int k=0;k<6;k++){P p=add(a,e[k]);P q=add(p,d);for(int t=1;t<=5;t+=4){P a2=add(p,e[(k+3+t)%6]),b2=add(a2,d);if(id.count(a2)&&id.count(b2)){int A=arcBetween(p,a,a2),B=arcBetween(q,b,b2);if(A>=0&&B>=0)g[s].push_back({sid[{id[a2],id[b2]}],A,B,1});}}}
   for(int k=0;k<6;k++){P p=add(a,e[k]);P w=sub(b,p);int kb=-1;for(int z=0;z<6;z++)if(e[z]==w)kb=z;if(kb<0)continue;int ka=(k+3)%6;for(int t=1;t<=5;t+=4){P a2=add(p,e[(ka+t)%6]),b2=add(p,e[(kb+t)%6]);if(id.count(a2)&&id.count(b2)){int A=arcBetween(p,a,a2),B=arcBetween(p,b,b2);if(A>=0&&B>=0)g[s].push_back({sid[{id[a2],id[b2]}],A,B,2});}}}}}
 double X(P p){return p.first+0.5*p.second;} double Y(P p){return p.second*sqrt(3.0)/2;}
};
