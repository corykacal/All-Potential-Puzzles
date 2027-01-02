#include <bits/stdc++.h>
using namespace std; typedef vector<signed char> S;
struct HS{size_t operator()(const S&v)const{size_t h=1469598103934665603ull;for(auto c:v){h^=(size_t)c+77;h*=1099511628211ull;}return h;}};
int main(int c,char**a){int W=atoi(a[1]),Hh=atoi(a[2]);double secs=atof(a[3]);mt19937 rg(atoi(a[4]));int tri=c>5?atoi(a[5]):0;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 int n=W*Hh;map<int,int> best;
 while(el()<secs){vector<vector<int>> adj(n);int drop=rg()%40+5;vector<char> dead(n);for(int i=0;i<n;i++)dead[i]=rg()%100<rg()%25;
  auto L=[&](int u,int v){if(dead[u]||dead[v]||(int)(rg()%100)<drop)return;adj[u].push_back(v);adj[v].push_back(u);};
  for(int y=0;y<Hh;y++)for(int x=0;x<W;x++){int u=y*W+x;if(x+1<W)L(u,u+1);if(y+1<Hh)L(u,u+W);if(tri&&x+1<W&&y+1<Hh)L(u,u+W+1);}
  int N=5+rg()%(n*2/3-4);vector<S> st;unordered_map<S,int,HS> id;bool over=false;S cur;vector<char> in(n);
  function<void(int)> g=[&](int v){if(over)return;cur.push_back(v);in[v]=1;if((int)cur.size()==N){id.emplace(cur,st.size());st.push_back(cur);if(st.size()>20000)over=true;}else for(int w:adj[v])if(!in[w])g(w);in[v]=0;cur.pop_back();};
  for(int v=0;v<n;v++)g(v);if(over||st.empty())continue;int m=st.size();
  vector<vector<int>> nx[2];nx[0].resize(m);nx[1].resize(m);
  for(int k=0;k<m;k++){auto&x=st[k];for(int w:adj[x[N-1]]){bool b=false;for(int i=0;i<N;i++)b|=x[i]==w;if(b)continue;S y(x.begin()+1,x.end());y.push_back(w);int t=id[y];nx[1][k].push_back(t);nx[0][t].push_back(k);}}
  // strokes distance from random starts; find eccentricity by double sweep
  auto bfs=[&](int s,vector<int>&D){vector<array<int,2>> d(m,{1<<29,1<<29});deque<pair<int,int>> q;d[s]={1,1};q.push_back({s,0});q.push_back({s,1});while(q.size()){auto[k,z]=q.front();q.pop_front();int dk=d[k][z];for(int t:nx[z][k])if(d[t][z]>dk){d[t][z]=dk;q.push_front({t,z});}if(d[k][1-z]>dk+1){d[k][1-z]=dk+1;q.push_back({k,1-z});}}
    D.resize(m);int f=s;for(int k=0;k<m;k++){D[k]=min(d[k][0],d[k][1]);if(D[k]<(1<<29)&&D[k]>D[f])f=k;}return f;};
  vector<int> D;int s=rg()%m;for(int r=0;r<3;r++)s=bfs(s,D);int f=bfs(s,D);int comp=0;for(int x:D)comp+=x<(1<<29);
  if(D[f]>best[N]){best[N]=D[f];printf("N%d strokes %d states %d comp %d cells %d edges ",N,D[f],m,comp,n);int e=0;for(auto&z:adj)e+=z.size();printf("%d  ",e/2);for(int z:{s,f}){for(int v:st[z])printf("%d,",v);printf(" -> ");}for(int u=0;u<n;u++)for(int v:adj[u])if(v>u)printf("%d-%d ",u,v);puts("");}
 }}
