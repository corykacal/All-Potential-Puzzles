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
  // variant: the head may also step into the cell the tail is just leaving
  vector<vector<int>> nz[2]={nx[0],nx[1]};
  for(int k=0;k<m;k++){auto&x=st[k];int w=x[0];bool ad=false;for(int z:adj[x[N-1]])ad|=z==w;if(ad&&N>2){S y(x.begin()+1,x.end());y.push_back(w);auto t=id.find(y);if(t!=id.end()){nz[1][k].push_back(t->second);nz[0][t->second].push_back(k);}}}
  for(int X=0;X<n;X++){int xx=X%W,yy=X/W;if(yy!=Hh-1)continue;int f[2],F=0,comp=0,goals=0,deg=0;
   for(int v=0;v<2;v++){auto&nn=v?nz:nx;vector<array<int,2>> d(m,{1<<29,1<<29});deque<pair<int,int>> q;goals=0;
   for(int k=0;k<m;k++)if(st[k][N-1]==X||st[k][0]==X){goals++;int h=st[k][N-1]==X;d[k][h]=1;q.push_back({k,1-h});d[k][1-h]=1;q.push_back({k,h});}
   while(q.size()){auto[k,z]=q.front();q.pop_front();int dk=d[k][z];for(int t:nn[z][k])if(d[t][z]>dk){d[t][z]=dk;q.push_front({t,z});}if(d[k][1-z]>dk+1){d[k][1-z]=dk+1;q.push_back({k,1-z});}}
   f[v]=-1;int cc=0,G=0;for(int k=0;k<m;k++){int x=min(d[k][0],d[k][1]);if(x<1<<29){cc++;if(x>f[v])f[v]=x,G=k;}}if(!v)F=G,comp=cc;}
   int s=min(f[0],f[1]);int key=N;if(s>best[key]||s>=atoi(a[6])){best[key]=max(s,best[key]);int e=0;for(auto&z:adj)e+=z.size();printf("N%d strokes %d %d comp %d goals %d edges %d X%d start ",N,f[0],f[1],comp,goals,e/2,X);for(int v:st[F])printf("%d,",v);printf(" G ");for(int u=0;u<n;u++)for(int v:adj[u])if(v>u)printf("%d-%d ",u,v);puts("");}}
 }}
