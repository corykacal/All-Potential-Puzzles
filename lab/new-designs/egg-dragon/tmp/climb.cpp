// lattice W x H, egg in the middle of a 3x3 ring. climb over walls for a deep board
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef vector<signed char> S;
int W,Hh,n;struct Ev{int f=-1,comp=0,goals=0,dead=0;S s;};
Ev eval(const vector<char>&e,const vector<pair<int,int>>&ed,int N,int X,int coil){Ev r;vector<vector<int>> adj(n);int C=X+W+1;for(size_t i=0;i<ed.size();i++)if(e[i]&&ed[i].first!=C&&ed[i].second!=C){adj[ed[i].first].push_back(ed[i].second);adj[ed[i].second].push_back(ed[i].first);}
 u64 in=0;for(int i=0;i<3;i++)for(int j=0;j<3;j++)in|=1ull<<(X+i+j*W);
 vector<S> st;vector<u64> oc;unordered_map<string,int> id;auto K=[](const S&x){return string(x.begin(),x.end());};bool over=false;S cur;u64 o=0;
 function<void(int)> g=[&](int v){if(over)return;cur.push_back(v);o|=1ull<<v;if((int)cur.size()==N){
   // head and tail may not point at each other in neighbouring cells
   int h=cur[N-1]-cur[N-2],t=cur[0]-cur[1];bool face=(cur[N-1]+h==cur[0]&&t==-h);
   if(!face){id[K(cur)]=st.size();st.push_back(cur);oc.push_back(o);if(st.size()>30000)over=true;}}else for(int w:adj[v])if(!(o>>w&1))g(w);o&=~(1ull<<v);cur.pop_back();};
 for(int v=0;v<n;v++)if(v!=C)g(v);if(over||st.empty())return r;int m=st.size();vector<vector<int>> nx[2];nx[0].resize(m);nx[1].resize(m);
 for(int k=0;k<m;k++)for(int w:adj[st[k][N-1]])if(!(oc[k]>>w&1)){S y(st[k].begin()+1,st[k].end());y.push_back(w);auto t=id.find(K(y));if(t==id.end())continue;nx[1][k].push_back(t->second);nx[0][t->second].push_back(k);}
 vector<array<int,2>> d(m,{1<<29,1<<29});deque<pair<int,int>> q;for(int k=0;k<m;k++)if(!(oc[k]&in)){r.goals++;d[k]={1,1};q.push_back({k,0});q.push_back({k,1});}
 while(q.size()){auto[k,z]=q.front();q.pop_front();int dk=d[k][z];for(int t:nx[z][k])if(d[t][z]>dk){d[t][z]=dk;q.push_front({t,z});}if(d[k][1-z]>dk+1){d[k][1-z]=dk+1;q.push_back({k,1-z});}}
 for(int k=0;k<m;k++){int x=min(d[k][0],d[k][1]);if(x>=1<<29)continue;r.comp++;if(__builtin_popcountll(oc[k]&in)>=coil&&x>r.f){r.f=x;r.s=st[k];}}return r;}
int main(int c,char**a){W=atoi(a[1]);Hh=atoi(a[2]);n=W*Hh;double secs=atof(a[3]);mt19937 rg(atoi(a[4]));int N0=atoi(a[5]),N1=atoi(a[6]),coil=atoi(a[7]),want=atoi(a[8]);vector<pair<int,int>> ed;for(int y=0;y<Hh;y++)for(int x=0;x<W;x++){int u=y*W+x;if(x+1<W)ed.push_back({u,u+1});if(y+1<Hh)ed.push_back({u,u+W});}
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};set<string> seen;
 while(el()<secs){int N=N0+rg()%(N1-N0+1);int X=(rg()%(W-2))+W*(rg()%(Hh-2));vector<char> e(ed.size(),1);for(auto&z:e)z=rg()%100<75;auto sc=[&](const Ev&r,const vector<char>&e){return r.f<0?-1.:r.f+min(r.comp,800)/400.+0.05*count(e.begin(),e.end(),1);};Ev r=eval(e,ed,N,X,coil);double b=sc(r,e);int stale=0;
  while(stale<140&&el()<secs){auto f=e;int k=1+rg()%3;while(k--)f[rg()%f.size()]^=1;Ev s=eval(f,ed,N,X,coil);double v=sc(s,f);if(v>=b){if(v>b)stale=0;b=v;e=f;r=s;}else stale++;}
  if(r.f>=want){printf("%d comp %d goals %d N %d X %d edges %d start ",r.f,r.comp,r.goals,N,X,(int)count(e.begin(),e.end(),1));for(int v:r.s)printf("%d,",v);printf(" G ");for(size_t i=0;i<ed.size();i++)if(e[i]&&ed[i].first!=X+W+1&&ed[i].second!=X+W+1)printf("%d-%d ",ed[i].first,ed[i].second);puts("");fflush(stdout);}}}
