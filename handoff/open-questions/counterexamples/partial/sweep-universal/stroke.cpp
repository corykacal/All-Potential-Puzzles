// recount the stroke cost table from the prose. states 0..n-1, n-1 only goal, start 0.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
struct G{int n;vector<array<int,3>>e;}; // u,v,w
int n,H,K;
struct Graph{ // unit graph
 vector<vector<int>> adj; vector<char> fin; vector<int> ports; };
ll walks(Graph&g,int s,int B,bool pairs,vector<ll>*hist=nullptr){int N=g.adj.size();vector<ll>c(N),d(N);c[s]=1;ll tot=0;
 if(g.fin[s]) {if(hist)(*hist)[0]++;return 1;}
 for(int t=1;t<=B;t++){fill(d.begin(),d.end(),0);for(int v=0;v<N;v++)if(c[v]){if(pairs)d[v]+=c[v]*(ll)g.adj[v].size();for(int u:g.adj[v])d[u]+=c[v];}
  for(int v=0;v<N;v++)if(g.fin[v]){tot+=d[v];if(hist)(*hist)[t]+=d[v];d[v]=0;}swap(c,d);}return tot;}
int main(int a,char**b){n=atoi(b[1]);int loops=atoi(b[2]);H=atoi(b[3]);K=atoi(b[4]);int W=1,B=H*(K+W);
 vector<pair<int,int>>P;for(int u=0;u<n-1;u++)for(int v=0;v<n;v++)if(u!=v||loops)P.push_back({u,v});
 ll T=1;for(auto&p:P)T*=3;ll solv=0,rec=0,mu=0,mp=0,ms=0,raise1=0,raise2=0;
 for(ll c=0;c<T;c++){vector<array<int,3>>E;ll x=c;for(auto&p:P){int k=x%3;x/=3;if(k)E.push_back({p.first,p.second,k-1});}
  // directed records histogram by cost, stage H padded
  vector<vector<ll>>D(n,vector<ll>(H+1));D[0][0]=1;for(int h=0;h<H;h++){vector<vector<ll>>F(n,vector<ll>(H+1));F[n-1]=D[n-1];for(auto&e:E)for(int w=0;w+e[2]<=H;w++)F[e[1]][w+e[2]]+=D[e[0]][w];D=F;}
  ll r=0;for(ll y:D[n-1])r+=y;rec+=r;solv+=r>0;
  // plain
  Graph g;g.adj.resize(n*(H+1));g.fin.assign(n*(H+1),0);g.fin[n*H+n-1]=1;
  auto chain=[&](int u,int v,int p){int q=u;for(int i=1;i<p;i++){int z=g.adj.size();g.adj.push_back({});g.fin.push_back(0);g.adj[q].push_back(z);g.adj[z].push_back(q);q=z;}g.adj[q].push_back(v);g.adj[v].push_back(q);};
  for(int h=0;h<H;h++){for(auto&e:E)chain(h*n+e[0],(h+1)*n+e[1],K+e[2]);chain(h*n+n-1,(h+1)*n+n-1,K);}
  mu+=walks(g,0,B,false)!=r;mp+=walks(g,0,B,true)!=r;
  // settled
  g=Graph();map<array<int,3>,int>id;auto node=[&](int v,int h,int t){auto it=id.find({v,h,t});if(it!=id.end())return it->second;int z=g.adj.size();g.adj.push_back({});g.fin.push_back(0);id[{v,h,t}]=z;return z;};
  node(0,0,0);vector<pair<int,int>>cur={{0,0}};
  for(int h=0;h<H;h++){set<pair<int,int>>nx;for(auto&q:cur){if(q.first==n-1){int s=node(n-1,h,q.second),t=node(n-1,h+1,q.second+K);chain(s,t,K);nx.insert({n-1,q.second+K});}
    for(auto&e:E)if(e[0]==q.first){int s=node(e[0],h,q.second),t=node(e[1],h+1,q.second+K+e[2]);chain(s,t,K+e[2]);nx.insert({e[1],q.second+K+e[2]});}}cur.assign(nx.begin(),nx.end());}
  int f=g.adj.size();vector<int>fc; map<int,int> last; for(auto&q:cur)if(q.first==n-1){int s=node(n-1,H,q.second);if(q.second==B)g.fin[s]=1;else{int z=g.adj.size();g.adj.push_back({});g.fin.push_back(1);chain(s,z,B-q.second);last[q.second]=z;}}
  // histogram by final
  {int N=g.adj.size();vector<ll>c2(N);bool bad=false;for(int pr=0;pr<2;pr++){vector<ll>c1(N),d(N),h(N);c1[0]=1;if(!g.fin[0])for(int t=1;t<=B;t++){fill(d.begin(),d.end(),0);for(int v=0;v<N;v++)if(c1[v]){if(pr)d[v]+=c1[v]*(ll)g.adj[v].size();for(int u:g.adj[v])d[u]+=c1[v];}for(int v=0;v<N;v++)if(g.fin[v]){h[v]+=d[v];d[v]=0;}swap(c1,d);}
    for(auto&q:cur)if(q.first==n-1){int z=q.second==B?node(n-1,H,B):last[q.second];if(h[z]!=D[n-1][q.second-H*K])bad=true;}}
   ms+=bad;if(r){raise1+=walks(g,0,B+1,true)>r;raise2+=walks(g,0,B+2,false)>r;}}
 }
 printf("%d %d H%d K%d tables %lld solvable %lld records %lld unit %lld pairs %lld settled %lld; cap+1 extra %lld cap+2 extra %lld\n",n,loops,H,K,T,solv,rec,mu,mp,ms,raise1,raise2);}
