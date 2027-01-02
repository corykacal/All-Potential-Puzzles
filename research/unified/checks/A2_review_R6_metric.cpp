// Referee R6. Independent exact test of the one-reading four-point inequality.
//
// D(p,q) = inf over ALL continuous paths p->q of the total variation of a PL reading f on a simplicial complex X
// (any dimension), f integer valued at vertices. No Reeb graph, tree or component is used to compute D.
//
// Graph: one node (S,t) for every maximal simplex S and integer level t in f(S); one node (e,t) for every mesh edge e
// and integer level strictly inside f(e); one node per vertex. (S,t) -- its points at level t lie in a convex set, cost 0.
// (S,t) -- (S,t+1), cost 1. Zero-one breadth first search.
// Exactness. Upper bound: every step is a straight segment in S. Lower bound: psi(a)=distance to (S,f(a)), extended between
// integer levels by min(psi_t+f-t, psi_{t+1}+t+1-f), is well defined on shared faces (a face meeting level t has an edge or
// vertex node at level t), and in each simplex it is a 1-Lipschitz function of f. Hence V(f.gamma) >= |psi(end)-psi(start)|
// for every continuous gamma (split gamma at last exits from simplices).
//
// Build: g++ -O2 -std=c++17 -o metric review_R6_metric.cpp     Usage: ./metric seed   (single thread, about one minute)
//        ./metric - < complex.txt   prints a distance matrix, for cross-validation
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
struct Rng{ mt19937_64 g; Rng(ll s):g(s){} int operator()(int n){return (int)(g()%n);} double u(){return (g()>>11)*(1.0/9007199254740992.0);} };
struct Cx{ int nv=0; vector<vector<int>> S; };           // maximal simplices as sorted vertex lists
struct Solver{
  const Cx&X; vector<int> f; vector<array<int,2>> E; vector<vector<int>> SE,ES,VS; vector<int> smin,smax,emin,emax; vector<ll> so,eo; ll N;
  vector<int> dist;
  Solver(const Cx&x,const vector<int>&ff):X(x),f(ff){
    map<array<int,2>,int> id; int m=X.S.size(); SE.resize(m); VS.resize(X.nv);
    for(int s=0;s<m;s++){ auto&v=X.S[s]; for(int a:v) VS[a].push_back(s);
      for(size_t i=0;i<v.size();i++)for(size_t j=i+1;j<v.size();j++){ array<int,2>k={min(v[i],v[j]),max(v[i],v[j])};
        auto it=id.find(k); int e; if(it==id.end()){e=E.size(); id[k]=e; E.push_back(k); ES.push_back({});} else e=it->second;
        SE[s].push_back(e); ES[e].push_back(s);} }
    N=X.nv;
    for(int s=0;s<m;s++){ int lo=INT_MAX,hi=INT_MIN; for(int a:X.S[s]){lo=min(lo,f[a]);hi=max(hi,f[a]);} smin.push_back(lo);smax.push_back(hi); so.push_back(N); N+=hi-lo+1; }
    for(auto&e:E){ int lo=min(f[e[0]],f[e[1]]),hi=max(f[e[0]],f[e[1]]); emin.push_back(lo);emax.push_back(hi); eo.push_back(N); N+=max(0,hi-lo-1); }
  }
  // decode tables
  vector<int> own; // for nodes >= nv : simplex index or ~edge index
  void prep(){ own.assign(N,0); for(size_t s=0;s<X.S.size();s++) for(ll i=so[s];i<=so[s]+smax[s]-smin[s];i++) own[i]=s;
    for(size_t e=0;e<E.size();e++) for(ll i=eo[e];i<eo[e]+max(0,emax[e]-emin[e]-1);i++) own[i]=~(int)e; dist.resize(N);}
  void run(int src){
    fill(dist.begin(),dist.end(),INT_MAX); deque<pair<int,ll>> q; dist[src]=0; q.push_back({0,src});
    auto relax=[&](ll y,int d,int w){ if(d+w<dist[y]){dist[y]=d+w; if(w) q.push_back({d+w,y}); else q.push_front({d,y});} };
    while(!q.empty()){ auto [d,x]=q.front(); q.pop_front(); if(d>dist[x]) continue;
      if(x<X.nv){ for(int s:VS[x]) relax(so[s]+f[x]-smin[s],d,0); continue; }
      int o=own[x];
      if(o>=0){ int s=o; int t=smin[s]+(int)(x-so[s]); if(t>smin[s]) relax(x-1,d,1); if(t<smax[s]) relax(x+1,d,1);
        for(int a:X.S[s]) if(f[a]==t) relax(a,d,0);
        for(int e:SE[s]) if(emin[e]<t&&t<emax[e]) relax(eo[e]+t-emin[e]-1,d,0);
      } else { int e=~o; int t=emin[e]+1+(int)(x-eo[e]); for(int s:ES[e]) relax(so[s]+t-smin[s],d,0); }
    }
  }
  // first Betti number of the Reeb graph, computed separately by union-find, only as a cross-check
  int reebBetti(){
    vector<ll> p(N); iota(p.begin(),p.end(),0LL); function<ll(ll)> F=[&](ll x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;};
    for(size_t s=0;s<X.S.size();s++) for(int t=smin[s];t<=smax[s];t++){ ll c=so[s]+t-smin[s];
      for(int a:X.S[s]) if(f[a]==t) p[F(a)]=F(c); for(int e:SE[s]) if(emin[e]<t&&t<emax[e]) p[F(eo[e]+t-emin[e]-1)]=F(c);}
    ll V=0; for(ll i=0;i<N;i++) V+=F(i)==i;
    map<pair<int,int>,int> sid; vector<int> q; function<int(int)> G=[&](int x){while(q[x]!=x){q[x]=q[q[x]];x=q[x];}return x;};
    vector<int> base; int c=0; for(size_t s=0;s<X.S.size();s++){ base.push_back(c); c+=smax[s]-smin[s]; } q.resize(c); iota(q.begin(),q.end(),0);
    for(size_t e=0;e<E.size();e++) for(int t=emin[e];t<emax[e];t++) for(size_t i=1;i<ES[e].size();i++){ int a=ES[e][0],b=ES[e][i]; q[G(base[a]+t-smin[a])]=G(base[b]+t-smin[b]); }
    ll Ed=0; for(int i=0;i<c;i++) Ed+=G(i)==i; return (int)(Ed-V+1);
  }
};
// ---------- complexes ----------
typedef function<int(int,int)> Id;
Cx quotientGrid(int n,int m,Id id,Rng&r,bool rnd){ Cx X; map<int,int> ren; auto R=[&](int i,int j){int k=id(i,j); auto it=ren.find(k); if(it!=ren.end())return it->second; int v=ren.size(); ren[k]=v; return v;};
  for(int i=0;i<n;i++)for(int j=0;j<m;j++){ int a=R(i,j),b=R(i+1,j),c=R(i+1,j+1),d=R(i,j+1);
    if(rnd&&r(2)){ X.S.push_back({a,b,d}); X.S.push_back({b,c,d}); } else { X.S.push_back({a,b,c}); X.S.push_back({a,c,d}); } }
  X.nv=ren.size(); return X; }
bool closedOrBounded(const Cx&X,int&chi,int&bd){ map<array<int,2>,int> c; for(auto&s:X.S){ if(s[0]==s[1]||s[1]==s[2]||s[0]==s[2])return false; for(int i=0;i<3;i++){int a=s[i],b=s[(i+1)%3]; c[{min(a,b),max(a,b)}]++;}}
  bd=0; for(auto&k:c){ if(k.second>2)return false; bd+=k.second==1; } chi=X.nv-(int)c.size()+(int)X.S.size(); return true; }
void flips(Cx&X,int times,Rng&r){ // random edge flips keep a simplicial disc a simplicial disc
  map<array<int,2>,vector<int>> inc; auto key=[](int a,int b){return array<int,2>{min(a,b),max(a,b)};};
  for(int s=0;s<(int)X.S.size();s++)for(int i=0;i<3;i++) inc[key(X.S[s][i],X.S[s][(i+1)%3])].push_back(s);
  for(int k=0;k<times;k++){ int s=r(X.S.size()),i=r(3); int a=X.S[s][i],b=X.S[s][(i+1)%3],c=X.S[s][(i+2)%3]; auto it=inc.find(key(a,b)); if(it->second.size()!=2)continue;
    int o=it->second[0]==s?it->second[1]:it->second[0]; int d=-1; for(int x:X.S[o]) if(x!=a&&x!=b) d=x; if(d==c||inc.count(key(c,d)))continue;
    for(int q:{s,o})for(int z=0;z<3;z++){auto kk=key(X.S[q][z],X.S[q][(z+1)%3]); auto&v=inc[kk]; v.erase(find(v.begin(),v.end(),q)); if(v.empty())inc.erase(kk);}
    X.S[s]={a,c,d}; X.S[o]={b,c,d};
    for(int q:{s,o})for(int z=0;z<3;z++) inc[key(X.S[q][z],X.S[q][(z+1)%3])].push_back(q); } }
Cx kuhn(int n,bool solidTorus){ Cx X; int m=n+1; auto id=[&](int i,int j,int k){ if(solidTorus) k%=n; return (i*m+j)*m+k;}; int p[3]={0,1,2}; vector<vector<int>> S;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){ int q[3]={0,1,2}; do{ int c[3]={i,j,k}; vector<int> s={id(c[0],c[1],c[2])}; for(int z=0;z<3;z++){c[q[z]]++; s.push_back(id(c[0],c[1],c[2]));} S.push_back(s);}while(next_permutation(q,q+3)); }
  map<int,int> ren; for(auto&s:S)for(int&x:s){auto it=ren.find(x); if(it==ren.end()){int v=ren.size();ren[x]=v;x=v;} else x=it->second;} X.S=S; X.nv=ren.size(); (void)p; return X; }
// ---------- readings ----------
vector<int> reading(const Cx&X,int kind,Rng&r){ int n=X.nv; vector<int> f(n);
  if(kind<4){ int R[4]={2,6,40,1000}; for(int&x:f)x=r(R[kind]+1); return f; }
  if(kind==4){ iota(f.begin(),f.end(),0); for(int i=n-1;i>0;i--)swap(f[i],f[r(i+1)]); return f; }
  // kind 5,6: smoothed noise along mesh edges, then rounded (long level curves, plateaus)
  vector<double> g(n); for(double&x:g)x=r.u(); int it=kind==5?6:60; vector<vector<int>> nb(n); for(auto&s:X.S)for(int a:s)for(int b:s)if(a!=b)nb[a].push_back(b);
  for(int k=0;k<it;k++){ vector<double> h(n); for(int i=0;i<n;i++){double s=g[i];for(int b:nb[i])s+=g[b];h[i]=s/(1+nb[i].size());} g=h; }
  double lo=*min_element(g.begin(),g.end()),hi=*max_element(g.begin(),g.end()); for(int i=0;i<n;i++) f[i]=(int)floor((g[i]-lo)/(hi-lo+1e-15)*120); return f; }
int fromStdin(){ // nv m; m triangles; nv readings; K; K points.  Prints the K x K matrix D (used for cross-validation)
  Cx X; int m,K; if(!(cin>>X.nv>>m)) return 1; X.S.assign(m,vector<int>(3)); for(auto&t:X.S)for(int&x:t)cin>>x; vector<int> f(X.nv); for(int&x:f)cin>>x; cin>>K; vector<int> P(K); for(int&x:P)cin>>x;
  Solver s(X,f); s.prep(); for(int a:P){ s.run(a); for(int b:P) printf("%d ",s.dist[b]); puts(""); } return 0; }
int main(int argc,char**argv){ if(argc>1&&string(argv[1])=="-") return fromStdin(); ll seed=argc>1?atoll(argv[1]):1; Rng r(seed); const char*kn[7]={"iid 0..2","iid 0..6","iid 0..40","iid 0..1000","permutation","smooth(6)","smooth(60)"};
  struct Job{string name; int b1; function<Cx()> make; int trials; vector<int> kinds;}; vector<Job> J;
  auto disc=[&](int n,int fl){ return [&r,n,fl](){ Cx X=quotientGrid(n,n,[n](int i,int j){return i*(n+1)+j;},r,true); if(fl) flips(X,20*n*n,r); int c,b; assert(closedOrBounded(X,c,b)&&c==1&&b==4*n); return X;}; };
  J.push_back({"disc 60x60 random diagonals",0,disc(60,0),3,{0,1,2,5,6}});
  J.push_back({"disc 60x60 random flips",0,disc(60,1),3,{0,1,2,5,6}});
  J.push_back({"disc 30x30 random flips",0,disc(30,1),2,{3,4}});
  J.push_back({"disc 120x120 random flips",0,disc(120,1),1,{2,5,6}});
  J.push_back({"disc 7x7 random flips",0,disc(7,1),120,{0,1,2,4}});
  J.push_back({"sphere",0,[&](){ Cx B=kuhn(12,false),X; map<vector<int>,int> c; // boundary of the triangulated cube
      for(auto&s:B.S)for(int i=0;i<4;i++){vector<int> t;for(int z=0;z<4;z++)if(z!=i)t.push_back(s[z]);sort(t.begin(),t.end());c[t]++;} map<int,int> ren;
      for(auto&k:c)if(k.second==1){vector<int> t=k.first;for(int&x:t){auto it=ren.find(x);if(it==ren.end()){int v=ren.size();ren[x]=v;x=v;}else x=it->second;}X.S.push_back(t);} X.nv=ren.size();
      int h,b; assert(closedOrBounded(X,h,b)&&h==2&&b==0); return X;},6,{1,2,4,5,6}});
  J.push_back({"solid cube (3-dimensional)",0,[&](){return kuhn(9,false);},6,{0,1,2,5,6}});
  J.push_back({"pseudo-projective plane, pi1=Z/3",0,[&](){ // disc 24x24 with boundary circle wrapped three times
      int n=24; auto pos=[n](int i,int j)->int{ if(j==0)return i; if(i==n)return n+j; if(j==n)return 2*n+(n-i); if(i==0)return 3*n+(n-j); return -1;};
      Cx X=quotientGrid(n,n,[n,pos](int i,int j){int p=pos(i,j); return p<0? i*(n+1)+j : 1000000+(p%(4*n/3));},r,false);
      map<array<int,2>,int> c; for(auto&s:X.S)for(int i=0;i<3;i++){int a=s[i],b=s[(i+1)%3];assert(a!=b);c[{min(a,b),max(a,b)}]++;} int three=0; for(auto&k:c){assert(k.second==2||k.second==3);three+=k.second==3;}
      assert(three==4*n/3&&X.nv-(int)c.size()+(int)X.S.size()==1); return X;},8,{0,1,2,5,6}});
  J.push_back({"projective plane, pi1=Z/2",0,[&](){ const int n=10,m=n+1; Cx X; map<vector<int>,int> c; // antipodal quotient of the boundary of the triangulated cube
      for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){ int q[3]={0,1,2}; do{ int y[3]={i,j,k}; vector<int> s={(y[0]*m+y[1])*m+y[2]}; for(int z=0;z<3;z++){y[q[z]]++; s.push_back((y[0]*m+y[1])*m+y[2]);}
        for(int u=0;u<4;u++){vector<int> t;for(int z=0;z<4;z++)if(z!=u)t.push_back(s[z]);sort(t.begin(),t.end());c[t]++;} }while(next_permutation(q,q+3)); }
      map<int,int> ren; set<vector<int>> T; for(auto&k:c)if(k.second==1){vector<int> t=k.first;for(int&x:t)x=min(x,m*m*m-1-x);sort(t.begin(),t.end());T.insert(t);}
      for(auto t:T){for(int&x:t){auto it=ren.find(x);if(it==ren.end()){int v=ren.size();ren[x]=v;x=v;}else x=it->second;}X.S.push_back(t);} X.nv=ren.size();
      int h,b; assert((int)X.S.size()==6*n*n&&closedOrBounded(X,h,b)&&b==0&&h==1); return X;},8,{0,1,2,5,6}});   // closed surface with Euler characteristic 1
  J.push_back({"annulus (control)",1,[&](){int n=24; Cx X=quotientGrid(n,n,[n](int i,int j){return (i%n)*(n+1)+j;},r,true); int c,b; assert(closedOrBounded(X,c,b)&&c==0&&b==2*n); return X;},8,{1,2,5,6}});
  J.push_back({"Moebius band (control)",1,[&](){int n=24; Cx X=quotientGrid(n,n,[n](int i,int j){ if(i==n){i=0;j=n-j;} return i*(n+1)+j;},r,false); int c,b; assert(closedOrBounded(X,c,b)&&c==0&&b==2*n); return X;},8,{1,2,5,6}});
  J.push_back({"torus (control)",2,[&](){int n=24; Cx X=quotientGrid(n,n,[n](int i,int j){return (i%n)*n+(j%n);},r,true); int c,b; assert(closedOrBounded(X,c,b)&&c==0&&b==0); return X;},8,{1,2,5,6}});
  J.push_back({"solid torus (control, 3-dim)",1,[&](){return kuhn(8,true);},8,{1,2,5,6}});
  printf("%-36s %-12s %3s %6s %8s %9s %12s %9s %9s\n","complex","reading","b1","trials","triangs","nodes","quadruples","violating","max excess");
  ll totalQ=0;
  for(auto&j:J) for(int k:j.kinds){ ll Q=0,bad=0,nod=0,tr=0; int worst=0; int rb=0; 
      for(int t=0;t<j.trials;t++){ Cx X=j.make(); auto f=reading(X,k,r); Solver s(X,f); s.prep(); nod=max(nod,s.N); tr=X.S.size(); rb=max(rb,s.reebBetti());
        int K=X.nv>6000?16:26; vector<int> P; while((int)P.size()<K){int v=r(X.nv); if(find(P.begin(),P.end(),v)==P.end())P.push_back(v);} vector<vector<int>> D(K,vector<int>(K));
        for(int a=0;a<K;a++){ s.run(P[a]); for(int b=0;b<K;b++){ D[a][b]=s.dist[P[b]]; assert(D[a][b]<INT_MAX); assert(D[a][b]>=abs(f[P[a]]-f[P[b]])); } }
        for(int a=0;a<K;a++)for(int b=0;b<a;b++){ assert(D[a][b]==D[b][a]); for(int c=0;c<b;c++)for(int d=0;d<c;d++){ int x[3]={D[a][b]+D[c][d],D[a][c]+D[b][d],D[a][d]+D[b][c]}; sort(x,x+3); Q++; if(x[2]!=x[1]){bad++; worst=max(worst,x[2]-x[1]);} } } }
      totalQ+=Q; printf("%-36s %-12s %3d %6d %8lld %9lld %12lld %9lld %9d   Reeb b1 max %d\n",j.name.c_str(),kn[k],j.b1,j.trials,tr,nod,Q,bad,worst,rb); fflush(stdout);
      if(j.b1==0) assert(bad==0&&rb==0); }
  printf("quadruples tested %lld; every complex with b1=0 satisfied the four-point condition exactly\n",totalQ);
}
