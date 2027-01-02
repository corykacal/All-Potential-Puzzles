// The tilt cube: three balls in three mazes on three faces of one cube that meet
// at a corner, all driven by the same tips. Census, hill climb and measurements.
//
//   g++ -O2 -std=c++17 -o tilt_cube lab/tilt_cube.cpp
//   ./tilt_cube census N KINDS [part parts]  every spanning tree maze of N by N cells
//   ./tilt_cube climb N KINDS seconds seed   long shortest solutions by hill climbing
//   ./tilt_cube rate < cubes.txt             generated cubes, one per line
//
// KINDS adds 1 for tips, 2 for deep leans, 4 for light leans. Side 2a+1 is the
// positive side of axis a. Maze a lies on that side, its columns run along axis
// a+1 and its rows along axis a+2. The start stands on side 4 with every ball in
// the last cell. This model shares no code with classics/tiltcube/tiltcube.js.
#include <bits/stdc++.h>
using namespace std;
typedef vector<unsigned char> Maze;        // open directions: 1 column-, 2 column+, 4 row-, 8 row+
static int way(int a,int s){ return (s>>1)==(a+1)%3 ? (s&1) : 2+(s&1); }
struct Table {                             // where ball a stops when side d gives way to side e
  vector<unsigned char> t; int N=0;
  Table(){}
  Table(int n,const Maze&m,int a):t(36*n*n),N(n*n){
    auto go=[&](int c,int w){ return c+(w<2?(w&1?1:-1):(w&1?n:-n)); };
    for(int d=0;d<6;d++)for(int e=0;e<6;e++)if(d>>1!=e>>1)for(int c0=0;c0<N;c0++){
      int c=c0;
      if(e>>1!=a){
        int E=way(a,e);
        if(d>>1==a) while(m[c]>>E&1) c=go(c,E);
        else { int D=way(a,d); for(;;){ if(m[c]>>D&1)c=go(c,D); else if(m[c]>>E&1)c=go(c,E); else break; } }
      }
      t[(d*6+e)*N+c0]=c;
    }
  }
  int operator()(int d,int e,int c)const{ return t[(d*6+e)*N+c]; }
};
static vector<Maze> trees(int n){
  int N=n*n; vector<array<int,3>> E;
  for(int c=0;c<N;c++){ if(c%n<n-1)E.push_back({c,c+1,0}); if(c<N-n)E.push_back({c,c+n,1}); }
  vector<Maze> out; Maze m(N,0); vector<int> r(N); iota(r.begin(),r.end(),0);
  function<void(int,int,vector<int>)> f=[&](int i,int k,vector<int> r){
    if(k==N-1){ out.push_back(m); return; }
    if((int)E.size()-i<N-1-k) return;
    auto [u,v,w]=E[i];
    if(r[u]!=r[v]){ auto q=r; for(int&x:q) if(x==r[v]) x=r[u];
      m[u]|=w?8:2; m[v]|=w?4:1; f(i+1,k+1,q); m[u]&=~(w?8:2); m[v]&=~(w?4:1); }
    f(i+1,k,r);
  };
  f(0,0,r); return out;
}
static bool starts(int n,const Maze&m,int a){ return a==2 || !(m[n*n-1]>>way(a,4)&1); } // the start holds its ball

struct Graph {                             // every position reachable from the start
  int N,tot; vector<int> id,key,dist; vector<int> out; int deg=0;
  Graph(int N):N(N),tot(6*N*N*N),id(tot,-1){}
  int pack(int s,int a,int b,int c)const{ return s+6*(a+N*(b+N*c)); }
  void build(const Table*T,int kinds){
    for(int k:key) id[k]=-1;
    key.clear(); dist.clear(); out.clear(); deg=4*__builtin_popcount(kinds);
    auto see=[&](int k,int d){ if(id[k]<0){ id[k]=key.size(); key.push_back(k); dist.push_back(d); } out.push_back(id[k]); };
    id[pack(4,N-1,N-1,N-1)]=0; key.push_back(pack(4,N-1,N-1,N-1)); dist.push_back(0);
    for(size_t i=0;i<key.size();i++){
      int k=key[i],s=k%6,r=k/6,p[3]={r%N,r/N%N,r/N/N},d=dist[i]+1;
      for(int e=0;e<6;e++)if(e>>1!=s>>1){
        int q[3]={T[0](s,e,p[0]),T[1](s,e,p[1]),T[2](s,e,p[2])};
        if(kinds&1) see(pack(e,q[0],q[1],q[2]),d);
        if(kinds&2) see(pack(s,q[0],q[1],q[2]),d);
        if(kinds&4){ int f=3-(s>>1)-(e>>1),w[3]={p[0],p[1],p[2]}; w[f]=q[f]; see(pack(s,w[0],w[1],w[2]),d); }
      }
    }
  }
  int home(int i,const int*h)const{ int r=key[i]/6; return (r%N==h[0])|(r/N%N==h[1])<<1|(r/N/N==h[2])<<2; }
  // Fewest times a ball leaves its target on the way to a win. -1 without a win.
  int departures(const int*h,vector<int>&D,vector<vector<int>>&B)const{
    D.assign(key.size(),1<<29); for(auto&b:B)b.clear();
    if(B.empty())B.resize(1);
    vector<unsigned char> H(key.size()); for(size_t i=0;i<key.size();i++)H[i]=home(i,h);
    D[0]=0; B[0].push_back(0);
    for(size_t c=0;c<B.size();c++)for(size_t x=0;x<B[c].size();x++){
      int i=B[c][x]; if(D[i]!=(int)c)continue; if(H[i]==7)return c;
      for(int j=0;j<deg;j++){ int y=out[i*deg+j],v=c+__builtin_popcount(H[i]&~H[y]);
        if(v<D[y]){ D[y]=v; if((int)B.size()<=v)B.resize(v+1); B[v].push_back(y); } }
    }
    return -1;
  }
};
// One ball alone. Allowed sides are the bits of Z. Light leans pull it only when
// neither side belongs to its own axis. tips=true leaves light leans out.
static vector<char> alone(const Table&T,int x,int Z,int from,bool light){
  int N=T.N; vector<char> s(6*N,0); vector<int> q={from}; s[from]=1;
  for(size_t i=0;i<q.size();i++){ int d=q[i]%6,c=q[i]/6;
    for(int e=0;e<6;e++)if(e>>1!=d>>1){ int y=T(d,e,c); auto add=[&](int k){ if(!s[k]){ s[k]=1; q.push_back(k); } };
      if(Z>>e&1)add(e+6*y); if(light && d>>1!=x && e>>1!=x)add(d+6*y); } }
  return s;
}
// Fewest pulls that bring ball x home when nothing else matters. Moves whose
// target side belongs to axis x do not pull it and cost nothing.
static vector<int> pulls(const Table&T,int x,int from,int kinds){
  int N=T.N; vector<int> D(6*N,1<<29); deque<int> q={from}; D[from]=0;
  while(!q.empty()){ int k=q.front(); q.pop_front(); int d=k%6,c=k/6,v=D[k];
    for(int e=0;e<6;e++)if(e>>1!=d>>1){ int y=T(d,e,c),w=e>>1!=x;
      auto add=[&](int k2,int w){ if(v+w<D[k2]){ D[k2]=v+w; if(w)q.push_back(k2); else q.push_front(k2); } };
      if(kinds&1)add(e+6*y,w); if(kinds&2)add(d+6*y,w); if((kinds&4)&&d>>1!=x&&e>>1!=x)add(d+6*y,1); } }
  return D;
}
static string show(const Maze&m){ string s; int n=m.size(); for(int c=0;c<n;c++) s+=char('0'+((m[c]>>1&1)|(m[c]>>3&1)<<1)); return s; }

static int census(int n,int kinds,int part,int parts){
  int N=n*n; auto tr=trees(n); vector<vector<Maze>> M(3); vector<vector<Table>> T(3);
  for(auto&m:tr)for(int a=0;a<3;a++)if(starts(n,m,a)){ M[a].push_back(m); T[a].push_back(Table(n,m,a)); }
  bool light=kinds&4;
  // Cells that ball a can reach alone from the start, and cells it reaches from every settled place within Z.
  vector<vector<vector<char>>> A(3); vector<vector<map<int,vector<char>>>> R(3);
  for(int a=0;a<3;a++){ R[a].resize(M[a].size()); for(auto&t:T[a])A[a].push_back(alone(t,a,63,4+6*(N-1),light)); }
  auto sure=[&](int x,int i,int Z)->vector<char>&{
    auto it=R[x][i].find(Z); if(it!=R[x][i].end())return it->second;
    vector<char> ok(6*N,1); bool any=false;
    for(int d=0;d<6;d++)if(Z>>d&1)for(int c=0;c<N;c++){
      if(d>>1!=x && (M[x][i][c]>>way(x,d)&1))continue;
      auto s=alone(T[x][i],x,Z,d+6*c,light); any=true; for(int k=0;k<6*N;k++)ok[k]&=s[k]; }
    if(!any)fill(ok.begin(),ok.end(),0);
    return R[x][i].emplace(Z,ok).first->second; };
  Graph G(N); long cubes=0,all=0,stat=0,single=0,reach=0,staged=0,wrong=0,dist[64]={},dep[32]={},longest=-1,anyGoal[64]={}; string rec,recDep; int most=-1;
  vector<int> D; vector<vector<int>> B; size_t cnt=0;
  vector<int> best(N*N*N);
  for(size_t i=0;i<M[0].size();i++)for(size_t j=0;j<M[1].size();j++)for(size_t k=0;k<M[2].size();k++){
    if((int)(cnt++%parts)!=part)continue;
    Table t[3]={T[0][i],T[1][j],T[2][k]}; const Maze*m[3]={&M[0][i],&M[1][j],&M[2][k]}; int id[3]={(int)i,(int)j,(int)k};
    G.build(t,kinds); cubes++;
    fill(best.begin(),best.end(),-1);
    for(size_t x=0;x<G.key.size();x++){ int r=G.key[x]/6; if(best[r]<0)best[r]=G.dist[x]; }
    for(int h=0;h<N*N*N;h++){
      int H[3]={h%N,h/N%N,h/N/N}; if(best[h]>=0){ anyGoal[best[h]]++; if(best[h]>longest){ longest=best[h]; rec=show(*m[0])+" "+show(*m[1])+" "+show(*m[2])+" "+to_string(H[0])+" "+to_string(H[1])+" "+to_string(H[2]); } }
      if(H[0]==N-1||H[1]==N-1||H[2]==N-1)continue;      // a ball that starts at home is left out below
      all++;
      auto shut=[&](int a,int s){ return !((*m[a])[H[a]]>>way(a,s)&1); };
      bool st=false,si=false;
      for(int s=0;s<6;s++){ int x=s>>1,y=(x+1)%3,z=(x+2)%3; if(shut(y,s)&&shut(z,s)){ st=true; bool w=true; for(int a=0;a<3;a++)w&=A[a][id[a]][s+6*H[a]]; si|=w; } }
      stat+=st; single+=si; bool can=best[h]>=0; if(can&&!si){ puts("contradiction"); return 1; }
      int keep[3]; for(int a=0;a<3;a++){ keep[a]=3<<(2*a); for(int s=0;s<6;s++)if(s>>1!=a&&shut(a,s))keep[a]|=1<<s; }
      auto parks=[&](int a,int Z){ if(!Z)return false; auto&v=sure(a,id[a],Z); for(int s=0;s<6;s++)if(v[s+6*H[a]])return true; return false; };
      bool plan=false;
      if(st)for(int a=0;a<3&&!plan;a++)if(parks(a,63))for(int b=0;b<3&&!plan;b++)if(b!=a&&parks(b,keep[a]))plan=parks(3-a-b,keep[a]&keep[b]);
      staged+=plan; wrong+=plan&&!can; if(!can)continue;
      reach++; dist[best[h]]++; int q=G.departures(H,D,B); dep[q]++;
      if(q>most){ most=q; recDep=show(*m[0])+" "+show(*m[1])+" "+show(*m[2])+" "+to_string(H[0])+" "+to_string(H[1])+" "+to_string(H[2]); }
    }
  }
  printf("n %d kinds %d part %d/%d cubes %ld\n",n,kinds,part,parts,cubes);
  printf("longest %ld %s\n",longest,rec.c_str()); printf("goals_by_length"); for(int i=0;i<=longest;i++)printf(" %ld",anyGoal[i]); puts("");
  printf("goals_off_start %ld resting %ld alone %ld reachable %ld staged %ld wrong %ld\n",all,stat,single,reach,staged,wrong);
  printf("departures"); for(int i=0;i<=most;i++)printf(" %ld",dep[i]); printf("\nmost_departures %d %s\n",most,recDep.c_str());
  return 0;
}
static Maze wilson(int n,mt19937&R){ // a random tree by random edge order
  int N=n*n; vector<array<int,3>> E; for(int c=0;c<N;c++){ if(c%n<n-1)E.push_back({c,c+1,0}); if(c<N-n)E.push_back({c,c+n,1}); }
  shuffle(E.begin(),E.end(),R); vector<int> r(N); iota(r.begin(),r.end(),0); function<int(int)> f=[&](int x){ return r[x]==x?x:r[x]=f(r[x]); };
  Maze m(N,0); for(auto[u,v,w]:E)if(f(u)!=f(v)){ r[f(u)]=f(v); m[u]|=w?8:2; m[v]|=w?4:1; } return m;
}
static Maze mutate(int n,const Maze&m,mt19937&R){ // open one wall and close another passage on the loop
  int N=n*n; Maze o=m; for(;;){ int u=R()%N,w=R()%2; if(w?u>=N-n:u%n==n-1)continue; if(o[u]>>(w?3:1)&1)continue; int v=u+(w?n:1);
    vector<int> from(N,-1); from[u]=u; vector<int> q={u}; for(size_t i=0;i<q.size();i++){ int c=q[i]; int nb[4]={c-1,c+1,c-n,c+n}; for(int k=0;k<4;k++)if(o[c]>>k&1&&from[nb[k]]<0){ from[nb[k]]=c; q.push_back(nb[k]); } }
    vector<int> p; for(int c=v;c!=u;c=from[c])p.push_back(c); int b=p[R()%p.size()],a=from[b]; int k=b==a-1?0:b==a+1?1:b==a-n?2:3;
    o[a]&=~(1<<k); o[b]&=~(1<<(k^1)); o[u]|=w?8:2; o[v]|=w?4:1; return o; }
}
static int climb(int n,int kinds,double secs,int seed){
  int N=n*n; mt19937 R(seed); Graph G(N); auto t0=chrono::steady_clock::now(); int best=-1; string rec;
  auto time=[&]{ return chrono::duration<double>(chrono::steady_clock::now()-t0).count(); };
  auto score=[&](Maze*m,int*far){ Table t[3]={Table(n,m[0],0),Table(n,m[1],1),Table(n,m[2],2)}; G.build(t,kinds);
    static vector<int> b; b.assign(N*N*N,0); int s=0,w=0; for(size_t x=0;x<G.key.size();x++){ int r=G.key[x]/6; if(!b[r]){ b[r]=1; if(G.dist[x]>s){ s=G.dist[x]; w=1; *far=r; } else if(G.dist[x]==s)w++; } } return s*1000-min(w,999); };
  while(time()<secs){ Maze m[3]; for(int a=0;a<3;a++)do m[a]=wilson(n,R); while(!starts(n,m[a],a));
    int f=0,s=score(m,&f); for(int still=0;still<(n<4?400:n<5?900:500)&&time()<secs;still++){ int a=R()%3; Maze old=m[a]; m[a]=mutate(n,m[a],R); if(R()%3==0){ int b=R()%3; Maze o2=m[b]; m[b]=mutate(n,m[b],R); if(!starts(n,m[b],b))m[b]=o2; }
      Maze keep=m[a]; if(!starts(n,m[a],a)){ m[a]=old; continue; } int g=0,q=score(m,&g); if(q>=s){ if(q>s)still=0; s=q; f=g; if((s+999)/1000>best){ best=(s+999)/1000; rec=show(m[0])+" "+show(m[1])+" "+show(m[2])+" "+to_string(f%N)+" "+to_string(f/N%N)+" "+to_string(f/N/N); printf("%.0fs %d %s\n",time(),best,rec.c_str()); fflush(stdout); } } else m[a]=old; }
  }
  printf("climb n %d kinds %d seed %d best %d %s\n",n,kinds,seed,best,rec.c_str()); return 0;
}
static int rate(){ // length seed shortest steady maze maze maze home home home ...
  string line; while(getline(cin,line)){ stringstream s(line); int L,seed,d0,st; string a[3]; int h[3]; s>>L>>seed>>d0>>st>>a[0]>>a[1]>>a[2]>>h[0]>>h[1]>>h[2]; if(!s)continue;
    int N=a[0].size(),n=lround(sqrt(N)); Table t[3]; Maze m[3]; for(int f=0;f<3;f++){ m[f]=Maze(N,0); for(int c=0;c<N;c++){ int b=a[f][c]-'0'; if(b&1)m[f][c]|=2,m[f][c+1]|=1; if(b&2)m[f][c]|=8,m[f][c+n]|=4; } t[f]=Table(n,m[f],f); }
    Graph G(N); int sh[2],dp[2],half=0,worst=0; size_t size=0; double hit=0,careful=0;
    for(int z=0;z<2;z++){ int kinds=z?1:7; G.build(t,kinds); sh[z]=-1; for(size_t x=0;x<G.key.size();x++)if(G.home(x,h)==7){ sh[z]=G.dist[x]; break; } vector<int> D; vector<vector<int>> B; dp[z]=G.departures(h,D,B);
      if(!z){ size=G.key.size(); mt19937 R(seed*1000+L); int T0=400,cap=20000; for(int w=0;w<2;w++){ double sum=0; for(int q=0;q<T0;q++){ int i=0,k=0; for(;k<cap&&G.home(i,h)!=7;k++){ int y=G.out[i*G.deg+R()%G.deg]; if(w&&R()%20)for(int z2=0;z2<12&&(G.home(i,h)&~G.home(y,h));z2++)y=G.out[i*G.deg+R()%G.deg]; i=y; } sum+=k; } (w?careful:hit)=sum/T0; } } }
    int ends[3]={1<<29,1<<29,1<<29}; for(int f=0;f<3;f++){ auto P=pulls(t[f],f,4+6*(N-1),7); for(int e=0;e<6;e++)ends[f]=min(ends[f],P[e+6*h[f]]); half+=ends[f]; }
    printf("%d %d shortest %d stored %d tips %d departures %d tips_departures %d alone %d %d %d half %d states %zu random %.0f careful %.0f\n",L,seed,sh[0],d0,sh[1],dp[0],dp[1],ends[0],ends[1],ends[2],(half+1)/2,size,hit,careful); fflush(stdout); }
  return 0;
}
int main_old(int c,char**v){ string m=c>1?v[1]:"";
  if(m=="census")return census(atoi(v[2]),atoi(v[3]),c>4?atoi(v[4]):0,c>5?atoi(v[5]):1);
  if(m=="climb")return climb(atoi(v[2]),atoi(v[3]),atof(v[4]),atoi(v[5]));
  if(m=="rate")return rate();
  puts("census N KINDS | climb N KINDS seconds seed | rate < cubes.txt"); }
