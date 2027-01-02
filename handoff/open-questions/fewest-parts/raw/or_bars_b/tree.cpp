// Tree of edge-minimal frames ("weak locks") by un-eliminating bars with two off positions.
// usage: tree MODE ...   see main
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u32; typedef uint64_t u64;
struct G{ int k; int len[14]; int st[14]; int T; u32 adj[32]; int bar[32];
  void fix(){T=0;for(int i=0;i<k;i++){st[i]=T;for(int a=0;a<len[i];a++)bar[T++]=i;}} 
  u32 barmask(int i)const{return ((1u<<len[i])-1)<<st[i];} };
// is there a transversal avoiding adjacency
static bool trans(const G&g,int skip,u32 dead){ // DFS with smallest remaining domain
  int bi=-1,bc=99; 
  static thread_local int used; 
  struct R{ static bool go(const G&g,u32 done,u32 dead){ int bi=-1,bc=99; for(int i=0;i<g.k;i++) if(!(done>>i&1)){ int c=__builtin_popcount(g.barmask(i)&~dead); if(c<bc){bc=c;bi=i;} }
      if(bi<0)return true; if(bc==0)return false; u32 m=g.barmask(bi)&~dead; while(m){int v=__builtin_ctz(m);m&=m-1; if(go(g,done|1u<<bi,dead|g.adj[v]))return true;} return false; } };
  (void)bi;(void)bc;(void)used; return R::go(g,skip>=0?1u<<skip:0,dead); }
// walk for f: component of transversals of others in which every other bar reaches its top.
static vector<int> q; static vector<u32> posev; static vector<int> vis; static int stampc=0;
static bool walk(const G&g,int f){
  int mul[14],ord[14],n=0; int sz=1; for(int i=0;i<g.k;i++) if(i!=f){ord[n]=i;mul[n]=sz;sz*=g.len[i];n++;}
  if((int)vis.size()<sz){vis.assign(sz,0);stampc=0;posev.assign(sz,0);}
  stampc++; u32 tops=0; for(int j=0;j<n;j++) tops|=1u<<(g.st[ord[j]]+g.len[ord[j]]-1);
  // enumerate legal poses with first bar (ord[n-1], usually longest) at the top, start BFS from each unvisited
  // recursion enumerating legal poses
  static int p[14]; 
  int s0=n-1; 
  struct Rec{ const G&g;int n;int*ord;int*mul;u32 tops;int s0;
    bool bfs(int code,u32 pose){ q.clear(); q.push_back(code); posev[code]=pose; vis[code]=stampc; u32 seen=0; 
      for(size_t h=0;h<q.size();h++){ int c=q[h]; u32 P=posev[c]; seen|=P; if((seen&tops)==tops) { /* still need to mark others? success */ return true;} 
        for(int j=0;j<n;j++){ int b=ord[j]; u32 m=P&g.barmask(b); int v=__builtin_ctz(m); u32 rest=P&~m; int a=v-g.st[b];
          if(a+1<g.len[b]&&!(g.adj[v+1]&rest)){int d=c+mul[j]; if(vis[d]!=stampc){vis[d]=stampc;posev[d]=rest|(m<<1);q.push_back(d);}}
          if(a>0&&!(g.adj[v-1]&rest)){int d=c-mul[j]; if(vis[d]!=stampc){vis[d]=stampc;posev[d]=rest|(m>>1);q.push_back(d);}} } }
      return false; }
    bool rec(int j,int code,u32 pose,u32 dead){ if(j<0){ if(vis[code]==stampc)return false; return bfs(code,pose);} int b=ord[j]; 
      if(j==s0){int a=g.len[b]-1; int v=g.st[b]+a; return rec(j-1,code+a*mul[j],pose|1u<<v,dead|g.adj[v]);}
      for(int a=0;a<g.len[b];a++){int v=g.st[b]+a; if(dead>>v&1)continue; if(rec(j-1,code+a*mul[j],pose|1u<<v,dead|g.adj[v]))return true;} return false; } };
  (void)p; Rec r{g,n,ord,mul,tops,s0}; return r.rec(n-1,0,0,0);
}
static bool frame(const G&g){ if(trans(g,-1,0))return false; for(int f=0;f<g.k;f++) if(!walk(g,f))return false; return true; }
static bool minimal(const G&g0){ G g=g0; for(int v=0;v<g.T;v++) for(u32 m=g.adj[v]>>(v+1)<<(v+1);v<31&&m;m&=m-1){int w=__builtin_ctz(m); g.adj[v]^=1u<<w; g.adj[w]^=1u<<v; bool t=trans(g,-1,0); g.adj[v]^=1u<<w; g.adj[w]^=1u<<v; if(!t)return false;} return true; }
static void minimize(G&g,mt19937*rng=nullptr){ vector<pair<int,int>> e; for(int v=0;v<g.T;v++)for(int w=v+1;w<g.T;w++)if(g.adj[v]>>w&1)e.push_back({v,w}); if(rng)shuffle(e.begin(),e.end(),*rng);
  for(auto[v,w]:e){g.adj[v]^=1u<<w;g.adj[w]^=1u<<v; if(trans(g,-1,0)){g.adj[v]^=1u<<w;g.adj[w]^=1u<<v;}} }
// canonical form: bars may be permuted; bars sorted by length, refinement colours, then all permutations within classes
typedef array<u32,33> Key; 
static Key canon(const G&g){ // colour refinement on positions
  vector<u64> c(g.T); for(int v=0;v<g.T;v++) c[v]=(u64)g.len[g.bar[v]]*64+(v-g.st[g.bar[v]])+7;
  auto mix=[](u64 x){x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;x^=x>>32;return x;};
  vector<u64> bc(g.k);
  for(int it=0;it<4;it++){ vector<u64> d(g.T); for(int v=0;v<g.T;v++){u64 s=mix(c[v]); for(u32 m=g.adj[v];m;m&=m-1)s+=mix(c[__builtin_ctz(m)]*3+1); int b=g.bar[v]; for(int a=0;a<g.len[b];a++) s+=mix(c[g.st[b]+a]*5+a+11); d[v]=mix(s);} c=d; }
  for(int i=0;i<g.k;i++){u64 s=0;for(int a=0;a<g.len[i];a++)s=mix(s+c[g.st[i]+a]*(2*a+1)); bc[i]=s;}
  vector<int> o(g.k); iota(o.begin(),o.end(),0); auto lt=[&](int x,int y){return g.len[x]!=g.len[y]?g.len[x]<g.len[y]:bc[x]<bc[y];}; sort(o.begin(),o.end(),lt);
  Key best; bool have=false; 
  // permute within equal classes
  vector<pair<int,int>> cl; for(int i=0;i<g.k;){int j=i; while(j<g.k&&!lt(o[i],o[j])&&!lt(o[j],o[i]))j++; cl.push_back({i,j}); sort(o.begin()+i,o.begin()+j); i=j;}
  while(true){ int pos[32]; int t=0; for(int i=0;i<g.k;i++)for(int a=0;a<g.len[o[i]];a++)pos[g.st[o[i]]+a]=t++;
    Key K; K.fill(0); K[0]=g.k; for(int i=0;i<g.k;i++)K[1+i/8]=K[1+i/8]*16+g.len[o[i]]; // lengths then adjacency
    for(int v=0;v<g.T;v++){u32 r=0;for(u32 m=g.adj[v];m;m&=m-1)r|=1u<<pos[__builtin_ctz(m)]; K[3+pos[v]]=r;} 
    if(!have||K<best){best=K;have=true;}
    int x=(int)cl.size()-1; for(;x>=0;x--) if(next_permutation(o.begin()+cl[x].first,o.begin()+cl[x].second))break; if(x<0)break; }
  return best; }
static G fromkey(const Key&K){ G g; g.k=K[0]; for(int i=g.k-1;i>=0;i--){ int w=1+i/8; int hi=min(g.k,(i/8+1)*8)-1; g.len[i]=K[w]>>(4*(hi-i))&15;} g.fix(); for(int v=0;v<g.T;v++)g.adj[v]=K[3+v]; return g; }
static void show(const G&g,FILE*f=stdout){ fprintf(f,"%d |",g.k); for(int i=0;i<g.k;i++)fprintf(f," %d",g.len[i]); fprintf(f," |"); for(int v=0;v<g.T;v++)for(int w=v+1;w<g.T;w++)if(g.adj[v]>>w&1)fprintf(f," %d.%d-%d.%d",g.bar[v],v-g.st[g.bar[v]],g.bar[w],w-g.st[g.bar[w]]); fprintf(f,"\n"); }
// un-elimination. dead: optional list of bars receiving a new bottom position blocked by both h0,h1
static long nodes=0;
struct Split{ const G base; vector<Key>*out; G g; int n; // g has the new bar last (positions T, T+1)
  const u32 deadpos; u32 A=0,B=0; bool any; function<bool()> stop; 
  vector<int> ord;
  Split(const G&b,u32 dead):base(b),g(b),deadpos(dead){ n=b.T; g.len[g.k]=2; g.k++; g.fix(); g.adj[n]=g.adj[n+1]=0; for(u32 m=dead;m;m&=m-1){int v=__builtin_ctz(m); link(v,n);link(v,n+1);} }
  void link(int v,int w){g.adj[v]|=1u<<w;g.adj[w]|=1u<<v;} void unlink(int v,int w){g.adj[v]&=~(1u<<w);g.adj[w]&=~(1u<<v);}
  template<class F> void go(int v,F&&leaf){ nodes++;
    if(v==n){ for(u32 m=A;m;m&=m-1) if(!(base.adj[__builtin_ctz(m)]&B))return; for(u32 m=B;m;m&=m-1) if(!(base.adj[__builtin_ctz(m)]&A))return; if(!A&&!deadpos)return;
      if(!walk(g,g.k-1))return; leaf(g); return; }
    // prune: every vertex of A must still be able to get a neighbour in B
    u32 rest=~0u<<v; for(u32 m=A;m;m&=m-1) if(!(base.adj[__builtin_ctz(m)]&(B|rest)))return; for(u32 m=B;m;m&=m-1) if(!(base.adj[__builtin_ctz(m)]&(A|rest)))return;
    go(v+1,leaf); if(deadpos>>v&1)return;
    for(int s=0;s<2;s++){ u32&X=s?B:A; u32 Y=s?A:B; u32 save=g.adj[v]; (void)save; u32 rem=g.adj[v]&Y; X|=1u<<v; link(v,n+s); for(u32 m=rem;m;m&=m-1)unlink(v,__builtin_ctz(m));
      bool ok=true; for(int f=0;f<g.k-1&&ok;f++) ok=walk(g,f);
      if(ok) go(v+1,leaf);
      X&=~(1u<<v); unlink(v,n+s); for(u32 m=rem;m;m&=m-1)link(v,__builtin_ctz(m)); } } };
static G addbottom(const G&b,u32 bars){ // new bottom position without edges
  G g; g.k=b.k; for(int i=0;i<b.k;i++)g.len[i]=b.len[i]+(bars>>i&1); g.fix(); int pos[32]; for(int v=0;v<b.T;v++){int i=b.bar[v]; pos[v]=g.st[i]+(v-b.st[i])+(bars>>i&1);} for(int v=0;v<g.T;v++)g.adj[v]=0; for(int v=0;v<b.T;v++)for(u32 m=b.adj[v];m;m&=m-1)g.adj[pos[v]]|=1u<<pos[__builtin_ctz(m)]; return g; }
static G bip(int a,int b){G g; g.k=2;g.len[0]=a;g.len[1]=b;g.fix(); for(int v=0;v<a+b;v++)g.adj[v]=v<a?((1u<<(a+b))-1)>>a<<a:(1u<<a)-1; return g;}
