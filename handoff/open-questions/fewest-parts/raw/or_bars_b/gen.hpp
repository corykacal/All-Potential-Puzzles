// all ways to add one bar with one or two off positions to an edge-minimal frame, giving edge-minimal frames
#include "tree.cpp"
static bool ftrans(const G&g,u32 done,u32 dead,u32 pose,u32&out){ int bi=-1,bc=99; for(int i=0;i<g.k;i++) if(!(done>>i&1)){ int c=__builtin_popcount(g.barmask(i)&~dead); if(c<bc){bc=c;bi=i;} }
  if(bi<0){out=pose;return true;} if(!bc)return false; u32 m=g.barmask(bi)&~dead; while(m){int v=__builtin_ctz(m);m&=m-1; if(ftrans(g,done|1u<<bi,dead|g.adj[v],pose|1u<<v,out))return true;} return false; }
struct Adder{ G g; u32 W=0,D=0; int hs; int h0; u32 oldE[32]; vector<int> old; u32 A=0,B=0; set<Key>*out; long leaves=0;
  void link(int v,int w){g.adj[v]|=1u<<w;g.adj[w]|=1u<<v;} void unlink(int v,int w){g.adj[v]&=~(1u<<w);g.adj[w]&=~(1u<<v);}
  Adder(const G&b,const vector<int>&c,int hsize,set<Key>*o):hs(hsize),out(o){ g.k=b.k+1; for(int i=0;i<b.k;i++)g.len[i]=b.len[i]+c[i]; g.len[b.k]=hsize; g.fix(); for(int v=0;v<g.T;v++)g.adj[v]=0;
    int pos[32]; for(int v=0;v<b.T;v++){int i=b.bar[v];pos[v]=g.st[i]+c[i]+v-b.st[i]; old.push_back(pos[v]);} for(int v=0;v<b.T;v++)for(u32 m=b.adj[v];m;m&=m-1)g.adj[pos[v]]|=1u<<pos[__builtin_ctz(m)];
    for(int v=0;v<g.T;v++)oldE[v]=g.adj[v]; h0=g.st[b.k]; for(int i=0;i<b.k;i++)if(c[i]){int d=g.st[i]+c[i]-1; D|=1u<<d; for(int x=0;x<hs;x++)link(d,h0+x); for(int x=0;x<c[i]-1;x++)W|=1u<<(g.st[i]+x);} }
  void run(){ if(hs==1)low({}); else go(0); }
  void leaf(){ leaves++; if(!trans(g,-1,0)&&minimal(g)) out->insert(canon(g)); }
  void low(vector<u32> banned){ // add studs at lower dead positions until no transversal
    if(banned.empty())banned.assign(g.T,0); for(int f=0;f<g.k;f++)if(!walk(g,f))return; u32 p; if(!ftrans(g,0,0,0,p)){leaf();return;}
    vector<pair<int,int>> opt; for(u32 m=p;m;m&=m-1)for(u32 r=m&(m-1);r;r&=r-1){int v=__builtin_ctz(m),w=__builtin_ctz(r); if(((W>>v&1)||(W>>w&1))&&!(banned[v]>>w&1))opt.push_back({v,w});}
    for(auto[v,w]:opt){ link(v,w); low(banned); unlink(v,w); banned[v]|=1u<<w; banned[w]|=1u<<v; } }
  void go(size_t idx){ nodes++; if(idx==old.size()){ for(u32 m=A;m;m&=m-1) if(!(oldE[__builtin_ctz(m)]&B))return; for(u32 m=B;m;m&=m-1) if(!(oldE[__builtin_ctz(m)]&A))return; if(!A&&!D)return; low({}); return; }
    u32 rest=0; for(size_t j=idx;j<old.size();j++)rest|=1u<<old[j];
    for(u32 m=A;m;m&=m-1) if(!(oldE[__builtin_ctz(m)]&(B|rest)))return; for(u32 m=B;m;m&=m-1) if(!(oldE[__builtin_ctz(m)]&(A|rest)))return;
    int v=old[idx]; go(idx+1);
    for(int s=0;s<2;s++){ u32&X=s?B:A; u32 Y=s?A:B; u32 rem=g.adj[v]&Y; X|=1u<<v; link(v,h0+s); for(u32 m=rem;m;m&=m-1)unlink(v,__builtin_ctz(m));
      bool ok=true; for(int f=0;f<g.k-1&&ok;f++) ok=walk(g,f); if(ok)go(idx+1);
      X&=~(1u<<v); unlink(v,h0+s); for(u32 m=rem;m;m&=m-1)link(v,__builtin_ctz(m)); } } };
static void comps(int c,int k,vector<int>&cur,vector<vector<int>>&o){ if(k==1){cur.push_back(c);o.push_back(cur);cur.pop_back();return;} for(int x=0;x<=c;x++){cur.push_back(x);comps(c-x,k-1,cur,o);cur.pop_back();} }
typedef map<pair<int,int>,set<Key>> Tab; // (k,e)
static void build(Tab&X,int k,int e){ auto&o=X[{k,e}]; 
  for(int hs=1;hs<=2;hs++) for(int c=(hs==1?1:0);;c++){ int e2= hs==2? e-c : e+1-c; if(e2<-2||2*(k-1)+e2<k-1)break; auto it=X.find({k-1,e2}); if(it==X.end()||it->second.empty())continue; 
    vector<vector<int>> cs; vector<int> cur; comps(c,k-1,cur,cs); for(auto&K:it->second)for(auto&cc:cs){ G b=fromkey(K); Adder a(b,cc,hs,&o); a.run(); } } }
