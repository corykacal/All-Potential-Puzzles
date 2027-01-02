// Shared exact code for cut shapes. See README.md for the definitions.
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <string>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <functional>
#include <deque>
typedef uint32_t u32; typedef uint64_t u64; typedef unsigned __int128 u128;
static const int MAXP=8;            // at most eight parts
struct V{int c[3];};
inline int pop(u32 x){return __builtin_popcount(x);}
inline int low(u32 x){return __builtin_ctz(x);}

// ---------- a shape: up to 32 unit cubes ----------
struct Shape{
  int n; V p[32]; int L[3];
  u32 nb[32];            // face neighbours
  u32 ray[3][32];        // all cubes ahead in +x, +y, +z
  u32 nxt[3][32];        // the cube directly ahead, as a mask
  std::vector<std::array<uint8_t,32>> sym;   // symmetries: cube i goes to cube s[i]
  void build(bool wantsym=true){
    for(int d=0;d<3;d++){int lo=1<<20,hi=-(1<<20);for(int i=0;i<n;i++){lo=std::min(lo,p[i].c[d]);hi=std::max(hi,p[i].c[d]);}
      for(int i=0;i<n;i++)p[i].c[d]-=lo; L[d]=hi-lo+1;}
    for(int i=0;i<n;i++){nb[i]=0;for(int d=0;d<3;d++){ray[d][i]=nxt[d][i]=0;}}
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)for(int d=0;d<3;d++){
      int e=(d+1)%3,f=(d+2)%3;
      if(p[i].c[e]==p[j].c[e]&&p[i].c[f]==p[j].c[f]&&p[j].c[d]>p[i].c[d]){
        ray[d][i]|=1u<<j; if(p[j].c[d]==p[i].c[d]+1){nxt[d][i]|=1u<<j;nb[i]|=1u<<j;nb[j]|=1u<<i;}}}
    sym.clear(); if(wantsym)symmetries();
  }
  void symmetries(){
    static const int P[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    for(auto&q:P){ if(L[q[0]]!=L[0]||L[q[1]]!=L[1]||L[q[2]]!=L[2])continue;
      for(int s=0;s<8;s++){std::array<uint8_t,32> m{};bool ok=true;
        for(int i=0;i<n&&ok;i++){int w[3];for(int d=0;d<3;d++){w[d]=p[i].c[q[d]];if(s>>d&1)w[d]=L[d]-1-w[d];}
          int f=-1;for(int j=0;j<n;j++)if(p[j].c[0]==w[0]&&p[j].c[1]==w[1]&&p[j].c[2]==w[2])f=j;
          if(f<0)ok=false;else m[i]=f;}
        if(ok)sym.push_back(m);}}
  }
  u32 all()const{return n==32?~0u:(1u<<n)-1;}
  u32 comp(u32 start,u32 in)const{u32 s=start,f=start;while(f){u32 g=0;while(f){int i=low(f);f&=f-1;g|=nb[i];}f=g&in&~s;s|=f;}return s;}
  bool connected(u32 m)const{return m&&comp(m&-m,m)==m;}
};

// ---------- all cuts of a shape into k connected parts ----------
template<class F> struct Cutter{
  const Shape&S; int k; F&f; u32 part[MAXP]; u32 firstKeep=0; // parts in order of their lowest cube
  std::function<bool(u32)> first; // optional test on the first part
  Cutter(const Shape&s,int k,F&f):S(s),k(k),f(f){}
  void run(){level(0,S.all());}
  void level(int j,u32 avail){
    int left=k-j;
    if(left==1){ if(S.connected(avail)){part[j]=avail;f(part);} return;}
    if(pop(avail)<left)return;
    u32 r=avail&-avail; grow(j,avail,r,0);
  }
  // number of pieces of `rest` that contain marked cubes, or that exist at all
  void grow(int j,u32 avail,u32 s,u32 x){
    int left=k-j-1; u32 rest=avail&~s;
    if(pop(rest)<left)return;
    // pieces of the rest
    int pieces=0,marked=0;u32 q=rest;
    while(q){u32 c=S.comp(q&-q,rest);q&=~c;pieces++;if(c&x)marked++;}
    if(marked>left)return;
    if(pieces<=left&&pieces>0){ if(j>0||!first||first(s)){part[j]=s;level(j+1,rest);} }
    u32 cand=0,t=s;while(t){cand|=S.nb[low(t)];t&=t-1;}
    cand&=rest&~x;
    while(cand){u32 v=cand&-cand;cand&=cand-1;grow(j,avail,s|v,x);x|=v;}
  }
};

// ---------- the first step, as orders on the parts ----------
// near[d][i]: parts with a cube directly ahead of a cube of part i in direction +d
// far[d][i]:  parts with a cube anywhere ahead
struct Orders{u32 near[3][MAXP],far[3][MAXP];};
inline void orders(const Shape&S,const u32*P,int k,Orders&o){
  for(int d=0;d<3;d++)for(int i=0;i<k;i++){u32 a=0,b=0,m=P[i];
    while(m){int c=low(m);m&=m-1;a|=S.nxt[d][c];b|=S.ray[d][c];}
    u32 x=0,y=0;for(int j=0;j<k;j++)if(j!=i){if(a&P[j])x|=1u<<j;if(b&P[j])y|=1u<<j;}
    o.near[d][i]=x;o.far[d][i]=y;}
}
// closed sets inside R: bit S set when the group S (nonempty, not all of R) can go in +d. k<=6.
inline u64 closedSets(const u32*succ,int k,u32 R){
  // quick test for one strong block
  u32 o[MAXP];for(int i=0;i<k;i++)o[i]=(succ[i]&R)|(1u<<i);
  for(int m=0;m<k;m++)if(R>>m&1)for(int i=0;i<k;i++)if(o[i]>>m&1)o[i]|=o[m];
  bool strong=true;for(int i=0;i<k;i++)if((R>>i&1)&&(o[i]&R)!=R){strong=false;break;}
  if(strong)return 0;
  u64 r=0;u32 un[64];un[0]=0;
  for(u32 s=1;s<(1u<<k);s++){int l=low(s);un[s]=un[s&(s-1)]|o[l];if((s&~R)==0&&s!=R&&(un[s]&R)==s)r|=1ull<<s;}
  return r;
}
struct Steps{u64 pos[3],off[3];u64 step,slide;}; // step/slide: union over all six directions, as sets of splits
inline u64 mirror(u64 m,u32 R){u64 r=m;u64 t=m;while(t){int s=__builtin_ctzll(t);t&=t-1;r|=1ull<<(R&~s);}return r;}
inline void firstSteps(const Orders&o,int k,u32 R,Steps&s){
  s.step=s.slide=0;
  for(int d=0;d<3;d++){s.pos[d]=closedSets(o.near[d],k,R);s.off[d]=s.pos[d]?closedSets(o.far[d],k,R):0;s.step|=s.pos[d];s.slide|=s.off[d];}
  s.step=mirror(s.step,R);s.slide=mirror(s.slide,R);
}

// ---------- full play ----------
// Coll(i,j) at e = t_j - t_i : do parts i and j share a cube
struct Play{
  int k; std::vector<V> c[MAXP]; int L[3];
  int R[3],W[3]; // relative places outside -R..R never collide
  std::vector<uint8_t> coll[MAXP][MAXP]; int vol;
  void init(const std::vector<V>*parts,int kk){ k=kk;
    int lo[3]={1<<20,1<<20,1<<20},hi[3]={-(1<<20),-(1<<20),-(1<<20)};
    for(int i=0;i<k;i++){c[i]=parts[i];for(auto&v:c[i])for(int d=0;d<3;d++){lo[d]=std::min(lo[d],v.c[d]);hi[d]=std::max(hi[d],v.c[d]);}}
    for(int i=0;i<k;i++)for(auto&v:c[i])for(int d=0;d<3;d++)v.c[d]-=lo[d];
    for(int d=0;d<3;d++){L[d]=hi[d]-lo[d]+1;R[d]=L[d];W[d]=2*R[d]+1;}
    vol=W[0]*W[1]*W[2];haveFar=false;
    for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j){auto&q=coll[i][j];q.assign(vol,0);
      for(auto&a:c[i])for(auto&b:c[j])q[at(a.c[0]-b.c[0],a.c[1]-b.c[1],a.c[2]-b.c[2])]=1;}
  }
  void init(const Shape&S,const u32*P,int kk){std::vector<V> v[MAXP];for(int i=0;i<kk;i++)for(u32 m=P[i];m;m&=m-1)v[i].push_back(S.p[low(m)]);init(v,kk);}
  int at(int x,int y,int z)const{return ((x+R[0])*W[1]+(y+R[1]))*W[2]+(z+R[2]);}
  bool hit(int i,int j,const int*ti,const int*tj,int d=-1,int s=0)const{ // part i shifted by s along d
    int e[3];for(int a=0;a<3;a++){e[a]=tj[a]-ti[a];if(a==d)e[a]-=s;if(e[a]>R[a]||e[a]<-R[a])return false;}
    return coll[i][j][at(e[0],e[1],e[2])];}
  bool touches(int i,const int*t)const{for(auto&v:c[i]){bool ok=true;for(int d=0;d<3&&ok;d++){int w=v.c[d]+t[d];ok=w>=0&&w<L[d];}if(ok)return true;}return false;}

  // far hits: does part i, sliding from its place along direction q (0..5) any distance >=1, meet part j
  std::vector<uint8_t> fhit[MAXP][MAXP]; bool haveFar=false;
  void farTables(){ if(haveFar)return; haveFar=true;
    for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j){auto&f=fhit[i][j];f.assign(6*vol,0);
      for(int q=0;q<6;q++){int d=q/2,sg=q%2?1:-1; uint8_t*F=&f[q*vol];
        int e[3];int a1=(d+1)%3,a2=(d+2)%3;
        for(e[a1]=-R[a1];e[a1]<=R[a1];e[a1]++)for(e[a2]=-R[a2];e[a2]<=R[a2];e[a2]++){
          uint8_t acc=0; // e_d shrinks by sg for each step; start at the side that is already passed
          for(int w=-R[d];w<=R[d];w++){e[d]=w*sg;int x=at(e[0],e[1],e[2]);F[x]=acc;acc|=coll[i][j][x];}}}}
  }
  bool farHit(int i,int j,const int*ti,const int*tj,int q)const{
    int d=q/2,sg=q%2?1:-1;int e[3];for(int a=0;a<3;a++){e[a]=tj[a]-ti[a];if(a!=d){if(e[a]>R[a]||e[a]<-R[a])return false;}
      else{int w=e[a]*sg;if(w<-R[a])return false;if(w>R[a])e[a]=R[a]*sg;}}
    return fhit[i][j][q*vol+at(e[0],e[1],e[2])];}

  // Part r is held. All present parts keep at least one cube inside the window, the box around home.
  // A group is off when it slides away for ever in one go while the rest stays.
  // Returns the groups that can be the first to go, as a bit mask over sets of parts.
  // want: stop once all these were seen. states: number of arrangements visited (-1: cap reached)
  u64 firsts(u32 Rset,int r,u64 want=0,long*states=nullptr,long cap=-1){
    farTables();
    int o[MAXP],m=0;for(int i=0;i<k;i++)if((Rset>>i&1)&&i!=r)o[m++]=i;
    int D[3];long base=1;for(int d=0;d<3;d++){D[d]=2*L[d]+1;base*=D[d];}
    std::vector<uint8_t> tt(m*base,0);std::vector<int> num(m*base,-1);std::vector<int> ids[MAXP];
    for(int i=0;i<m;i++)for(int x=-L[0]+1;x<L[0];x++)for(int y=-L[1]+1;y<L[1];y++)for(int z=-L[2]+1;z<L[2];z++){
      int t[3]={x,y,z};int b=((x+L[0])*D[1]+y+L[1])*D[2]+z+L[2];
      bool T=touches(o[i],t)&&!hit(o[i],r,t,zero());tt[i*base+b]=T;if(T){num[i*base+b]=ids[i].size();ids[i].push_back(b);}}
    u64 tot=1;for(int i=0;i<m;i++)tot*=ids[i].size();
    static std::vector<u32> stamp;static u32 ep=0;std::unordered_set<u64> big;bool useBig=tot>60000000;
    if(!useBig){if(stamp.size()<tot){stamp.assign(tot,0);ep=0;}if(++ep==0){std::fill(stamp.begin(),stamp.end(),0);ep=1;}}
    static std::vector<u64> q;q.clear();
    u64 st=0;int home=((0+L[0])*D[1]+L[1])*D[2]+L[2];for(int i=0;i<m;i++)st=st*ids[i].size()+num[i*base+home];
    auto seen=[&](u64 s){if(useBig)return !big.insert(s).second;if(stamp[s]==ep)return true;stamp[s]=ep;return false;};
    seen(st);q.push_back(st);u64 res=0;
    for(size_t h=0;h<q.size();h++){
      if(want&&(res&want)==want)break;
      if(cap>0&&(long)h>cap){if(states)*states=-1;return res;}
      int t[MAXP][3];int id[MAXP];u64 s=q[h];for(int i=m-1;i>=0;i--){int sz=ids[i].size();id[i]=ids[i][s%sz];s/=sz;int a=id[i];t[i][2]=a%D[2]-L[2];a/=D[2];t[i][1]=a%D[1]-L[1];a/=D[1];t[i][0]=a-L[0];}
      for(int qd=0;qd<6;qd++){int d=qd/2,sg=qd%2?1:-1;
        int stepid=(d==0?D[1]*D[2]:d==1?D[2]:1)*sg;
        u32 push[MAXP],fpush[MAXP];u32 bad=0,fbad=0;
        for(int i=0;i<m;i++){push[i]=1u<<i;fpush[i]=1u<<i;
          if(hit(o[i],r,t[i],zero(),d,sg))bad|=1u<<i;if(farHit(o[i],r,t[i],zero(),qd))fbad|=1u<<i;
          for(int j=0;j<m;j++)if(j!=i){if(hit(o[i],o[j],t[i],t[j],d,sg))push[i]|=1u<<j;if(farHit(o[i],o[j],t[i],t[j],qd))fpush[i]|=1u<<j;}}
        for(u32 g=1;g<(1u<<m);g++){ if(g&bad)continue;u32 p1=0,p2=0;for(u32 x=g;x;x&=x-1){p1|=push[low(x)];p2|=fpush[low(x)];}
          if(p1&~g)continue;
          if(!(g&fbad)&&!(p2&~g)){u32 G=0;for(u32 x=g;x;x&=x-1)G|=1u<<o[low(x)];res|=1ull<<G;}
          u64 ns=0;bool in=true;for(int i=0;i<m;i++){int a=id[i];if(g>>i&1)a+=stepid;if(!tt[i*base+a]){in=false;break;}ns=ns*ids[i].size()+num[i*base+a];}
          if(in&&!seen(ns))q.push_back(ns);
        }}
    }
    if(states)*states=q.size();
    return res;
  }
  static const int*zero(){static const int z[3]={0,0,0};return z;}

  // least number of moves until a group is off for good. 0: nothing can step; -1: never; -2: cap reached
  // moves are written to sol as (group, direction, distance), distance 0 = off
  struct Mv{u32 g;int d,s;};
  int level(u32 Rset,std::vector<Mv>*sol=nullptr,long cap=2000000,long*states=nullptr,u32*offset=nullptr){
    int o[MAXP],m=0;for(int i=0;i<k;i++)if(Rset>>i&1)o[m++]=i;
    if(m<2)return 1;
    typedef std::array<int8_t,3*(MAXP-1)> St;
    struct H{size_t operator()(const St&a)const{u64 h=1469598103934665603ull;for(int8_t x:a){h^=(uint8_t)x;h*=1099511628211ull;}return h;}};
    std::unordered_map<St,int,H> id;std::vector<St> q;std::vector<int> par,dep;std::vector<Mv> how;
    St z{};id[z]=0;q.push_back(z);par.push_back(-1);dep.push_back(0);how.push_back({0,0,0});
    for(size_t h=0;h<q.size();h++){
      if((long)q.size()>cap)return -2;
      St s=q[h];int t[MAXP][3];for(int a=0;a<3;a++)t[0][a]=0;for(int i=1;i<m;i++)for(int a=0;a<3;a++)t[i][a]=s[3*(i-1)+a];
      for(u32 g=2;g<(1u<<m);g+=2)for(int d=0;d<3;d++)for(int sg=-1;sg<=1;sg+=2){
        for(int dist=1;;dist++){
          bool ok=true,farther=false;
          for(int i=1;i<m&&ok;i++)if(g>>i&1)for(int j=0;j<m;j++)if(!(g>>j&1)){
            if(hit(o[i],o[j],t[i],t[j],d,sg*dist)){ok=false;break;}
            int e=(t[j][d]-t[i][d])*sg-dist; if(e>-R[d])farther=true;}
          if(!ok)break;
          if(!farther){
            if(states)*states=q.size();
            if(sol){sol->clear();std::vector<int> path;for(int x=h;x>0;x=par[x])path.push_back(x);std::reverse(path.begin(),path.end());for(int x:path)sol->push_back(how[x]);u32 G=0;for(int i=0;i<m;i++)if(g>>i&1)G|=1u<<o[i];sol->push_back({G,2*d+(sg>0),0});}
            if(offset){u32 G=0;for(int i=0;i<m;i++)if(g>>i&1)G|=1u<<o[i];*offset=G;}
            return dep[h]+1;}
          St ns=s;for(int i=1;i<m;i++)if(g>>i&1)ns[3*(i-1)+d]+=sg*dist;
          if(id.emplace(ns,(int)q.size()).second){q.push_back(ns);par.push_back(h);dep.push_back(dep[h]+1);u32 G=0;for(int i=0;i<m;i++)if(g>>i&1)G|=1u<<o[i];how.push_back({G,2*d+(sg>0),dist});}
        }}
    }
    if(states)*states=q.size();
    return q.size()==1?0:-1;
  }
};
inline std::string show(const Shape&S,const u32*P,int k){ // layers in z, rows in y, columns in x
  std::string r;for(int z=0;z<S.L[2];z++){if(z)r+=" ";for(int y=0;y<S.L[1];y++){if(y)r+="/";for(int x=0;x<S.L[0];x++){char ch='.';
    for(int i=0;i<S.n;i++)if(S.p[i].c[0]==x&&S.p[i].c[1]==y&&S.p[i].c[2]==z)for(int j=0;j<k;j++)if(P[j]>>i&1)ch='A'+j;r+=ch;}}}
  return r;}
