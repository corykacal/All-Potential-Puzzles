// Search engine of make_interlock.py. Build: g++ -O2 -std=c++17 -o make_interlock make_interlock.cpp
//
// It cuts a shape of unit cubes into parts that must come off in a wanted order.
// The theory decides what to test:
//  1. In the assembled shape, a group can slide off along an axis exactly when no
//     arrow "p has q in front of it" leaves the group. So for each stage of the
//     wanted order the three arrow graphs must have no closed group except the
//     wanted ones. The first search counts unwanted and missing closed groups
//     and walks until the count is 0.
//  2. A shape without hollow places never needs more than one move (fact: the
//     lines of the shape are intervals). So places inside may be left hollow.
//     The second search changes one or two cubes at a time, plays every stage
//     in full, and keeps a change if the order is still exactly the wanted one
//     and the number of moves does not drop.
// solve.py, which shares no code with this file, checks the results again.
//
// Input on stdin: see make_interlock.py, function request().
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <array>
#include <vector>
#include <string>
#include <algorithm>
#include <random>
#include <chrono>
#include <iostream>
#include <unordered_set>
#include <set>
#include <map>
using namespace std;
typedef unsigned __int128 u128; typedef uint64_t u64;
static const int MAXP=7, INF=1000000;
struct Hash{size_t operator()(u128 x)const{u64 a=(u64)x,b=(u64)(x>>64);a^=b*0x9E3779B97F4A7C15ull;a^=a>>31;a*=0xBF58476D1CE4E5B9ull;a^=a>>29;return a;}};

int D[3],N,n,core; vector<int> kind,fixedTo; // kind: 0 outside, 1 must be filled, 2 may be hollow
vector<array<int,6>> nb;
set<int> family; vector<int> gones;           // wanted sets of parts that are off; empty = any
int minSize,maxHollow,cap,wantLevel; double seconds; unsigned seed; int outputs;
mt19937_64 rng;
int idx(int x,int y,int z){return x+D[0]*(y+D[1]*z);}
void co(int i,int*c){c[0]=i%D[0];c[1]=i/D[0]%D[1];c[2]=i/D[0]/D[1];}

struct Cut{
  vector<int8_t> at;                           // part of each place, -1 hollow or outside
  int size[MAXP],hollow;
  void count(){fill(size,size+MAXP,0);hollow=0;for(int i=0;i<N;i++)if(kind[i]){if(at[i]<0)hollow++;else size[at[i]]++;}}
  bool connectedPart(int p)const{
    int s=-1,tot=0;for(int i=0;i<N;i++)if(at[i]==p){s=i;tot++;} if(!tot)return false;
    static thread_local vector<int> st;static thread_local vector<char> seen;seen.assign(N,0);st.assign(1,s);seen[s]=1;int k=0;
    while(!st.empty()){int c=st.back();st.pop_back();k++;for(int q:nb[c])if(q>=0&&!seen[q]&&at[q]==p){seen[q]=1;st.push_back(q);}}
    return k==tot;}
};

// ---------- arrows of the assembled shape ----------
struct Arrows{int ahead[3][MAXP];};            // ahead[d][p]: parts in front of p in +d
void arrows(const Cut&c,Arrows&a){
  memset(&a,0,sizeof a);
  int step[3]={1,D[0],D[0]*D[1]};
  for(int d=0;d<3;d++){int e=(d+1)%3,f=(d+2)%3;
    for(int u=0;u<D[e];u++)for(int v=0;v<D[f];v++){int base=u*step[e]+v*step[f],seen=0;
      for(int k=D[d]-1;k>=0;k--){int p=c.at[base+k*step[d]];if(p>=0){a.ahead[d][p]|=seen&~(1<<p);seen|=1<<p;}}}}
}
// Is group g (without the core) off in a wanted way when `gone` is off already?
// Every part of it must be allowed to leave alone at this stage.
inline bool wanted(int gone,int g){if(family.empty())return true;
  for(int p=0;p<n;p++)if(g>>p&1&&!family.count(gone|1<<p))return false; return true;}
int splitCost(const Arrows&a){
  int full=(1<<n)-1,cost=0;
  for(int gone:gones){int T=full&~gone;if(!(T&(T-1)))continue;int missing=0,bad=0;
    for(int p=0;p<n;p++)if(T>>p&1&&p!=core&&family.count(gone|1<<p))missing|=1<<p;
    if(family.empty())missing=0;
    for(int g=(T-1)&T;g;g=(g-1)&T)for(int d=0;d<3;d++){
      bool closed=true;for(int p=0;p<n&&closed;p++)if(g>>p&1&&a.ahead[d][p]&T&~g)closed=false;
      if(!closed)continue;
      int side=g>>core&1?T&~g:g;
      if(!wanted(gone,side))bad++; else if(!(side&(side-1)))missing&=~side;}
    cost+=bad+3*__builtin_popcount(missing);}
  return cost;
}

// ---------- full play ----------
struct Play{
  int lo[MAXP][3],hi[MAXP][3];                 // boxes of the parts
  vector<char> hit[MAXP][MAXP]; int R[3];      // hit: does q at this offset share a cube with p
  vector<int16_t> gap[MAXP][MAXP][3];          // free distance inside the table
  int W[3];
  void build(const Cut&c){
    vector<int> cells[MAXP];for(int p=0;p<n;p++)for(int d=0;d<3;d++){lo[p][d]=99;hi[p][d]=-1;}
    for(int i=0;i<N;i++)if(c.at[i]>=0){int p=c.at[i],q[3];co(i,q);cells[p].push_back(i);
      for(int d=0;d<3;d++){lo[p][d]=min(lo[p][d],q[d]);hi[p][d]=max(hi[p][d],q[d]);}}
    for(int d=0;d<3;d++){R[d]=D[d];W[d]=2*R[d]+1;}
    int tot=W[0]*W[1]*W[2],st[3]={1,W[0],W[0]*W[1]};
    for(int p=0;p<n;p++)for(int q=0;q<n;q++)if(p!=q){
      auto&h=hit[p][q];h.assign(tot,0);
      for(int a:cells[p])for(int b:cells[q]){int x[3],y[3];co(a,x);co(b,y);
        h[(x[0]-y[0]+R[0])+W[0]*((x[1]-y[1]+R[1])+W[1]*(x[2]-y[2]+R[2]))]=1;}
      for(int d=0;d<3;d++){auto&g=gap[p][q][d];g.assign(tot,0);
        for(int i=0;i<tot;i++){int k=i/st[d]%W[d]; // offset i, p slides forward: offset falls by one
          if(!k)g[i]=32000;else g[i]=h[i-st[d]]?0:min(32000,g[i-st[d]]+1);}}
    }
  }
  int freeDist(int p,int q,const int*r,int d)const{ // q minus p = r
    int k[3];int extra=0;
    for(int e=0;e<3;e++){k[e]=r[e]+R[e];if(e!=d&&(k[e]<0||k[e]>=W[e]))return INF;}
    if(k[d]<0)return INF; if(k[d]>=W[d]){extra=k[d]-W[d]+1;k[d]=W[d]-1;
      int i=k[0]+W[0]*(k[1]+W[1]*k[2]);if(hit[p][q][i])return extra-1;int g=gap[p][q][d][i];return g>=30000?INF:g+extra;}
    int g=gap[p][q][d][k[0]+W[0]*(k[1]+W[1]*k[2])];return g>=30000?INF:g;
  }
  struct Off{int level[1<<MAXP];};
  // Breadth first. firstOnly: stop after the first level where something is off.
  // Returns number of arrangements, or -1 if the cap is passed.
  int explore(int T,Off&off,bool firstOnly,int limit,int&first){
    int in[MAXP],m=0;for(int p=0;p<n;p++)if(T>>p&1)in[m++]=p;
    for(int i=0;i<1<<m;i++)off.level[i]=0;
    typedef array<int8_t,3*MAXP> St; St s0;s0.fill(0);
    auto key=[&](const St&s){u128 k=0;for(int i=3;i<3*m;i++)k=k<<7|(unsigned)(s[i]+64);return k;};
    static thread_local unordered_set<u128,Hash> seen;seen.clear();vector<St> cur{s0},nxt;seen.insert(key(s0));
    int full=(1<<m)-1,depth=0;first=0;
    while(!cur.empty()){depth++;nxt.clear();bool any=false;
      for(auto&s:cur){
        bool split=false;
        for(int d=0;d<3;d++){int o[MAXP];for(int i=0;i<m;i++)o[i]=i;
          sort(o,o+m,[&](int a,int b){return lo[in[a]][d]+s[3*a+d]<lo[in[b]][d]+s[3*b+d];});
          int top=hi[in[o[0]]][d]+s[3*o[0]+d],below=1<<o[0];
          for(int j=1;j<m;j++){int i=o[j];if(lo[in[i]][d]+s[3*i+d]>top){split=true;any=true;
              for(int g:{below,full^below})if(!off.level[g])off.level[g]=depth;}
            top=max(top,hi[in[i]][d]+s[3*i+d]);below|=1<<i;}}
        if(split)continue;
        for(int d=0;d<3;d++){int f[MAXP][MAXP],last=0;
          for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j){int r[3];for(int e=0;e<3;e++)r[e]=s[3*j+e]-s[3*i+e];
            f[i][j]=freeDist(in[i],in[j],r,d);if(f[i][j]<INF)last=max(last,f[i][j]);}
          last++;
          for(int k=1;k<=last;k++){int a[MAXP];bool some=false;
            for(int i=0;i<m;i++){a[i]=0;for(int j=0;j<m;j++)if(i!=j&&f[i][j]<k)a[i]|=1<<j;}
            for(int g=1;g<full;g++){bool ok=true;for(int i=0;i<m;i++)if(g>>i&1&&a[i]&~g){ok=false;break;}
              if(!ok)continue;some=true;
              if(k==last){any=true;for(int h:{g,full^g})if(!off.level[h])off.level[h]=depth;continue;}
              St t=s;for(int i=0;i<m;i++)if(g>>i&1)t[3*i+d]+=k;
              int b[3]={t[0],t[1],t[2]};bool far=false;
              for(int i=0;i<m;i++)for(int e=0;e<3;e++){int v=t[3*i+e]-b[e];if(v<-60||v>60)far=true;t[3*i+e]=v;}
              if(far)continue;
              if(seen.insert(key(t)).second)nxt.push_back(t);}
            if(!some)break;}}}
      if(any&&!first){first=depth;if(firstOnly)break;}
      if((int)seen.size()>limit)return -1;
      cur.swap(nxt);}
    // back to masks over all parts
    static thread_local Off o2;memset(&o2,0,sizeof o2);
    for(int g=1;g<full;g++)if(off.level[g]){int h=0;for(int i=0;i<m;i++)if(g>>i&1)h|=1<<in[i];o2.level[h]=off.level[g];}
    off=o2;return (int)seen.size();
  }
};

// Plays every stage of the wanted order. Returns -1 if the order is not exactly as wanted.
struct Result{double score;int first;int total;int states;};
Result judge(const Cut&c,double need,int needFirst){
  Result bad{-1,0,0,0};static thread_local Play P;P.build(c);
  int full=(1<<n)-1;static thread_local Play::Off off;int first;
  int st=P.explore(full,off,true,cap,first);
  if(st<0||!first||first<needFirst)return bad;
  Result r{0,first,first,0};
  if(family.empty()){ // any order: only ask that everything comes apart
    vector<int> todo{full};
    while(!todo.empty()){int T=todo.back();todo.pop_back();if(!(T&(T-1)))continue;
      st=P.explore(T,off,true,cap,first);if(st<0||!first)return bad;
      if(T!=full)r.total+=first;
      for(int g=1;g<full;g++)if(off.level[g]){todo.push_back(g);todo.push_back(T&~g);break;}}
    r.states=st;
  } else for(int gone:gones){int T=full&~gone;if(!(T&(T-1)))continue;
    st=P.explore(T,off,false,cap,first);if(st<0)return bad;
    if(T==full)r.states=st; else r.total+=first;
    for(int g=1;g<full;g++)if(off.level[g]&&!(g>>core&1)&&!wanted(gone,g))return bad;
    for(int p=0;p<n;p++)if(T>>p&1&&p!=core&&family.count(gone|1<<p)&&!off.level[1<<p])return bad;}
  r.score=r.first+0.34*(r.total-r.first)/max(1,n-2)+0.0005*min(r.states,200);
  return r;
}

string layers(const Cut&c){string s;for(int z=0;z<D[2];z++){if(z)s+="\n\n";for(int y=D[1]-1;y>=0;y--){for(int x=0;x<D[0];x++){int i=idx(x,y,z);
  s+=!kind[i]?'.':c.at[i]<0?'o':char('A'+c.at[i]);}if(y)s+="\n";}}return s;}

bool changeOne(Cut&c,const vector<int>&open){
  for(int tries=0;tries<50;tries++){
    int i=open[rng()%open.size()],old=c.at[i],q=nb[i][rng()%6],to;
    if(kind[i]==2&&rng()%3==0)to=-1;else{if(q<0||!kind[q])continue;to=c.at[q];}
    if(to==old||(to<0&&kind[i]!=2))continue;
    if(to<0&&c.hollow>=maxHollow)continue;
    if(old>=0&&c.size[old]<=minSize)continue;
    c.at[i]=to;
    if(old>=0&&!c.connectedPart(old)){c.at[i]=old;continue;}
    if(old>=0)c.size[old]--;else c.hollow--; if(to>=0)c.size[to]++;else c.hollow++;
    return true;}
  return false;
}
bool start(Cut&c,const vector<int>&open){ // grow parts from seeds
  for(int t=0;t<200;t++){
    c.at.assign(N,-1);vector<int> todo;
    bool has[MAXP]={};for(int i=0;i<N;i++)if(fixedTo[i]>=0){c.at[i]=fixedTo[i];has[fixedTo[i]]=true;}
    for(int p=0;p<n;p++)if(!has[p]){for(int k=0;k<1000;k++){int i=open[rng()%open.size()];if(c.at[i]<0){c.at[i]=p;break;}}}
    int left=0;for(int i:open)if(c.at[i]<0)left++;
    for(int guard=0;left&&guard<200000;guard++){int i=open[rng()%open.size()];if(c.at[i]>=0)continue;int q=nb[i][rng()%6];
      if(q>=0&&kind[q]&&c.at[q]>=0){ c.at[i]=c.at[q];left--;}}
    if(left)continue;
    c.count();bool ok=true;for(int p=0;p<n&&ok;p++)ok=c.size[p]>=1&&c.connectedPart(p);
    if(ok)return true;}
  return false;
}
double balance(const Cut&c){double s=0;for(int p=0;p<n;p++)if(c.size[p]<minSize)s+=minSize-c.size[p];return s;}

int main(){
  int fam;cin>>D[0]>>D[1]>>D[2]>>n>>core>>minSize>>maxHollow>>cap>>wantLevel>>seconds>>seed>>outputs>>fam;
  N=D[0]*D[1]*D[2];for(int i=0;i<fam;i++){int m;cin>>m;family.insert(m);}
  kind.resize(N);fixedTo.assign(N,-1);string tok;
  for(int i=0;i<N;i++){cin>>tok;if(tok==".")kind[i]=0;else if(tok=="#")kind[i]=1;else if(tok=="o")kind[i]=2;else{kind[i]=1;fixedTo[i]=tok[0]-'A';}}
  nb.resize(N);for(int i=0;i<N;i++){int c[3];co(i,c);int k=0;for(int d=0;d<3;d++)for(int s:{-1,1}){int q[3]={c[0],c[1],c[2]};q[d]+=s;
    nb[i][k++]=q[d]<0||q[d]>=D[d]?-1:idx(q[0],q[1],q[2]);}}
  if(family.empty())gones={0};else gones.assign(family.begin(),family.end());
  vector<int> open;for(int i=0;i<N;i++)if(kind[i]&&fixedTo[i]<0)open.push_back(i);
  rng.seed(seed);auto t0=chrono::steady_clock::now();
  auto time=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  auto U=[&]{return (rng()>>11)*0x1p-53;};
  int shown=0;double best=-1;long starts=0,walks=0,judged=0;
  while(time()<seconds&&shown<outputs){
    // First search: closed groups of the arrow graphs.
    Cut c;if(!start(c,open)){fprintf(stderr,"no start\n");return 1;}
    starts++;
    Arrows a;arrows(c,a);double cost=splitCost(a)+0.5*balance(c);double temp=1.0;bool found=false;
    for(int k=0;k<60000;k++){if(!(k&255)&&time()>seconds)break;
      if(cost<1e-9){found=true;break;}
      Cut b=c;if(!changeOne(b,open))continue;arrows(b,a);double v=splitCost(a)+0.5*balance(b);
      temp=0.15+1.2*(1-k/60000.0);if(v<=cost||U()<exp((cost-v)/temp)){c=b;cost=v;walks++;}}
    if(!found)continue;
    Result r=judge(c,0,0);judged++;if(r.score<0){continue;}
    // Second search: more moves, same order.
    Cut top=c;Result rt=r;int idle=0;double T=0.15;
    int patience=wantLevel>1?40000:0;
    while(idle<patience&&time()<seconds&&rt.first<wantLevel){
      Cut b=c;int k=1+(rng()%3==0)+(rng()%8==0);bool ok=true;for(int j=0;j<k&&ok;j++)ok=changeOne(b,open);if(!ok)continue;
      idle++;int nf=max(1,r.first-1);
      Result v=judge(b,0,nf);judged++;
      if(v.score<0)continue;
      if(v.score>=r.score||U()<exp((v.score-r.score)/T)){c=b;r=v;}
      if(v.score>rt.score+1e-9){top=b;rt=v;if(v.first>=2)idle=0;}
    }
    bool good=rt.first>=wantLevel;
    if(rt.score>best||good){best=max(best,rt.score);if(good)shown++;
      printf("RESULT first=%d total=%d states=%d seconds=%.1f starts=%ld judged=%ld\n%s\nEND\n",rt.first,rt.total,rt.states,time(),starts,judged,layers(top).c_str());fflush(stdout);}
  }
  fprintf(stderr,"starts %ld, judged %ld, seconds %.1f\n",starts,judged,time());
}
