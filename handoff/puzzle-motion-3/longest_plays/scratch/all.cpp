// Longest shortest plays, by complete search for small machines.
// A shortest play stays shortest when every pair of places it does not use is forbidden. So it is
// enough to extend plays that are shortest in the machine whose allowed pairs are those they use.
// Build: g++ -O3 -DN=4 -DK=3 long_plays_search.cpp -o search     (N bars, K places)
// Run:   ./search SECONDS MODE     MODE 0: all pairs may touch, 1: only neighbors in the row
// COMPLETE in the last line means that the search finished.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <ctime>
#include <algorithm>
using namespace std;
typedef unsigned long long u64;
#ifndef N
#define N 3
#endif
#ifndef K
#define K 3
#endif
constexpr int ipow(int b,int e){return e?b*ipow(b,e-1):1;}
constexpr int S=ipow(K,N);
constexpr int W=(S+63)/64;
struct B{u64 w[W];};
static inline bool get(const B&b,int i){return b.w[i>>6]>>(i&63)&1;}
static inline void setb(B&b,int i){b.w[i>>6]|=1ull<<(i&63);}
int stride[N]; B up[N],dn[N]; // up: x_i<=K-2, dn: x_i>=1
int dig[S][N];
int P; int pi_[N*N],pj_[N*N]; 
vector<vector<B>> cyl; // cyl[p][a*K+b]
static inline void shl(const B&a,int s,B&r){int ws=s>>6,bs=s&63;for(int i=W-1;i>=0;i--){u64 v=0;if(i-ws>=0)v=a.w[i-ws]<<bs;if(bs&&i-ws-1>=0)v|=a.w[i-ws-1]>>(64-bs);r.w[i]=v;}}
static inline void shr(const B&a,int s,B&r){int ws=s>>6,bs=s&63;for(int i=0;i<W;i++){u64 v=0;if(i+ws<W)v=a.w[i+ws]>>bs;if(bs&&i+ws+1<W)v|=a.w[i+ws+1]<<(64-bs);r.w[i]=v;}}
int dist(const B&L,int s,int t,int lim){ // distance s to t in L, stops if > lim
  B vis,fr;memset(&vis,0,sizeof vis);setb(vis,s);fr=vis;int d=0;
  if(s==t)return 0;
  while(d<lim){B nx;memset(&nx,0,sizeof nx);
    for(int i=0;i<N;i++){B a,r;for(int w=0;w<W;w++)a.w[w]=fr.w[w]&up[i].w[w];shl(a,stride[i],r);for(int w=0;w<W;w++)nx.w[w]|=r.w[w];
      for(int w=0;w<W;w++)a.w[w]=fr.w[w]&dn[i].w[w];shr(a,stride[i],r);for(int w=0;w<W;w++)nx.w[w]|=r.w[w];}
    u64 any=0;for(int w=0;w<W;w++){nx.w[w]&=L.w[w]&~vis.w[w];vis.w[w]|=nx.w[w];any|=nx.w[w];}
    d++; if(get(nx,t))return d; if(!any)return 1<<20; fr=nx;}
  return 1<<20;}
int best=0; vector<int> path,bestpath; u64 nodes=0; double T0,TL; bool out=false;
struct St{uint32_t m[N*(N-1)/2+1];};
vector<B> lay; 
void rec(const St&st,const vector<B>&un,int len){
  nodes++; if((nodes&4095)==0){ if((clock()-T0)/CLOCKS_PER_SEC>TL){out=true;} }
  if(out)return;
  if(len>=BEST){int mv[N]={0};for(size_t a=1;a<path.size();a++)for(int i=0;i<N;i++)if(dig[path[a]][i]!=dig[path[a-1]][i])mv[i]++;int mn=99;for(int i=0;i<N;i++)mn=min(mn,mv[i]);printf("SOL %d min %d mv",len,mn);for(int i=0;i<N;i++)printf(" %d",mv[i]);printf(" :");for(int x:path){printf(" ");for(int i=0;i<N;i++)printf("%d",dig[x][i]);}printf("\n");}
  if(len>best){best=len;bestpath=path;printf("best %d:",best);for(int x:path){printf(" ");for(int i=0;i<N;i++)printf("%d",dig[x][i]);}printf("\n");fflush(stdout);}
  int c=path.back();
  for(int i=0;i<N;i++)for(int s=-1;s<=1;s+=2){int v=dig[c][i]+s;if(v<0||v>=K)continue;int q=c+s*stride[i];
    St t=st;vector<B> u2=un;
    for(int p=0;p<P;p++)if(pi_[p]==i||pj_[p]==i){int cell=dig[q][pi_[p]]*K+dig[q][pj_[p]];if(!(t.m[p]>>cell&1)){t.m[p]|=1u<<cell;for(int w=0;w<W;w++)u2[p].w[w]|=cyl[p][cell].w[w];}}
    B L;for(int w=0;w<W;w++){L.w[w]=~0ull;for(int p=0;p<P;p++)L.w[w]&=u2[p].w[w];}
    int d=dist(L,path[0],q,len+1);
    if(d!=len+1)continue;
    path.push_back(q);rec(t,u2,len+1);path.pop_back();if(out)return;}
}
int main(int c,char**v){TL=atof(v[1]);int mode=c>2?atoi(v[2]):0;T0=clock();
  int s=1;for(int i=0;i<N;i++){stride[i]=s;s*=K;}
  for(int x=0;x<S;x++){int y=x;for(int i=0;i<N;i++){dig[x][i]=y%K;y/=K;}}
  memset(up,0,sizeof up);memset(dn,0,sizeof dn);
  for(int x=0;x<S;x++)for(int i=0;i<N;i++){if(dig[x][i]<K-1)setb(up[i],x);if(dig[x][i]>0)setb(dn[i],x);}
  P=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){bool e=false;if(mode==0)e=true;if(mode==1)e=(j==i+1);if(mode==2)e=(j==i+1)||(i==0&&j==N-1);if(mode==3)e=(j<=i+2);if(mode==4)e=(i==0);if(!e)continue;pi_[P]=i;pj_[P]=j;P++;}
  cyl.resize(P);for(int p=0;p<P;p++){cyl[p].resize(K*K);for(auto&b:cyl[p])memset(&b,0,sizeof b);for(int x=0;x<S;x++)setb(cyl[p][dig[x][pi_[p]]*K+dig[x][pj_[p]]],x);}
  // start poses up to symmetry: sorted digits, each digit <= (K-1)/2
  for(int x=0;x<S;x++){bool ok=true;for(int i=0;i<N;i++){if(dig[x][i]>(K-1)/2)ok=false;if(mode==0&&i&&dig[x][i]<dig[x][i-1])ok=false;}if(!ok)continue;
    St st;memset(&st,0,sizeof st);vector<B> un(P);for(int p=0;p<P;p++){int cell=dig[x][pi_[p]]*K+dig[x][pj_[p]];st.m[p]=1u<<cell;un[p]=cyl[p][cell];}
    path={x};printf("start ");for(int i=0;i<N;i++)printf("%d",dig[x][i]);printf("\n");fflush(stdout);rec(st,un,0);if(out)break;}
  printf("%s best %d nodes %llu time %.1f\n",out?"TIMEOUT":"COMPLETE",best,nodes,(clock()-T0)/CLOCKS_PER_SEC);
}
