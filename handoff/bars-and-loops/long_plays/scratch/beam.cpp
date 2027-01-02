// Beam search over plays that stay shortest in the machine made of the pairs they use (k=3).
// usage: beam width seed noise
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <unordered_set>
#include <ctime>
using namespace std; typedef unsigned long long u64;
#ifndef N
#define N 5
#endif
#define K 3
constexpr int ipow(int b,int e){return e?b*ipow(b,e-1):1;}
constexpr int S=ipow(K,N); constexpr int W=(S+63)/64; constexpr int PP=N*(N-1)/2;
struct B{u64 w[W];};
static inline bool get(const B&b,int i){return b.w[i>>6]>>(i&63)&1;} static inline void setb(B&b,int i){b.w[i>>6]|=1ull<<(i&63);}
int stride[N];B up[N],dn[N];int dig[S][N];int pi_[PP],pj_[PP];B cyl[PP][9];
static inline void shl(const B&a,int s,B&r){int ws=s>>6,bs=s&63;for(int i=W-1;i>=0;i--){u64 v=0;if(i-ws>=0)v=a.w[i-ws]<<bs;if(bs&&i-ws-1>=0)v|=a.w[i-ws-1]>>(64-bs);r.w[i]=v;}}
static inline void shr(const B&a,int s,B&r){int ws=s>>6,bs=s&63;for(int i=0;i<W;i++){u64 v=0;if(i+ws<W)v=a.w[i+ws]>>bs;if(bs&&i+ws+1<W)v|=a.w[i+ws+1]<<(64-bs);r.w[i]=v;}}
u64 rs=88172645463325252ull; static inline u64 rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
struct St{uint16_t m[PP];short s,e;int par;float sc;};
int reach; 
int dist(const B&L,int s,int t,int lim){B vis,fr;memset(&vis,0,sizeof vis);setb(vis,s);fr=vis;int d=0;reach=1;if(s==t)return 0;
  while(d<lim){B nx;memset(&nx,0,sizeof nx);for(int i=0;i<N;i++){B a,r;for(int w=0;w<W;w++)a.w[w]=fr.w[w]&up[i].w[w];shl(a,stride[i],r);for(int w=0;w<W;w++)nx.w[w]|=r.w[w];for(int w=0;w<W;w++)a.w[w]=fr.w[w]&dn[i].w[w];shr(a,stride[i],r);for(int w=0;w<W;w++)nx.w[w]|=r.w[w];}
    u64 any=0;for(int w=0;w<W;w++){nx.w[w]&=L.w[w]&~vis.w[w];vis.w[w]|=nx.w[w];any|=nx.w[w];reach+=__builtin_popcountll(nx.w[w]);}d++;if(get(nx,t))return d;if(!any)return 1<<20;fr=nx;}return 1<<20;}
int main(int c,char**v){int WID=atoi(v[1]);rs^=(u64)atoll(v[2])*0x9E3779B97F4A7C15ull;for(int i=0;i<9;i++)rnd();double noise=atof(v[3]);double wm=atof(v[4]),wl=atof(v[5]);
  int s=1;for(int i=0;i<N;i++){stride[i]=s;s*=K;}for(int x=0;x<S;x++){int y=x;for(int i=0;i<N;i++){dig[x][i]=y%K;y/=K;}}
  memset(up,0,sizeof up);memset(dn,0,sizeof dn);for(int x=0;x<S;x++)for(int i=0;i<N;i++){if(dig[x][i]<2)setb(up[i],x);if(dig[x][i]>0)setb(dn[i],x);}
  int P=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){pi_[P]=i;pj_[P]=j;P++;}memset(cyl,0,sizeof cyl);for(int p=0;p<PP;p++)for(int x=0;x<S;x++)setb(cyl[p][dig[x][pi_[p]]*3+dig[x][pj_[p]]],x);
  vector<vector<St>> lev(1);for(int x=0;x<S;x++){bool ok=true;for(int i=0;i<N;i++){if(dig[x][i]>1)ok=false;if(i&&dig[x][i]<dig[x][i-1])ok=false;}if(!ok)continue;St t;for(int p=0;p<PP;p++)t.m[p]=1<<(dig[x][pi_[p]]*3+dig[x][pj_[p]]);t.s=t.e=x;t.par=-1;t.sc=0;lev[0].push_back(t);}
  double t0=clock();int len=0;
  while(!lev[len].empty()){vector<St> nx;unordered_set<u64> seen;auto&L=lev[len];
    for(int a=0;a<(int)L.size();a++){const St&st=L[a];for(int i=0;i<N;i++)for(int sg=-1;sg<=1;sg+=2){int dv=dig[st.e][i]+sg;if(dv<0||dv>2)continue;int q=st.e+sg*stride[i];St t=st;for(int p=0;p<PP;p++)if(pi_[p]==i||pj_[p]==i)t.m[p]|=1<<(dig[q][pi_[p]]*3+dig[q][pj_[p]]);
      B Lg;for(int w=0;w<W;w++)Lg.w[w]=~0ull;int cells=0;for(int p=0;p<PP;p++){B u;memset(&u,0,sizeof u);for(int b=0;b<9;b++)if(t.m[p]>>b&1)for(int w=0;w<W;w++)u.w[w]|=cyl[p][b].w[w];for(int w=0;w<W;w++)Lg.w[w]&=u.w[w];cells+=__builtin_popcount(t.m[p]);}
      if(dist(Lg,st.s,q,len+1)!=len+1)continue;int leg=0;for(int w=0;w<W;w++)leg+=__builtin_popcountll(Lg.w[w]);
      u64 h=1469598103934665603ull;for(int p=0;p<PP;p++)h=(h^t.m[p])*1099511628211ull;h=(h^t.s)*1099511628211ull;h=(h^q)*1099511628211ull;if(!seen.insert(h).second)continue;
      t.e=q;t.par=a;t.sc=-wm*cells-wl*leg+noise*(rnd()%1000)/1000.0;nx.push_back(t);}}
    if(nx.empty())break;if((int)nx.size()>WID){nth_element(nx.begin(),nx.begin()+WID,nx.end(),[](const St&a,const St&b){return a.sc>b.sc;});nx.resize(WID);}
    lev.push_back(nx);len++;}
  printf("len %d time %.1f end masks",len,(clock()-t0)/CLOCKS_PER_SEC);const St&t=lev[len][0];for(int p=0;p<PP;p++)printf(" %d%d:%03x",pi_[p],pj_[p],t.m[p]);printf("\npath");
  vector<int> path;int a=0;for(int l=len;l>=0;l--){path.push_back(lev[l][a].e);a=lev[l][a].par;}reverse(path.begin(),path.end());for(int x:path){printf(" ");for(int i=0;i<N;i++)printf("%d",dig[x][i]);}printf("\n");}
