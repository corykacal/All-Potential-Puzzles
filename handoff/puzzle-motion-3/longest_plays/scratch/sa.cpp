// Local search over pair rules: maximize the largest distance from a start pose.
// usage: sa seconds seed T0 T1 iters_per_restart
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <ctime>
#include <cmath>
#include <algorithm>
using namespace std;
typedef unsigned long long u64;
#ifndef N
#define N 4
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
int stride[N]; B up[N],dn[N]; int dig[S][N]; int P; int pi_[N*N],pj_[N*N]; vector<vector<B>> cyl;
static inline void shl(const B&a,int s,B&r){int ws=s>>6,bs=s&63;for(int i=W-1;i>=0;i--){u64 v=0;if(i-ws>=0)v=a.w[i-ws]<<bs;if(bs&&i-ws-1>=0)v|=a.w[i-ws-1]>>(64-bs);r.w[i]=v;}}
static inline void shr(const B&a,int s,B&r){int ws=s>>6,bs=s&63;for(int i=0;i<W;i++){u64 v=0;if(i+ws<W)v=a.w[i+ws]>>bs;if(bs&&i+ws+1<W)v|=a.w[i+ws+1]<<(64-bs);r.w[i]=v;}}
u64 rs=88172645463325252ull; static inline u64 rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;} static inline double ru(){return (rnd()>>11)*(1.0/9007199254740992.0);}
int lastcount;
int ecc(const B&L,int s,int*far){B vis,fr;memset(&vis,0,sizeof vis);if(!get(L,s)){return -1;}setb(vis,s);fr=vis;int d=0;*far=s;
  while(true){B nx;memset(&nx,0,sizeof nx);
    for(int i=0;i<N;i++){B a,r;for(int w=0;w<W;w++)a.w[w]=fr.w[w]&up[i].w[w];shl(a,stride[i],r);for(int w=0;w<W;w++)nx.w[w]|=r.w[w];
      for(int w=0;w<W;w++)a.w[w]=fr.w[w]&dn[i].w[w];shr(a,stride[i],r);for(int w=0;w<W;w++)nx.w[w]|=r.w[w];}
    u64 any=0;for(int w=0;w<W;w++){nx.w[w]&=L.w[w]&~vis.w[w];vis.w[w]|=nx.w[w];any|=nx.w[w];}
    if(!any){int c=0;for(int w=0;w<W;w++){c+=__builtin_popcountll(fr.w[w]);}lastcount=c;for(int w=0;w<W;w++)if(fr.w[w]){*far=w*64+__builtin_ctzll(fr.w[w]);break;}return d;} d++;fr=nx;}}
int main(int c,char**v){double TL=atof(v[1]);rs^=(u64)atoll(v[2])*0x9E3779B97F4A7C15ull;for(int i=0;i<20;i++)rnd();double Ta=atof(v[3]),Tb=atof(v[4]);long IT=atol(v[5]);
  int s=1;for(int i=0;i<N;i++){stride[i]=s;s*=K;}
  for(int x=0;x<S;x++){int y=x;for(int i=0;i<N;i++){dig[x][i]=y%K;y/=K;}}
  memset(up,0,sizeof up);memset(dn,0,sizeof dn);
  for(int x=0;x<S;x++)for(int i=0;i<N;i++){if(dig[x][i]<K-1)setb(up[i],x);if(dig[x][i]>0)setb(dn[i],x);}
  P=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){pi_[P]=i;pj_[P]=j;P++;}
  cyl.resize(P);for(int p=0;p<P;p++){cyl[p].resize(K*K);for(auto&b:cyl[p])memset(&b,0,sizeof b);for(int x=0;x<S;x++)setb(cyl[p][dig[x][pi_[p]]*K+dig[x][pj_[p]]],x);}
  double t0=clock();int best=0;long tot=0;
  while((clock()-t0)/CLOCKS_PER_SEC<TL){
    vector<int> m(P);vector<B> un(P);int st=0;for(int i=0;i<N;i++){int d=rnd()%((K+1)/2);st+=d*stride[i];}
    auto build=[&](int p){memset(&un[p],0,sizeof(B));for(int a=0;a<K*K;a++)if(m[p]>>a&1)for(int w=0;w<W;w++)un[p].w[w]|=cyl[p][a].w[w];};
    for(int p=0;p<P;p++){m[p]=0;for(int a=0;a<K*K;a++)if(rnd()%100<60)m[p]|=1<<a;m[p]|=1<<(dig[st][pi_[p]]*K+dig[st][pj_[p]]);build(p);}
    auto legal=[&](B&L){for(int w=0;w<W;w++){u64 x=~0ull;for(int p=0;p<P;p++)x&=un[p].w[w];L.w[w]=x;}};
    B L;legal(L);int far;int cur=ecc(L,st,&far);
    for(long it=0;it<IT;it++){tot++;double T=Ta*pow(Tb/Ta,(double)it/IT);
      int p=rnd()%P,a=rnd()%(K*K);if(a==dig[st][pi_[p]]*K+dig[st][pj_[p]])continue;int p2=-1,a2=0;
      int om=m[p];B ou=un[p];m[p]^=1<<a;build(p);int om2=0;B ou2;
      if(rnd()%3==0){p2=rnd()%P;a2=rnd()%(K*K);if(p2==p||a2==dig[st][pi_[p2]]*K+dig[st][pj_[p2]])p2=-1;else{om2=m[p2];ou2=un[p2];m[p2]^=1<<a2;build(p2);}}
      legal(L);int f;int e=ecc(L,st,&f);
      if(e>=cur||ru()<exp((e-cur)/T)){cur=e;far=f;if(e>best){best=e;printf("best %d t=%.1f start ",best,(clock()-t0)/CLOCKS_PER_SEC);for(int i=0;i<N;i++)printf("%d",dig[st][i]);printf(" end ");for(int i=0;i<N;i++)printf("%d",dig[far][i]);printf(" masks");for(int q=0;q<P;q++)printf(" %d%d:%03x",pi_[q],pj_[q],m[q]);printf("\n");fflush(stdout);}}
      else{m[p]=om;un[p]=ou;if(p2>=0){m[p2]=om2;un[p2]=ou2;}}
      if((it&1023)==0&&(clock()-t0)/CLOCKS_PER_SEC>TL)break;}
    printf("restart end cur %d best %d\n",cur,best);fflush(stdout);}
  printf("FINAL best %d evals %ld\n",best,tot);}
