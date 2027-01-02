// Referee R9. Independent brute force for Theorem 3 rows (e) and (f) and the silent-move remark of B2/NOTE.md.
// Nothing is shared with the author's solver.  Commands are arrays of outcome masks (0 = blocked).
// A  = greatest fixed point over sets (Theorem 1).
// Bt = the recursion used for PSPACE membership in row (e): unsplit legal path longer than the number of sets,
//      or an unsplit legal path to a split all of whose parts win.
// Ct = the definition: a history dependent plan, every hidden start simulated on its own, duplicates kept, no sets, no memo.
// F1 = the per-request test used for row (f); F2 = the full game with silent words (gfp of reachability).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <array>
#include <random>
#include <cassert>
using namespace std;
typedef array<uint8_t,5> Cmd;
struct I{int n,k; int r[5]; uint8_t fib[5]; vector<Cmd> C; vector<vector<uint8_t>> M;}; // M[o] = list of masks of allowed next readings
static inline int rd(const I&x,uint8_t B){return x.r[__builtin_ctz(B)];}
static bool legal(const I&x,uint8_t B,const Cmd&c,uint8_t S,uint8_t&img){
  img=0; for(uint8_t b=B;b;b&=b-1){int q=__builtin_ctz(b); if(!c[q])return false; img|=c[q];}
  for(uint8_t b=img;b;b&=b-1) if(!(S>>x.r[__builtin_ctz(b)]&1))return false; return true;}
static vector<char> gfp(const I&x){
  vector<char> W(1<<x.n,0); for(int B=1;B<1<<x.n;B++)for(int o=0;o<x.k;o++) if((B&~x.fib[o])==0)W[B]=1;
  for(bool ch=true;ch;){ch=false; for(int B=1;B<1<<x.n;B++) if(W[B]){int o=rd(x,B);
    for(uint8_t S:x.M[o]){bool ok=false; for(auto&c:x.C){uint8_t im; if(!legal(x,B,c,S,im))continue; bool g=true;
        for(int p=0;p<x.k;p++) if((im&x.fib[p])&&!W[im&x.fib[p]])g=false; if(g){ok=true;break;}}
      if(!ok){W[B]=0;ch=true;break;}}}}
  return W;}
static bool recE(const I&x,uint8_t B,int depth){ // one request per reading, partial functions
  assert(depth<=x.n); vector<char> cur(1<<x.n,0); cur[B]=1; int L=(1<<x.n)+1;
  for(int s=0;s<L;s++){vector<char> nx(1<<x.n,0); bool any=false;
    for(int D=1;D<1<<x.n;D++) if(cur[D]) for(auto&c:x.C){uint8_t im; if(!legal(x,D,c,x.M[rd(x,D)][0],im))continue;
      int parts=0; for(int p=0;p<x.k;p++) if(im&x.fib[p])parts++;
      if(parts==1){nx[im]=1;any=true;}
      else{bool g=true; for(int p=0;p<x.k&&g;p++) if(im&x.fib[p]){uint8_t q=im&x.fib[p]; assert(__builtin_popcount(q)<__builtin_popcount(D)); g=recE(x,q,depth+1);} if(g)return true;}}
    if(!any)return false; cur=nx;}
  return true;}
static bool defn(const I&x,const vector<int>&runs,int t){ // runs: current poses, one entry per separately simulated play
  if(!t)return true; int o=x.r[runs[0]];
  for(uint8_t S:x.M[o]){bool good=false; for(auto&c:x.C){vector<int> e; bool bad=false;
      for(int q:runs){if(!c[q]){bad=true;break;} for(int p=0;p<x.n;p++) if(c[q]>>p&1){if(!(S>>x.r[p]&1))bad=true; e.push_back(p);} if(bad)break;}
      if(bad)continue; bool g=true; for(int w=0;w<x.k&&g;w++){vector<int> z; for(int p:e) if(x.r[p]==w)z.push_back(p); if(!z.empty())g=defn(x,z,t-1);}
      if(g){good=true;break;}}
    if(!good)return false;}
  return true;}
static int nsets(const I&x){int s=0; for(int o=0;o<x.k;o++)s+=(1<<__builtin_popcount(x.fib[o]))-1; return s;}
// row (f): resume with silent words, deterministic reference
static bool F1(const I&x){ for(int o=0;o<x.k;o++) for(uint8_t S:x.M[o]){vector<char> seen(1<<x.n,0); vector<int> st{x.fib[o]}; seen[x.fib[o]]=1; bool ok=false;
    while(!st.empty()&&!ok){int B=st.back();st.pop_back(); for(auto&c:x.C){uint8_t im; if(legal(x,B,c,S,im)){ok=true;break;} if(legal(x,B,c,1<<o,im)&&!seen[im]){seen[im]=1;st.push_back(im);}}}
    if(!ok)return false;} return true;}
static bool F2(const I&x){vector<char> W(1<<x.n,0); for(int B=1;B<1<<x.n;B++)for(int o=0;o<x.k;o++) if((B&~x.fib[o])==0)W[B]=1;
  for(bool ch=true;ch;){ch=false; for(int B0=1;B0<1<<x.n;B0++) if(W[B0]){int o=rd(x,B0); for(uint8_t S:x.M[o]){vector<char> seen(1<<x.n,0); vector<int> st{B0}; seen[B0]=1; bool ok=false;
      while(!st.empty()&&!ok){int B=st.back();st.pop_back(); for(auto&c:x.C){uint8_t im; if(legal(x,B,c,S,im)&&W[im]){ok=true;break;} if(legal(x,B,c,1<<o,im)&&!seen[im]){seen[im]=1;st.push_back(im);}}}
      if(!ok){W[B0]=0;ch=true;break;}}}}
  for(int o=0;o<x.k;o++) if(!W[x.fib[o]])return false; return true;}
static bool star(const I&x){for(int o=0;o<x.k;o++)for(uint8_t S:x.M[o]){bool ok=false; for(auto&c:x.C){uint8_t im; if(legal(x,x.fib[o],c,S,im))ok=true;} if(!ok)return false;} return true;}
static vector<vector<int>> parts(int n){vector<vector<int>> P; vector<int> a(n,0); // restricted growth strings
  for(;;){P.push_back(a); int i=n-1; for(;i>0;i--){int m=0; for(int j=0;j<i;j++)m=max(m,a[j]); if(a[i]<=m){a[i]++; for(int j=i+1;j<n;j++)a[j]=0; break;}} if(i<=0)break;} return P;}
static void setr(I&x,const vector<int>&a){x.n=a.size(); x.k=0; for(int i=0;i<x.n;i++){x.r[i]=a[i]; x.k=max(x.k,a[i]+1);} for(int o=0;o<5;o++)x.fib[o]=0; for(int i=0;i<x.n;i++)x.fib[a[i]]|=1<<i;}
static vector<Cmd> pf(int n,bool inj){vector<Cmd> R; int T=1; for(int i=0;i<n;i++)T*=n+1; for(int t=0;t<T;t++){Cmd c{}; int u=t,used=0; bool ok=true; for(int i=0;i<n;i++){int v=u%(n+1);u/=n+1; if(v){if(used>>(v-1)&1)ok=false; used|=1<<(v-1); c[i]=1<<(v-1);}} if(ok||!inj)R.push_back(c);} return R;}
int main(int ac,char**av){ string mode=ac>1?av[1]:"e3";
  long N=0,w=0,mem=0,split=0,defcount=0;
  auto testE=[&](I&x,bool deff){vector<char> W=gfp(x); uint8_t H=x.fib[0]; bool a=W[H],b=recE(x,H,0); N++; w+=a; if(a!=b){printf("MISMATCH e\n");exit(1);} if(a&&!star(x))mem++;
    if(deff){vector<int> s; for(int q=0;q<x.n;q++) if(H>>q&1)s.push_back(q); bool d=defn(x,s,nsets(x)); defcount++; if(d!=a){printf("MISMATCH definition\n");exit(1);}}};
  if(mode=="e3"||mode=="e4"){ int n=mode=="e3"?3:4; int maxk=n==3?3:2; auto C=pf(n,false); auto P=parts(n);
    for(auto&a:P){I x; setr(x,a); if(x.k>maxk)continue; int K=x.k, full=(1<<K)-1; long tot=1; for(int i=0;i<K;i++)tot*=full;
      for(long m=0;m<tot;m++){long u=m; x.M.assign(K,{}); for(int o=0;o<K;o++){x.M[o].push_back(u%full+1);u/=full;}
        for(size_t i=0;i<C.size();i++)for(size_t j=i+1;j<C.size();j++){x.C={C[i],C[j]}; testE(x,n==3||((i*7919+j*104729+m)%97==0));}}}
    printf("row e, %s: one request per reading, all pairs of partial functions, every nonempty set of allowed next readings: %ld instances, %ld won, %ld won without a fiber rule, definition-level comparison on %ld\n",mode.c_str(),N,w,mem,defcount);}
  if(mode=="e3t"){ auto C=pf(3,false); auto P=parts(3); for(auto&a:P){I x; setr(x,a); int K=x.k,full=(1<<K)-1; long tot=1; for(int i=0;i<K;i++)tot*=full;
      for(long m=0;m<tot;m++){long u=m; x.M.assign(K,{}); for(int o=0;o<K;o++){x.M[o].push_back(u%full+1);u/=full;}
        for(size_t i=0;i<C.size();i++)for(size_t j=i+1;j<C.size();j++)for(size_t l=j+1;l<C.size();l++){ if((i*31+j*37+l*41+m)%8)continue; x.C={C[i],C[j],C[l]}; testE(x,false);}}}
    printf("row e, three commands on three states (every eighth instance): %ld instances, %ld won, %ld without a fiber rule\n",N,w,mem);}
  if(mode=="er"){ mt19937 g(9); for(int it=0;it<400000;it++){int n=4+g()%2; vector<int> a(n,0); int m=0; for(int i=1;i<n;i++){a[i]=g()%(m+2); if(a[i]>3)a[i]=3; m=max(m,a[i]);} I x; setr(x,a); int nc=2+g()%4; x.C.clear();
      for(int c=0;c<nc;c++){Cmd z{}; for(int i=0;i<n;i++) if(g()%5)z[i]=1<<(g()%n); x.C.push_back(z);} x.M.assign(x.k,{}); for(int o=0;o<x.k;o++)x.M[o].push_back(1+g()%((1<<x.k)-1)); testE(x,it%50==0);} 
    printf("row e, random, 4 or 5 states, 2 to 5 partial functions, up to 4 readings: %ld instances, %ld won, %ld without a fiber rule, definition-level on %ld\n",N,w,mem,defcount);}
  if(mode=="f"){ long eqstar=0,onlysil=0; for(int n=2;n<=3;n++){auto C=pf(n,false); for(auto&a:parts(n)){I x; setr(x,a); int K=x.k; long opt=(1<<K)-1,tot=1; for(int i=0;i<K;i++)tot*=opt;
        for(long m=0;m<tot;m++){long u=m; x.M.assign(K,{}); for(int o=0;o<K;o++){int s=u%opt+1;u/=opt; for(int p=0;p<K;p++) if(s>>p&1)x.M[o].push_back(1<<p);}
          for(size_t i=0;i<C.size();i++)for(size_t j=i+1;j<C.size();j++){x.C={C[i],C[j]}; bool a1=F1(x),a2=F2(x),s=star(x); N++; w+=a2; if(a1!=a2){printf("MISMATCH f\n");exit(1);} if(s&&!a2){printf("star but lost\n");exit(1);} onlysil+=a2&&!s; eqstar+=s;}}}}
    printf("row f: resume with silent words, all pairs of partial functions on 2 and 3 states, all deterministic menus: %ld instances, %ld won, %ld won only thanks to silent words\n",N,w,onlysil);}
  if(mode=="fi"){ for(int n=2;n<=4;n++){auto C=pf(n,true); long n0=N,w0=w; for(auto&a:parts(n)){I x; setr(x,a); int K=x.k; if(n==4&&K>2)continue; long opt=(1<<K)-1,tot=1; for(int i=0;i<K;i++)tot*=opt;
        for(long m=0;m<tot;m++){long u=m; x.M.assign(K,{}); for(int o=0;o<K;o++){int s=u%opt+1;u/=opt; for(int p=0;p<K;p++) if(s>>p&1)x.M[o].push_back(1<<p);}
          for(size_t i=0;i<C.size();i++)for(size_t j=i+1;j<C.size();j++){ x.C={C[i],C[j]}; bool a2=F2(x),s=star(x); N++; w+=a2; if(a2!=s){printf("SILENT HELPS INJECTIONS\n");exit(1);}
            if(n<=3) for(size_t l=j+1;l<C.size();l++){x.C={C[i],C[j],C[l]}; bool b2=F2(x),t=star(x); N++; w+=b2; if(b2!=t){printf("SILENT HELPS INJECTIONS 3\n");exit(1);} } }}}
      printf("silent remark, partial injections, n=%d: %ld instances, %ld won, always equal to the fiber test\n",n,N-n0,w-w0);}}
}
