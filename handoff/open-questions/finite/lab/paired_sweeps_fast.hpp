// as loss.hpp, in two stages: first close the corner b' between parts A and B, then add part C
#include "loss.hpp"
struct Fast{ int n; u32 g[20],h[20]; struct S3{signed char k; unsigned short w,b;}; struct P3{signed char k; unsigned short w,bw;}; vector<vector<S3>> reg; long viable=0;
  void add(vector<S3>&v,S3 x){ for(auto&y:v)if(y.k-x.k>=__builtin_popcount(x.w&~y.w)+__builtin_popcount(x.b&~y.b))return; size_t j=0; for(auto&y:v)if(!(x.k-y.k>=__builtin_popcount(y.w&~x.w)+__builtin_popcount(y.b&~x.b)))v[j++]=y; v.resize(j); v.push_back(x);} 
  void addp(vector<P3>&v,P3 x){ for(auto&y:v)if(y.k-x.k>=__builtin_popcount(x.w&~y.w)+__builtin_popcount(x.bw&~y.bw))return; size_t j=0; for(auto&y:v)if(!(x.k-y.k>=__builtin_popcount(y.w&~x.w)+__builtin_popcount(y.bw&~x.bw)))v[j++]=y; v.resize(j); v.push_back(x);} 
  void init(int n_){n=n_; memset(g,0,sizeof g); memset(h,0,sizeof h);} 
  void eg(int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;} void eh(int i,int j){h[i]|=1u<<j;h[j]|=1u<<i;}
  int gain(int B){ u32 N=1u<<n, full=N-1; reg.assign(N,{}); reg[0].push_back({0,0,0}); viable=0;
    vector<int> KS(N); vector<u32> OW(N),OB(N); for(u32 S=1;S<N;S++){int K=0; for(u32 q=S;q;q&=q-1){int i=__builtin_ctz(q); if(h[i]&~S)OW[S]|=1u<<i; if(g[i]&~S)OB[S]|=1u<<i; K+=2*__builtin_popcount(h[i]&~S)+__builtin_popcount(h[i]&S)+2*__builtin_popcount(g[i]&~S)+__builtin_popcount(g[i]&S);} KS[S]=K/2;}
    vector<vector<vector<P3>>> part(n,vector<vector<P3>>(N)); // part[i][U]: U=A|B, i not in U
    vector<vector<u32>> by(n+1); for(u32 S=0;S<N;S++)by[__builtin_popcount(S)].push_back(S);
    vector<u32> via{0};
    for(int s=1;s<=n;s++){ for(u32 S:by[s]){ auto&out=reg[S]; u32 ow=OW[S],ob=OB[S]; int K=KS[S];
        // part[i][S^i] first (A,B smaller, already known)
        for(u32 q=S;q;q&=q-1){int i=__builtin_ctz(q); u32 I=1u<<i,T=S^I; auto&pp=part[i][T]; for(u32 A=T;;A=(A-1)&T){ u32 Bs=T^A; if(!reg[A].empty()&&!reg[Bs].empty()) for(auto&a:reg[A])for(auto&b:reg[Bs]){ int k=a.k+b.k+Loss::nu(I|a.b|b.b,g); if(K-k-__builtin_popcount(a.w)-__builtin_popcount(b.w)-3<=B)addp(pp,{(signed char)k,a.w,b.w}); } if(!A)break; } }
        for(u32 q=S;q;q&=q-1){int i=__builtin_ctz(q); u32 I=1u<<i,T=S^I; for(u32 C=T;;C=(C-1)&T){ auto&pp=part[i][T^C]; if(!reg[C].empty()&&!pp.empty()) for(auto&p:pp)for(auto&c:reg[C]){ int k=p.k+c.k+Loss::nu(I|p.bw|c.w,h); u32 W=p.w,Bq=c.b;
              auto emit=[&](int kk,u32 w,u32 bb){ w&=ow; bb&=ob; if(K-kk-__builtin_popcount(w)-__builtin_popcount(bb)<=B)add(out,{(signed char)kk,(unsigned short)w,(unsigned short)bb});};
              auto optB=[&](int kk,u32 w){ emit(kk,w,Bq|I); for(u32 z=Bq&g[i];z;z&=z-1)emit(kk+1,w,Bq&~(z&-z)); };
              optB(k,W|I); for(u32 z=W&h[i];z;z&=z-1)optB(k+1,W&~(z&-z)); } if(!C)break; } }
        if(!out.empty())viable++; } }
    int best=-1; for(auto&x:reg[full])best=max(best,(int)x.k); return best; }
};
