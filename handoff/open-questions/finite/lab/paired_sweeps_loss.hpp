// decides whether some two-visit script loses at most B of the pairs of (G,H): dissection DP with a loss budget
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
struct Loss{ int n; u32 g[20],h[20]; struct S3{int k; u32 w,b;}; vector<vector<S3>> reg;
  static int nu(u32 s,const u32*a){ while(s){ int i=__builtin_ctz(s); u32 r=s&(s-1); if(!(a[i]&r)){s=r;continue;} int b=nu(r,a); int c=__builtin_popcount(s)/2; if(b==c)return b; for(u32 q=a[i]&r;q;q&=q-1){b=max(b,1+nu(r^(q&-q),a)); if(b==c)break;} return b;} return 0;}
  void add(vector<S3>&v,S3 x){ for(auto&y:v)if(y.k-x.k>=__builtin_popcount(x.w&~y.w)+__builtin_popcount(x.b&~y.b))return; size_t j=0; for(auto&y:v)if(!(x.k-y.k>=__builtin_popcount(y.w&~x.w)+__builtin_popcount(y.b&~x.b)))v[j++]=y; v.resize(j); v.push_back(x);} 
  void init(int n_){n=n_; memset(g,0,sizeof g); memset(h,0,sizeof h);} 
  void eg(int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;} void eh(int i,int j){h[i]|=1u<<j;h[j]|=1u<<i;}
  long viable=0;
  // returns max gain if loss<=B else -1
  int gain(int B){ u32 N=1u<<n; reg.assign(N,{}); reg[0].push_back({0,0,0}); u32 full=N-1; viable=0;
    for(u32 S=1;S<N;S++){ u32 ow=0,ob=0; int KS=0; for(u32 q=S;q;q&=q-1){int i=__builtin_ctz(q); if(h[i]&~S)ow|=1u<<i; if(g[i]&~S)ob|=1u<<i; KS+=2*__builtin_popcount(h[i]&~S)+__builtin_popcount(h[i]&S)+2*__builtin_popcount(g[i]&~S)+__builtin_popcount(g[i]&S);} KS/=2; auto&out=reg[S];
      for(u32 q=S;q;q&=q-1){int i=__builtin_ctz(q); u32 I=1u<<i,T=S^I; 
        for(u32 A=T;;A=(A-1)&T){ if(!reg[A].empty()){ u32 U=T^A; for(u32 Bq0=U;;Bq0=(Bq0-1)&U){ u32 C=U^Bq0; if(!reg[Bq0].empty()&&!reg[C].empty()){
            for(auto&a:reg[A])for(auto&b:reg[Bq0]){ int k1=a.k+b.k+nu(I|a.b|b.b,g);
              for(auto&c:reg[C]){ int k=k1+c.k+nu(I|b.w|c.w,h); u32 W=a.w, Bq=c.b; 
                auto emit=[&](int kk,u32 w,u32 bb){ w&=ow; bb&=ob; if(KS-kk-__builtin_popcount(w)-__builtin_popcount(bb)<=B)add(out,{kk,w,bb});};
                auto optB=[&](int kk,u32 w){ emit(kk,w,Bq|I); for(u32 z=Bq&g[i];z;z&=z-1)emit(kk+1,w,Bq&~(z&-z)); };
                optB(k,W|I); for(u32 z=W&h[i];z;z&=z-1)optB(k+1,W&~(z&-z)); }} } if(!Bq0)break;} } if(!A)break;} }
      if(!out.empty())viable++; }
    int best=-1; for(auto&x:reg[full])best=max(best,x.k); return best; }
};
