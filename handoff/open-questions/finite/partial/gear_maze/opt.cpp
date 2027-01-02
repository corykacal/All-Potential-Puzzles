// opt types.txt H minN seed seconds [top]  : one disc per wheel, most timings with at least H changes
#include "fast.h"
// share of the timings that are different mazes: with ring periods p the timings give prod p / lcm p of them
double distinct(const Tray&y,const u32*P){ double a=1,b=1; int l=1,L=1; for(int k=0;k<y.n;k++){ int t=y.t[k],p=1; while(t%p||rotl(P[k],p,t)!=P[k]) p++; a*=p; b*=t; l=l/__gcd(l,p)*p; L=L/__gcd(L,t)*t; } return (a/l)/(b/L); }
int main(int c,char**v){ ifstream f(v[1]); int H=atoi(v[2]),mn=atoi(v[3]); Rng r{(u64)atoi(v[4])*2654435761ull+88172645463325252ull}; double secs=atof(v[5]); int top=c>6?atoi(v[6]):8; static Fast F;
  struct Ty{ string key; int seen; Tray y; double sc; array<u32,6> P; int mx; }; vector<Ty> T; string key; int seen; while(f>>key>>seen){ Ty t; t.key=key;t.seen=seen; u32 P[6]; readTray(f,t.y,P); T.push_back(t);} 
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  auto mutate=[&](const Tray&y,array<u32,6>&P){ int k=r(y.n); int w=r(4); u32 o=P[k]; int t=y.t[k]; if(w!=1&&__builtin_popcount(P[k])>mn){ int z=r(__builtin_popcount(P[k])); u32 m=P[k]; while(z--) m&=m-1; P[k]&=~(m&-m);} if(w){ u32 q=P[k]|1u<<r(t); if(okDisc(q,t))P[k]=q; } if(w==3&&P[k]!=o){ int kk=r(y.n); (void)kk; } };
  auto rnd=[&](const Tray&y){ array<u32,6> P{}; for(int k=0;k<y.n;k++) do P[k]=randDisc(r,y.t[k],mn+r(3)); while(__builtin_popcount(P[k])<mn); return P; };
  // stage 1: longest route per type
  for(auto&t:T){ t.mx=-1; for(int rs=0;rs<3;rs++){ auto P=rnd(t.y); int now=F.solve(t.y,P.data()); for(int s=0;s<1200;s++){ auto Q=P; mutate(t.y,Q); int h=F.solve(t.y,Q.data()); if(h>=now){ if(h>now&&h>t.mx) {t.mx=h;t.P=Q;} now=h;P=Q; } } t.mx=max(t.mx,now);} }
  map<int,int> mm; for(auto&t:T) mm[t.mx]++; printf("longest route by type:"); for(auto&p:mm) printf(" %d:%d",p.first,p.second); printf("  %.0fs\n",el());
  vector<Ty*> U; for(auto&t:T) if(t.mx>=H) U.push_back(&t); printf("types with %d or more changes: %zu\n",H,U.size()); fflush(stdout);
  auto climb=[&](Ty*t,array<u32,6> P,int sample,int steps,double until){ auto st=settings(t->y); int N=min<int>(sample,st.size()); if(N<(int)st.size()) for(int i=0;i<N;i++) swap(st[i],st[i+r(st.size()-i)]);
    auto val=[&](const array<u32,6>&P){ int g=0; for(int i=0;i<N;i++){ u32 Q[6]; for(int k=0;k<t->y.n;k++) Q[k]=rotl(P[k],st[i][k],t->y.t[k]); g+=F.solve(t->y,Q)>=H; } return g/(double)N*distinct(t->y,P.data()); };
    double now=val(P); int still=0; for(int s=0;s<steps&&el()<until&&still<250;s++,still++){ auto Q=P; mutate(t->y,Q); if(r(3)==0) mutate(t->y,Q); if(Q==P) continue; double h=val(Q); if(h>=now){ if(h>now) still=0; now=h;P=Q; } } return make_pair(now,P); };
  double a=el(),b=a+(secs-a)*.45; for(size_t i=0;i<U.size();i++){ double lim=a+(b-a)*(i+1)/U.size(); U[i]->sc=-1; while(el()<lim){ auto x=climb(U[i],U[i]->sc<0?U[i]->P:rnd(U[i]->y),200,400,lim); if(x.first>U[i]->sc){U[i]->sc=x.first;U[i]->P=x.second;} if(U[i]->sc<0) break; } }
  sort(U.begin(),U.end(),[](Ty*a,Ty*b){return a->sc>b->sc;}); if((int)U.size()>top) U.resize(top);
  double a2=el(); for(size_t i=0;i<U.size();i++){ double lim=a2+(secs-a2)*(i+1)/U.size(); auto x=climb(U[i],U[i]->P,1<<30,1<<30,lim); U[i]->P=x.second;U[i]->sc=x.first; while(el()<lim-.5){ auto z=climb(U[i],rnd(U[i]->y),400,600,lim); z=climb(U[i],z.second,1<<30,1<<30,lim); if(z.first>U[i]->sc){U[i]->sc=z.first;U[i]->P=z.second;} } }
  sort(U.begin(),U.end(),[](Ty*a,Ty*b){return a->sc>b->sc;});
  for(auto t:U){ auto st=settings(t->y); map<int,int> h; for(auto&j:st){ u32 Q[6]; for(int k=0;k<t->y.n;k++) Q[k]=rotl(t->P[k],j[k],t->y.t[k]); h[F.solve(t->y,Q)]++; } printf("%.4f seen %d %s |",t->sc,t->seen,t->key.c_str()); for(int k=0;k<t->y.n;k++){ printf(" %d:",t->y.t[k]); for(int i=0;i<t->y.t[k];i++) putchar(t->P[k]>>i&1?'1':'0'); } printf(" |"); for(auto&p:h) printf(" %d:%d",p.first,p.second); printf(" | different %.0f of %zu",distinct(t->y,t->P.data())*st.size(),st.size()); puts(""); } }
