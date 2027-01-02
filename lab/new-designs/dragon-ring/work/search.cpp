// Ring of N dragons on posts. Every dragon is a rigid set of discs. Random shapes, full search in turns.
// usage: search N R seconds seed
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef uint32_t u32; const D PI=M_PI; const int S=24;
mt19937 rg; D U(D a,D b){return a+(b-a)*uniform_real_distribution<D>(0,1)(rg);}
D ev(const char*n,D d){char*p=getenv(n);return p?atof(p):d;} D NH=ev("NH",44),TLO=ev("TLO",28),TH=ev("TH",54); D EGG=13.5, NEST=24, GAP=0.7; int N=5; D R=44;
struct Dragon{D nl,k1,k2,ta,tl,tk;};
typedef vector<array<D,3>> Discs;
Discs discs(const Dragon&d){ Discs o; o.push_back({0,0,9}); D a=0,x=0,y=0; int n=9; // neck along +x
 for(int i=0;i<n;i++){ a+=(i<n/2?d.k1:d.k2)/n*2*PI/180/1; x+=d.nl/n*cos(a); y+=d.nl/n*sin(a); o.push_back({x,y,6.8-1.3*i/(n-1)}); }
 a+=d.k2/n*2*PI/180; o.push_back({x+3*cos(a),y+3*sin(a),7.5}); o.push_back({x+10*cos(a),y+10*sin(a),5});
 a=d.ta*PI/180; x=y=0; int m=9; for(int i=0;i<m;i++){ a+=d.tk/m*PI/180; x+=d.tl/m*cos(a); y+=d.tl/m*sin(a); o.push_back({x,y,6.5-3.7*i/(m-1)}); } o.push_back({x+3*cos(a),y+3*sin(a),4.6});
 return o;}
Dragon rnd(){ int s=1; return {U(24,NH),s*U(-40,70),s*U(-20,90),U(110,250),U(TLO,TH),U(-110,110)}; }
struct Model{ u32 un[6], go[6], hd[6]; vector<u32> M,E; u32 uE[6]; };
struct Res{int deep; long comp; D mean; u32 far; long goals;};
u32 P[8];
void build(const vector<Dragon>&g,Model&m){ int F=2*S; vector<vector<Discs>> pos(N,vector<Discs>(F));
 for(int i=0;i<N;i++){ Discs o=discs(g[i]); for(int t=0;t<F;t++){ D a=2*PI*t/F, px=R*cos(PI/2+2*PI*i/N),py=R*sin(PI/2+2*PI*i/N); for(auto&c:o) pos[i][t].push_back({px+c[0]*cos(a)-c[1]*sin(a),py+c[0]*sin(a)+c[1]*cos(a),c[2]}); } }
 for(int i=0;i<N;i++){ m.un[i]=m.go[i]=m.uE[i]=m.hd[i]=0; for(int t=0;t<F;t++){ D near=1e9,hn=1e9; for(size_t q=0;q<pos[i][t].size();q++){auto&c=pos[i][t][q]; D w=hypot(c[0],c[1])-c[2]; near=min(near,w); if(q>=6&&q<=11) hn=min(hn,w);}
   bool ok=near>EGG+GAP; if(ok){ if(t%2==0) m.un[i]|=1u<<(t/2); else m.uE[i]|=1u<<(t/2);} if(hn<NEST-2&&t%2==0) m.hd[i]|=1u<<(t/2); if(near>NEST+.4&&t%2==0) m.go[i]|=1u<<(t/2); } }
 m.M.assign(N*N*S,0); m.E.assign(N*N*S,0);
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j)for(int s=0;s<S;s++)for(int t=0;t<F;t++){ bool ok=true; for(auto&a:pos[i][t]){for(auto&b:pos[j][2*s]){D dx=a[0]-b[0],dy=a[1]-b[1],r=a[2]+b[2]+GAP; if(dx*dx+dy*dy<r*r){ok=false;break;}} if(!ok)break;}
   if(ok){ if(t%2==0) m.M[(i*N+j)*S+s]|=1u<<(t/2); else m.E[(i*N+j)*S+s]|=1u<<(t/2);} }
}
vector<uint8_t> dist_; vector<u32> q;
template<class Fn> void nbrs(const Model&m,u32 s,Fn f){ int th[6]; u32 r=s; for(int i=0;i<N;i++){th[i]=r%S;r/=S;}
 for(int i=0;i<N;i++){ u32 A=m.un[i],E=m.uE[i]; for(int j=0;j<N;j++)if(j!=i){A&=m.M[(i*N+j)*S+th[j]];E&=m.E[(i*N+j)*S+th[j]];}
  u32 b=s-th[i]*P[i]; int t=th[i]; for(int k=1;k<S;k++){ if(!(E>>t&1)) break; t=(t+1)%S; if(!(A>>t&1)) break; f(b+t*P[i],i,k);} 
  t=th[i]; for(int k=1;k<S;k++){ int u=(t+S-1)%S; if(!(E>>u&1)) break; t=u; if(!(A>>t&1)) break; f(b+t*P[i],i,-k);} } }
Res solve(const Model&m){ u32 tot=P[N]; dist_.assign(tot,255); q.clear();
 // goal states
 function<void(int,u32,vector<int>&)> rec=[&](int i,u32 s,vector<int>&th){ if(i==N){dist_[s]=0;q.push_back(s);return;} for(int t=0;t<S;t++) if((m.un[i]&m.go[i])>>t&1){ bool ok=true; for(int j=0;j<i;j++) if(!(m.M[(i*N+j)*S+th[j]]>>t&1)) ok=false; if(ok){th[i]=t;rec(i+1,s+t*P[i],th);} } };
 vector<int> th(N); rec(0,0,th); Res r; r.goals=q.size(); D sum=0; for(size_t h=0;h<q.size();h++){ u32 s=q[h]; int d=dist_[s]; sum+=d; nbrs(m,s,[&](u32 t,int,int){ if(dist_[t]==255){dist_[t]=d+1;q.push_back(t);} }); }
 r.comp=q.size(); r.mean=q.empty()?0:sum/q.size(); r.deep=q.empty()?0:dist_[q.back()]; r.far=q.empty()?0:q.back(); return r;}
int over(const Model&m,u32 s){int c=0; for(int i=0;i<N;i++){ if(!(m.go[i]>>(s%S)&1)) c++; s/=S;} return c;}
int heads(const Model&m,u32 s){int c=0; for(int i=0;i<N;i++){ c+=(m.hd[i]>>(s%S)&1); s/=S;} return c;}
bool ring(u32 s){int a=0; for(int i=0;i<N;i++){ D t=(s%S)*15-90-72.0*i; a+=sin(t*PI/180)>.5?1:sin(t*PI/180)<-.5?-1:0; s/=S;} return abs(a)==N;}
#ifndef LIB
int main(int c,char**v){ N=atoi(v[1]); R=atof(v[2]); D sec=atof(v[3]); rg.seed(atoi(v[4])); P[0]=1; for(int i=1;i<8;i++)P[i]=P[i-1]*S;
 auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};
 D best=-1; vector<Dragon> cur; D cs=-1; int it=0,since=0; Model m;
 while(el()<sec){ it++; vector<Dragon> g=cur; if(g.empty()||since>40){g.clear(); for(int i=0;i<N;i++) g.push_back(rnd()); cs=-1; since=0;}
  else { int i=rg()%N; Dragon z=rnd(); D*a=(D*)&g[i],*b=(D*)&z; if(rg()%3==0) g[i]=z; else {int k=rg()%6; a[k]=b[k];} }
  build(g,m); Res r=solve(m); int mo=0; if(r.comp) for(size_t h=q.size();h-->0&&dist_[q[h]]>=r.deep*0.6;) mo=max(mo,heads(m,q[h])); D fr=0; for(int h=0;h<r.goals;h++) fr+=ring(q[h]); if(r.goals) fr/=r.goals;
  D sc=min(r.deep,25)+3*r.mean+(r.comp?3*log10(r.comp):0)+4*mo+10*fr; if(sc>=cs){cs=sc;cur=g;since=0;} else since++;
  if(sc>best){best=sc; printf("%.1f deep %d mean %.1f comp %ld goals %ld heads %d ring %.2f it %d\n",sc,r.deep,r.mean,r.comp,r.goals,mo,fr,it); printf("SHAPE"); for(auto&d:g) printf(" %.1f,%.1f,%.1f,%.1f,%.1f,%.1f",d.nl,d.k1,d.k2,d.ta,d.tl,d.tk); puts(""); fflush(stdout);} }
 printf("its %d\n",it);}
#endif
