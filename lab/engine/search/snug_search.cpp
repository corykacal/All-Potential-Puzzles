// Snug. Makes three plate mazes at several difficulty targets. Run: snug_search 2 1  (seconds per target, seed)
// SNUG: three bars X,Y,Z pinned only to each other. Bar i has n stops, 0 = flush. Pair mazes XY, YZ, ZX are slots on an n x n grid.
// Goal A: from fully open (n-1,n-1,n-1) to flush (0,0,0). One click = one bar one stop; a diagonal slot = two bars together.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; static u64 S; inline unsigned rnd(){S^=S<<13;S^=S>>7;S^=S<<17;return (unsigned)(S>>20);} inline int R(int n){return rnd()%n;}
int n; struct Maze{bool h[6][6],v[6][6],p[6][6],q[6][6];}; struct Des{Maze m[3];};
inline bool lk(const Maze&M,int i,int j,int I,int J){ if(i==I&&j==J) return true; if(i>I){swap(i,I);swap(j,J);} if(j==J) return M.h[i][j]; if(i==I) return M.v[i][min(j,J)]; if(J==j+1) return M.p[i][j]; return M.q[i][J]; }
inline int id(int a,int b,int c){return a+n*(b+n*c);} struct Res{int D,setback,two,three,reach,solo,traps;double ns;};
inline bool mv(const Des&D,int a,int b,int c,int A,int B,int C){return lk(D.m[0],a,b,A,B)&&lk(D.m[1],b,c,B,C)&&lk(D.m[2],c,a,C,A);}
bool diagOn=false;
template<class F> void nbrs(const Des&D,int s,F f){int a=s%n,b=s/n%n,c=s/n/n; for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)for(int z=-1;z<=1;z++){int k=(x!=0)+(y!=0)+(z!=0); if(!k||(k>1&&!diagOn)) continue; int A=a+x,B=b+y,C=c+z; if(A<0||B<0||C<0||A>=n||B>=n||C>=n) continue; if(mv(D,a,b,c,A,B,C)) f(id(A,B,C),k);}}
bool eval(const Des&D,Res&r,vector<int>*path=nullptr,bool full=true){ int N=n*n*n,G=0,st=N-1; static vector<int> d,pr; static vector<double> cn; d.assign(N,-1);pr.assign(N,-1);cn.assign(N,0); vector<int> q{G}; d[G]=0;cn[G]=1; for(size_t i=0;i<q.size();i++){int s=q[i]; nbrs(D,s,[&](int t,int){ if(d[t]<0){d[t]=d[s]+1;pr[t]=s;q.push_back(t);} if(d[t]==d[s]+1) cn[t]+=cn[s];});}
  r.reach=q.size(); if(d[st]<0) return false; r.D=d[st]; r.ns=cn[st]; r.two=r.three=0; vector<int> P; for(int s=st;s>=0;s=pr[s]){P.push_back(s); int p=pr[s]; if(p>=0){int k=(s%n!=p%n)+(s/n%n!=p/n%n)+(s/n/n!=p/n/n); r.two+=k==2;r.three+=k==3;}} if(path)*path=P; if(!full) return true;
  auto op=[&](int s){return s%n+s/n%n+s/n/n;}; r.traps=0; for(int s:q){ if(s==G) continue; bool down=false; nbrs(D,s,[&](int t,int){if(op(t)<op(s))down=true;}); if(!down) r.traps++; }
  auto can=[&](int L){int M=3*n; static vector<char> seen; seen.assign(N*M,0); vector<pair<int,int>> w{{st,op(st)}}; seen[st*M+op(st)]=1; for(size_t i=0;i<w.size();i++){auto [s,m]=w[i]; if(s==G) return true; bool ok=false; nbrs(D,s,[&](int t,int){int o=op(t),mm=min(m,o); if(o-mm>L) return; if(!seen[t*M+mm]){seen[t*M+mm]=1;w.push_back({t,mm});}}); } return false;};
  int lo=0,hi=3*(n-1); while(lo<hi){int m=(lo+hi)/2; if(can(m))hi=m; else lo=m+1;} r.setback=lo;
  vector<char> se(N,0); vector<int> w{G}; se[G]=1; for(size_t i=0;i<w.size();i++) nbrs(D,w[i],[&](int t,int k){ if(k==1&&!se[t]){se[t]=1;w.push_back(t);} }); r.solo=se[st]; return true; }
// bias pairwise tables to planar slots; no two crossing diagonals
void tog(Maze&m){int i=R(n),j=R(n),k=R(diagOn?5:2); if(k==0&&i<n-1)m.h[i][j]^=1; if(k==1&&j<n-1)m.v[i][j]^=1; if(k>=2&&i<n-1&&j<n-1){ if(R(2)){m.p[i][j]^=1;m.q[i][j]=false;}else{m.q[i][j]^=1;m.p[i][j]=false;} }}
Des rnds(double ps,double pd){Des D; for(auto&m:D.m){memset(&m,0,sizeof m); for(int i=0;i<n;i++)for(int j=0;j<n;j++){ if(i<n-1)m.h[i][j]=R(1000)<ps*1000; if(j<n-1)m.v[i][j]=R(1000)<ps*1000; if(diagOn&&i<n-1&&j<n-1&&R(1000)<pd*1000){ if(R(2))m.p[i][j]=1; else m.q[i][j]=1; } }} return D;}
void draw(const Des&D){ const char*nm[3]={"X-Y","Y-Z","Z-X"}; vector<string> L(2*n,""); for(int k=0;k<3;k++){ const Maze&m=D.m[k]; vector<string> g(2*n-1,string(2*n-1,' ')); for(int i=0;i<n;i++)for(int j=0;j<n;j++){ bool u=false; if(i<n-1&&m.h[i][j]){g[2*j][2*i+1]='-';u=true;} if(i&&m.h[i-1][j])u=true; if(j<n-1&&m.v[i][j]){g[2*j+1][2*i]='|';u=true;} if(j&&m.v[i][j-1])u=true; if(i<n-1&&j<n-1){ if(m.p[i][j])g[2*j+1][2*i+1]='\\'; if(m.q[i][j])g[2*j+1][2*i+1]='/'; } g[2*j][2*i]='o'; } g[0][0]='@'; L[0]+=string(nm[k])+string(2*n+2-3,' '); for(int r=0;r<2*n-1;r++) L[r+1]+=g[r]+"   "; } for(auto&s:L) puts(("   "+s).c_str()); }

struct Xtra{int dec,opts;double walk;int nearest;};
// decisions on the shortest route: poses where there are two or more ways on besides going back
Xtra extra(const Des&D,const vector<int>&P,int walks){ Xtra x{0,0,0,99}; for(size_t i=0;i+1<P.size();i++){int c=0; nbrs(D,P[i],[&](int t,int){ if(i==0||t!=P[i-1]) c++; }); if(c>=2){x.dec++;x.opts+=c-1;}}
  auto op=[&](int s){return s%n+s/n%n+s/n/n;};
  // closest approach to flush before the last big retreat
  int mx=0,at=0; for(int i=(int)P.size()-1;i>=0;i--){ if(op(P[i])>mx){mx=op(P[i]);at=i;} } (void)at; int mn=99; int bestgap=0; for(size_t i=0;i<P.size();i++){ mn=min(mn,op(P[i])); if(op(P[i])-mn>bestgap){bestgap=op(P[i])-mn;x.nearest=mn;} }
  double tot=0; for(int w=0;w<walks;w++){ int s=P[0],pv=-1; long k=0; while(s!=P.back()&&k<200000){ int nb[27],c=0; nbrs(D,s,[&](int t,int){ if(t!=pv) nb[c++]=t; }); int t=c?nb[R(c)]:pv; pv=s; s=t; k++; } tot+=k; } x.walk=walks?tot/walks:0; return x; }
int main(int argc,char**argv){ diagOn=false; double per=atof(argv[1]); S=88172645463325252ULL+atoi(argv[2])*7919ULL; auto now=[&]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};
  struct L{int n,t;}; vector<L> lv{{4,8},{4,14},{4,20},{4,28},{4,36},{5,30},{5,45}};
  puts("stops target | clicks routes setback(of) decisions wrong-turnings nearest-before-retreat traps reachable random-walk-clicks | designs per second");
  for(auto&l:lv){ n=l.n; double t0=now(); double best=-1e9;Des B;Res br{};Xtra bx{}; long evals=0; int runs=0; while(now()-t0<per){ runs++; Des D;Res r;vector<int> P; do{D=rnds(0.7,0);evals++;}while(!eval(D,r,&P)); auto sc=[&](const Res&r,const vector<int>&P){Xtra x=extra(D,P,0);(void)x; return 0.0;}; (void)sc;
      auto score=[&](const Des&D,const Res&r,const vector<int>&P){ Xtra x=extra(D,P,0); return -2.0*abs(r.D-l.t)+1.0*x.dec+0.3*x.opts+1.2*r.setback-1.0*log2(r.ns); };
      double s=score(D,r,P); for(int it=0;it<6000&&now()-t0<per;it++){ Des E=D; tog(E.m[R(3)]); if(R(3)==0)tog(E.m[R(3)]); Res q;vector<int> Q; evals++; if(!eval(E,q,&Q)) continue; double t=score(E,q,Q); if(t>=s||exp((t-s)/0.5)>R(10000)/1e4){D=E;s=t;r=q;P=Q;} if(s>best){best=s;B=D;br=r;} } }
    vector<int> P; eval(B,br,&P); bx=extra(B,P,400); printf("%d %3d | %d %.0f %d(%d) %d %d %d %d %d %.0f | %.0f\n",n,l.t,br.D,br.ns,br.setback,3*(n-1),bx.dec,bx.opts,bx.nearest,br.traps,br.reach,bx.walk,evals/per); if(l.n==4&&(l.t==14||l.t==20||l.t==28)){draw(B);printf("   route:"); for(int s:P) printf(" %d%d%d",s%n,s/n%n,s/n/n); puts("");} } }
