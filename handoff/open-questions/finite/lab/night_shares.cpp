// Largest share of a solution that one replacement needs, over every Night Line rule on n rows.
//
//   g++ -O2 -o shares night_shares.cpp
//   ./shares 9 0.25      every rule on nine rows that beats the best share so far, from 0.25 up
//
// See research/travel/night_reorder.md. The search runs through the families M[1..n] of best
// parked sets and through all further permissions that occur while a row waits for its release.
// Shortest scripts come from breadth first search in the graph of legal boards, cut at every
// moment with a single possible board. Only rules with at most 2^(n-3)/share clicks matter, since
// no replacement needs more than 2^(n-3) clicks.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef unsigned __int128 u128;
typedef vector<int> Set; // unused
struct Boards{
  int n; vector<int> code; vector<int> id; vector<int> cen; vector<vector<pair<int,int>>> nb; // (node, signed row)
  static bool legal(const vector<int>&s){ // 0 L 1 C 2 R
    bool init=true,odd=false; int n=s.size();
    for(int i=0;i<n;i++){ if(s[i]==2){ if(i+1<n&&s[i+1]==1) odd=!odd; else { if(odd&&!init) return false; init=false; odd=false; } }
      else if(s[i]==1){ if(i&&s[i-1]!=2) return false; } }
    return init||!odd; }
  Boards(int n):n(n){ int N=1; for(int i=0;i<n;i++) N*=3; id.assign(N,-1); vector<int>p(n); p[0]=1; for(int i=1;i<n;i++)p[i]=p[i-1]*3;
    for(int c=0;c<N;c++){ vector<int>s(n); int x=c; for(int i=0;i<n;i++){s[i]=x%3;x/=3;} if(legal(s)){ id[c]=code.size(); code.push_back(c); int m=0; for(int i=0;i<n;i++) if(s[i]==1) m|=1<<i; cen.push_back(m);} }
    nb.resize(code.size());
    for(size_t k=0;k<code.size();k++){ int x=code[k]; for(int i=0;i<n;i++){ int d=(code[k]/p[i])%3; if(d<2){int y=x+p[i]; if(id[y]>=0) nb[k].push_back({id[y],i+1});} if(d>0){int y=x-p[i]; if(id[y]>=0) nb[k].push_back({id[y],-(i+1)});} } }
    start=id[0]; goal=id[2*p[n-1]]; }
  int start,goal;
  string str(int k){ string r; int x=code[k]; for(int i=0;i<n;i++){ r+="LCR"[x%3]; x/=3;} return r; }
};
struct Rule{ vector<char> ok; Rule(int n):ok(1<<n,0){ ok[0]=1; for(int i=0;i<n;i++) ok[1<<i]=1; } 
  void add(int m){ for(int s=m;s;s=(s-1)&m) ok[s]=1; } };
// scripts: list of words (signed chars)
struct Dag{ int L; vector<int> dist; vector<vector<pair<int,int>>> out; u64 count; };
struct Eval{
  Boards&b; vector<int> dist,q; Eval(Boards&b):b(b),dist(b.code.size()),q(b.code.size()){}
  int L; 
  double bfs(const Rule&r,int from,int to){ fill(dist.begin(),dist.end(),-1); int h=0,t=0; q[t++]=to; dist[to]=0; while(h<t){int v=q[h++]; if(v==from)break; for(auto&e:b.nb[v]) if(dist[e.first]<0&&r.ok[b.cen[e.first]]){dist[e.first]=dist[v]+1;q[t++]=e.first;}} L=dist[from];
    // count
    unordered_map<int,double> c; c[from]=1; vector<int> lay{from}; for(int d=L-1;d>=0;d--){ unordered_map<int,double> c2; vector<int> l2; for(int v:lay) for(auto&e:b.nb[v]) if(dist[e.first]==d){ auto it=c2.find(e.first); if(it==c2.end()){c2[e.first]=c[v];l2.push_back(e.first);} else it->second+=c[v]; } c.swap(c2); lay.swap(l2);} return c[to]; }
  void words(int from,int to,vector<vector<signed char>>&out){ vector<signed char> w(L); function<void(int,int)> go=[&](int v,int t){ if(t==L){out.push_back(w);return;} for(auto&e:b.nb[v]) if(dist[e.first]==L-t-1){ w[t]=e.second; go(e.first,t+1);} }; go(from,0); }
};
struct DSU{ vector<int>p; int c; DSU(int n):p(n),c(n){iota(p.begin(),p.end(),0);} int f(int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;} void u(int a,int b){a=f(a);b=f(b);if(a!=b){p[a]=b;c--;}} };
static inline u64 mix(u64 x){ x+=0x9e3779b97f4a7c15ULL; x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL; x=(x^(x>>27))*0x94d049bb133111ebULL; return x^(x>>31);}
// width calculator for a list of words; reorder=true uses inventory classes
struct Width{
  int N,L; vector<vector<u64>> pre,suf; vector<u64> inv; vector<int> branch; int classes;
  Width(const vector<vector<signed char>>&W,bool reorder){ N=W.size(); L=W[0].size(); pre.assign(N,vector<u64>(L+1)); suf=pre; inv.assign(N,0);
    for(int k=0;k<N;k++){ u64 h=1; pre[k][0]=h; for(int i=0;i<L;i++){ h=mix(h*31+(W[k][i]+64)); pre[k][i+1]=h; if(reorder) inv[k]+=mix(W[k][i]+1000);} h=2; suf[k][L]=h; for(int i=L-1;i>=0;i--){ h=mix(h*37+(W[k][i]+64)); suf[k][i]=h; } }
    set<u64> s(inv.begin(),inv.end()); classes=s.size();
    for(int i=0;i<L;i++){ unordered_map<u64,int> m; bool br=false; for(int k=0;k<N&&!br;k++){ auto it=m.find(pre[k][i]); if(it==m.end()) m[pre[k][i]]=W[k][i]; else if(it->second!=W[k][i]) br=true; } if(br) branch.push_back(i); } }
  bool conn(int w,DSU*out=0){ if(w>=L) return true; DSU d(N); unordered_map<u64,int> m; m.reserve(N*2); for(int i:branch){ int j=min(L,i+w); m.clear(); for(int k=0;k<N;k++){ u64 key=mix(pre[k][i]^mix(suf[k][j]+inv[k]*3)); auto it=m.find(key); if(it==m.end()) m[key]=k; else d.u(it->second,k);} if(d.c==classes) return true; } if(out)*out=d; return d.c==classes; }
  int width(){ if(N==classes) return 0; int lo=0,hi=L; /* lo not conn */ while(hi-lo>1){int m=(lo+hi)/2; if(conn(m)) hi=m; else lo=m;} return hi; }
};
// hereditary tables on m rows, nonadjacent sets only
struct Tables{ int m; vector<int> opt; Tables(int m):m(m){ for(int s=1;s<(1<<m);s++) if(!(s&(s>>1))&&__builtin_popcount(s)>1) opt.push_back(s); stable_sort(opt.begin(),opt.end(),[](int a,int b){return __builtin_popcount(a)<__builtin_popcount(b);}); }
  template<class F> void each(F f){ vector<char> ok(1<<m,0); ok[0]=1; for(int i=0;i<m;i++) ok[1<<i]=1; rec(0,ok,f);} 
  template<class F> void rec(size_t i,vector<char>&ok,F&f){ if(i==opt.size()){f(ok);return;} rec(i+1,ok,f); int s=opt[i]; for(int j=0;j<m;j++) if(s>>j&1) if(!ok[s^(1<<j)]) return; ok[s]=1; rec(i+1,ok,f); ok[s]=0; } };
// law
static void law(int m,const vector<char>&ok,vector<long long>&D,vector<long long>&a){ D.assign(m+1,0); a.assign(m+1,0); for(int r=1;r<=m;r++){ long long P=0; int lim=r>=2?1<<(r-2):1; for(int s=0;s<lim;s++) if(ok[s|1<<(r-1)]){ long long v=0; for(int i=0;i<r;i++) if(s>>i&1) v+=a[i+1]; P=max(P,v);} D[r]=2*(1+D[r-1]-P); a[r]=D[r]-D[r-1]-1; } }
static string sets(const vector<int>&v){ string r; for(int s:v){ r+="{"; for(int i=0;i<20;i++) if(s>>i&1){ if(r.back()!='{') r+=","; r+=to_string(i+1);} r+="}"; } return r; }
static vector<int> maximal(const vector<char>&ok){ vector<int> r; int N=ok.size(); for(int s=0;s<N;s++) if(ok[s]&&__builtin_popcount(s)>1){ bool mx=true; for(int j=1;j<N&&mx;j<<=1) if(!(s&j)&&ok[s|j]) mx=false; if(mx) r.push_back(s);} return r; }
typedef long long ll; int n; ll D[24],a[24],P[24]; vector<int> M[24]; double s0; ll rules=0,looked=0,small_=0,waits=0,capped=0; ll lim; 
ll val(int s){ ll v=0; for(int i=0;s>>i;i++) if(s>>i&1) v+=a[i+1]; return v; }
bool inM(int r,int s){ for(int x:M[r]) if(x==s) return true; return false; }
bool setok(int T){ for(int r=1;T>>(r-1);r++) if(T>>(r-1)&1){ int T1=T&((1<<(r-1))-1); ll v=val(T1); if(v>P[r]||(v==P[r]&&!inM(r,T1))) return false; } return true; }
string mm(){ string r; for(int m=3;m<=n;m++) if(!(M[m].size()==1&&M[m][0]==0)) r+=" "+to_string(m)+":"+sets(M[m]); return r; }
Boards*B; Eval*E; vector<int> mark; int stampv=0;
vector<vector<int>> lay;
void layers(const Rule&r){ E->bfs(r,B->start,B->goal); int L=E->L; lay.assign(1,{B->start}); for(int d=L-1;d>=0;d--){ vector<int> l; ++stampv; for(int v:lay.back()) for(auto&e:B->nb[v]) if(E->dist[e.first]==d&&mark[e.first]!=stampv){ mark[e.first]=stampv; l.push_back(e.first);} lay.push_back(l);} }
// scripts of one block between cuts s<t, without swappable pair (+-1,y)
int via(int v,int s,int d){ for(auto&x:B->nb[v]) if(x.second==s&&E->dist[x.first]==d) return x.first; return -1; }
bool enumr(int v,int t,int t1,int prev,int last,vector<signed char>&w,vector<vector<signed char>>&W,bool red,size_t cap){ if(t==t1){ W.push_back(w); return W.size()<=cap; } int d=E->L-t-1; for(auto&x:B->nb[v]) if(E->dist[x.first]==d){ if(red&&abs(last)==1&&abs(x.second)!=1){ int u=via(prev,x.second,d+1); if(u>=0&&via(u,last,d)==x.first) continue; } w.push_back(x.second); bool ok=enumr(x.first,t+1,t1,v,x.second,w,W,red,cap); w.pop_back(); if(!ok) return false; } return true; }
double look(const Rule&r,const char*tag){ looked++; layers(r); int L=E->L; int need=(int)ceil(s0*L-1e-9); int last=0; int best=0; bool upper=false; for(int t=1;t<=L;t++) if(lay[t].size()==1){ int len=t-last; if(len>=need&&len>1){ vector<vector<signed char>> W; vector<signed char> w; bool ok=enumr(lay[last][0],last,t,-1,0,w,W,true,20000); int f; if(!ok){ capped++; f=len; upper=true; printf("capped block %d %s%s\n",len,tag,mm().c_str()); } else if(W.size()==1) f=2; else { Width F(W,false); if(F.conn(need-1)) f=0; else { f=F.width(); vector<vector<signed char>> W2; bool ok2=enumr(lay[last][0],last,t,-1,0,w,W2,false,20000); if(ok2){ Width F2(W2,false); f=F2.width(); } else upper=true; } } best=max(best,f);} last=t; }
  double s=(double)best/L; if(s>=s0-1e-12&&best>2){ printf("%s replace %d of %d share %.5f %s%s\n",upper?"upper":"exact",best,L,s,tag,mm().c_str()); fflush(stdout); if(!upper) s0=s; } return s; }
void leaf(){ rules++; if(D[n]*s0>lim) return; small_++; bool tie=false; for(int m=1;m<=n;m++) if(M[m].size()>1) tie=true; bool cw=false; for(int m=7;m<=n-2;m++) for(int T:M[m]) if(T>=8&&(T&(T-1))) cw=true; if(!tie&&!cw) return;
  Rule r(n); for(int m=1;m<=n;m++) for(int T:M[m]) r.add(T|1<<(m-1)); look(r,"");
  if(!cw) return; vector<int> opt; for(int m=7;m<=n-2;m++) for(int T:M[m]){ int i=32-__builtin_clz(T|1); if(T==0||i<5||!(T&(T-1))) continue; for(int W=0;W<(1<<(i-2));W++){ int s=W|1<<(i-1)|1<<(m-1); if(r.ok[s]||(W&(W>>1))) continue; if(setok(s)) opt.push_back(s);} }
  if(opt.empty()) return; Rule full=r; for(int s:opt) full.add(s); layers(full); set<int> used; for(auto&l:lay) for(int v:l) if(!r.ok[B->cen[v]]) used.insert(B->cen[v]); if(used.empty()) return; waits++; vector<int> u(used.begin(),used.end());
  if(u.size()>12){ printf("many %zu %s\n",u.size(),mm().c_str()); look(full,"[full]"); return; }
  set<vector<char>> fam; function<void(size_t,Rule)> gen=[&](size_t k,Rule q){ if(k==u.size()){ if(fam.insert(q.ok).second&&q.ok!=r.ok) look(q,"[wait]"); return; } gen(k+1,q); q.add(u[k]); gen(k+1,q); }; gen(0,r); }
void rec(int m){ if(m>n){ leaf(); return; } map<ll,vector<int>> lev; int li=m>=2?1<<(m-2):1; for(int T=0;T<li;T++) if(!(T&(T>>1))&&setok(T)) lev[val(T)].push_back(T);
  for(auto&p:lev){ int k=p.second.size(); P[m]=p.first; D[m]=2*(1+D[m-1]-P[m]); a[m]=D[m]-D[m-1]-1; if(D[m]*s0>lim) continue; for(int x=1;x<(1<<k);x++){ M[m].clear(); for(int i=0;i<k;i++) if(x>>i&1) M[m].push_back(p.second[i]); rec(m+1); } } }
int main(int c,char**v){ n=atoi(v[1]); s0=atof(v[2]); lim=1LL<<(n-3); B=new Boards(n); E=new Eval(*B); mark.assign(B->code.size(),0); rec(1); printf("n %d rules within reach %lld looked %lld waits %lld capped %lld best share %.6f\n",n,small_,looked,waits,capped,s0); }
