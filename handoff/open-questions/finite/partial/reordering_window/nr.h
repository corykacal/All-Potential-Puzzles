// Night Line core: boards, rules, shortest script DAG, widths.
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
