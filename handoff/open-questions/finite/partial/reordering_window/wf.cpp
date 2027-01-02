// wait-free scripts of every rule; reordering threshold by classes.  wf n w0 [slack]
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long u64;
int n; ll W0; ll D[20],a[20],P[20]; vector<int> M[20]; ll tot=0,surv=0,tested=0,over=0; 
static inline u64 mix(u64 x){ x+=0x9e3779b97f4a7c15ULL; x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL; x=(x^(x>>27))*0x94d049bb133111ebULL; return x^(x>>31);}
ll val(int s){ ll v=0; for(int i=0;s>>i;i++) if(s>>i&1) v+=a[i+1]; return v; }
bool inM(int r,int s){ for(int x:M[r]) if(x==s) return true; return false; }
bool setok(int T){ for(int r=1;T>>(r-1);r++) if(T>>(r-1)&1){ int T1=T&((1<<(r-1))-1); ll v=val(T1); if(v>P[r]||(v==P[r]&&!inM(r,T1))) return false; } return true; }
typedef vector<signed char> Wd;
map<array<int,3>,vector<Wd>> memo;
Wd bar(const Wd&w){ Wd r(w.size()); for(size_t i=0;i<w.size();i++) r[i]=-w[w.size()-1-i]; return r; }
const vector<Wd>& F(int m,int A,int B){ auto it=memo.find({m,A,B}); if(it!=memo.end()) return it->second; vector<Wd> r; if(m==0) r.push_back({}); else if(A>>(m-1)&1){ for(auto&w:F(m-1,B,A^(1<<(m-1)))){ Wd x{(signed char)m}; Wd y=bar(w); x.insert(x.end(),y.begin(),y.end()); r.push_back(x);} } else for(int T:M[m]){ const auto&p=F(m-1,A,T); const auto&q=F(m-1,B,T); for(auto&u:p) for(auto&v:q){ Wd x=u; x.push_back(m); x.push_back(m); Wd y=bar(v); x.insert(x.end(),y.begin(),y.end()); r.push_back(x);} } return memo[{m,A,B}]=r; }
double cntS(int m,int A,int B){ if(m==0) return 1; if(A>>(m-1)&1) return cntS(m-1,B,A^(1<<(m-1))); double s=0; for(int T:M[m]) s+=cntS(m-1,A,T)*cntS(m-1,B,T); return s; }
u64 Z[9000][41];
struct T{ const vector<Wd>&W; int N,L,classes; vector<u64> inv,tt; T(const vector<Wd>&W):W(W){ N=W.size(); L=W[0].size(); inv.assign(N,0); tt.assign(N,0); for(int k=0;k<N;k++) for(int t=0;t<L;t++){ inv[k]+=mix(1000+W[k][t]); tt[k]+=Z[t][W[k][t]+20]; } set<u64> s(inv.begin(),inv.end()); classes=s.size(); }
  bool conn(int w){ if(w>=L||N==classes) return true; vector<int> p(N); iota(p.begin(),p.end(),0); int c=N; auto f=[&](int x){ while(p[x]!=x) x=p[x]=p[p[x]]; return x; }; vector<u64> key(N); for(int k=0;k<N;k++){ key[k]=tt[k]+mix(inv[k]); for(int t=0;t<w;t++) key[k]-=Z[t][W[k][t]+20]; } unordered_map<u64,int> m; m.reserve(2*N);
    for(int i=0;i+w<=L;i++){ bool diff=i==0; if(i<L) for(int k=1;k<N&&!diff;k++) if(W[k][i]!=W[0][i]) diff=true; if(diff||i+w==L){ m.clear(); for(int k=0;k<N;k++){ auto it=m.emplace(key[k],k); if(!it.second){ int a=f(k),b=f(it.first->second); if(a!=b){p[a]=b;c--;} } } if(c==classes) return true; } if(i+w<L) for(int k=0;k<N;k++) key[k]+=Z[i][W[k][i]+20]-Z[i+w][W[k][i+w]+20]; } return false; }
  int width(int lo){ int hi=L; if(conn(lo)) { hi=lo; lo=0; } while(hi-lo>1){ int m=(lo+hi)/2; if(conn(m)) hi=m; else lo=m;} return hi; } };
string sets(const vector<int>&v){ string r; for(int s:v){ r+="{"; for(int i=0;i<20;i++) if(s>>i&1){ if(r.back()!='{') r+=","; r+=to_string(i+1);} r+="}"; } return r; }
string mm(){ string r; for(int m=3;m<=n;m++) if(!(M[m].size()==1&&M[m][0]==0)) r+=" "+to_string(m)+":"+sets(M[m]); return r; }
ll seen=0;
void leaf(int t0){ surv++; double c=cntS(n,0,0); if(c>70000){ over++; printf("over %.0f L=%lld %s\n",c,D[n],mm().c_str()); return; } memo.clear(); const auto&W=F(n,0,0); tested++; T t(W); if(t.conn(W0-1)) return; int w=t.width(W0-1); printf("reorder %d of %lld scripts %.0f %s\n",w,D[n],c,mm().c_str()); fflush(stdout); }
void rec(int m,int t0){ if(m>n){ tot++; if(!t0||t0==n||D[n]<W0) return; leaf(t0); return; }
  ll f=(D[m-1]+2)<<(n-m+1); if(f-2<W0) return; 
  vector<pair<ll,int>> lev; int lim=m>=2?1<<(m-2):1; for(int T=0;T<lim;T++) if(!(T&(T>>1))&&setok(T)) lev.push_back({val(T),T}); sort(lev.begin(),lev.end());
  for(size_t i=0;i<lev.size();){ size_t j=i; while(j<lev.size()&&lev[j].first==lev[i].first) j++; int k=j-i; P[m]=lev[i].first; D[m]=2*(1+D[m-1]-P[m]); a[m]=D[m]-D[m-1]-1; for(int x=1;x<(1<<k);x++){ bool t=x&(x-1); if(m==n&&!t0) continue; M[m].clear(); for(int q=0;q<k;q++) if(x>>q&1) M[m].push_back(lev[i+q].second); rec(m+1,t0?t0:(t?m:0)); } i=j; } }
int main(int c,char**v){ n=atoi(v[1]); W0=atoll(v[2]); for(int i=0;i<9000;i++) for(int j=0;j<41;j++) Z[i][j]=mix(i*41+j+777); rec(1,0); printf("n %d leaves %lld examined %lld tested %lld over %lld\n",n,tot,surv,tested,over); }
