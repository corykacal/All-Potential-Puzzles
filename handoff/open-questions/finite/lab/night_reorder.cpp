// Largest rearrangement window between shortest Night Line solutions, over every rule on n rows.
//
//   g++ -O2 -o reorder night_reorder.cpp
//   ./reorder 10 672        every rule on ten rows whose window is at least 672
//   ./reorder 11 1400 0 4   the first of four parts of the search on eleven rows
//
// See research/travel/night_reorder.md. A plain script is fixed by the sets parked at its
// crossings, so the search runs through all families M[1..n] of best sets. Two plain scripts use
// the same tiles exactly when they park every row equally often. C() lists these counts for the
// transfers on fewer rows, as hashes, and LF() and LY() give the longest common start of two
// transfers with given counts. The second argument must exceed the length of a transfer on n-1
// rows, because parts that fit into one window are kept only up to their counts. Rules for which
// this fails are printed as "wide" and counted. Waits can only make a window smaller, down to
// 2^(n-6)+1 at least.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long u64;
int n; ll W0; ll D[20],a[20],P[20]; vector<int> M[20]; ll tot=0,surv=0,wide=0,maxst=0,found=0; u64 Rn[20];
static inline u64 mix(u64 x){ x+=0x9e3779b97f4a7c15ULL; x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL; x=(x^(x>>27))*0x94d049bb133111ebULL; return x^(x>>31);}
ll val(int s){ ll v=0; for(int i=0;s>>i;i++) if(s>>i&1) v+=a[i+1]; return v; }
u64 key(int s){ u64 v=0; for(int i=0;s>>i;i++) if(s>>i&1) v+=Rn[i+1]; return v; }
bool inM(int r,int s){ for(int x:M[r]) if(x==s) return true; return false; }
bool setok(int T){ for(int r=1;T>>(r-1);r++) if(T>>(r-1)&1){ int T1=T&((1<<(r-1))-1); ll v=val(T1); if(v>P[r]||(v==P[r]&&!inM(r,T1))) return false; } return true; }
unordered_map<u64,vector<u64>> cls; unordered_map<u64,ll> lp;
const vector<u64>& C(int m,int A,int B){ if(A>B&&!(A>>(m-1)&1)) swap(A,B); u64 k=((u64)m<<40)|((u64)A<<20)|B; auto it=cls.find(k); if(it!=cls.end()) return it->second; vector<u64> r; if(m==0) r.push_back(0); else if(A>>(m-1)&1) r=C(m-1,B,A^(1<<(m-1))); else for(int T:M[m]){ vector<u64> p=C(m-1,A,T),q=C(m-1,B,T); u64 kt=key(T); for(u64 x:p) for(u64 y:q) r.push_back(kt+x+y); } sort(r.begin(),r.end()); r.erase(unique(r.begin(),r.end()),r.end()); return cls[k]=r; }
ll len(int m,int A,int B){ return D[m]-val(A)-val(B); }
bool has(const vector<u64>&v,u64 x){ return binary_search(v.begin(),v.end(),x); }
struct Opt{int S;u64 u,v;}; // parked set, counts of the first part, of the second
vector<Opt> opts(int m,int A,int B,u64 x){ vector<Opt> r; for(int S:M[m]){ u64 k=key(S); auto&q=C(m-1,B,S); vector<u64> qq=q; for(u64 u:C(m-1,A,S)) if(has(qq,x-k-u)) r.push_back({S,u,x-k-u}); } return r; }
ll LY(int m,int V,int B,u64 x,int B2,u64 x2);
// longest common start of scripts from parked A, to Y_B with counts x and to Y_B2 with counts x2
ll LF(int m,int A,int B,u64 x,int B2,u64 x2){ if(B==B2&&x==x2) return len(m,A,B); if(m==0) return 0; if(B>B2||(B==B2&&x>x2)){swap(B,B2);swap(x,x2);} u64 k=mix(x*3+mix(x2*5+mix(((u64)m<<50)^((u64)A<<30)^((u64)B<<15)^B2^(1ULL<<60)))); auto it=lp.find(k); if(it!=lp.end()) return it->second; ll r=0;
  if(A>>(m-1)&1) r=1+LY(m-1,A^(1<<(m-1)),B,x,B2,x2); else { auto p=opts(m,A,B,x),q=opts(m,A,B2,x2); for(auto&s:p) for(auto&t:q){ ll v; if(s.S==t.S&&s.u==t.u) v=len(m-1,A,s.S)+2+LY(m-1,s.S,B,s.v,B2,t.v); else v=LF(m-1,A,s.S,s.u,t.S,t.u); r=max(r,v);} } return lp[k]=r; }
// longest common start of undone scripts from Y_V to X_B and to X_B2
ll LY(int m,int V,int B,u64 x,int B2,u64 x2){ if(B==B2&&x==x2) return len(m,V,B); if(m==0) return 0; u64 k=mix(x*3+mix(x2*5+mix(((u64)m<<50)^((u64)V<<30)^((u64)B<<15)^B2^(2ULL<<60)))); auto it=lp.find(k); if(it!=lp.end()) return it->second; ll r=0; bool h=B>>(m-1)&1,h2=B2>>(m-1)&1; int b=1<<(m-1);
  if(h&&h2) r=LF(m-1,V,B^b,x,B2^b,x2); else if(!h&&!h2){ auto p=opts(m,V,B,x),q=opts(m,V,B2,x2); for(auto&s:p) for(auto&t:q){ ll v; if(s.S==t.S&&s.u==t.u) v=len(m-1,V,s.S)+2+LY(m-1,s.S,B,s.v,B2,t.v); else v=LF(m-1,V,s.S,s.u,t.S,t.u); r=max(r,v);} }
  else { if(h){ swap(B,B2); swap(x,x2);} for(auto&s:opts(m,V,B,x)){ ll v; if(s.S==(B2^b)&&s.u==x2) v=len(m-1,V,s.S)+1; else v=LF(m-1,V,s.S,s.u,B2^b,x2); r=max(r,v);} } return lp[k]=r; }
string sets(const vector<int>&v){ string r; for(int s:v){ r+="{"; for(int i=0;i<20;i++) if(s>>i&1){ if(r.back()!='{') r+=","; r+=to_string(i+1);} r+="}"; } return r; }
string mm(){ string r; for(int m=3;m<=n;m++) if(!(M[m].size()==1&&M[m][0]==0)) r+=" "+to_string(m)+":"+sets(M[m]); return r; }
struct St{int T;u64 x,y,k;};
void leaf(){ surv++; ll L=D[n]; if(len(n-1,0,M[n][0])>W0-1) { wide++; printf("wide L=%lld %s\n",L,mm().c_str()); return; }
  vector<St> s; for(int T:M[n]){ vector<u64> c=C(n-1,0,T); u64 k=key(T); for(u64 x:c) for(u64 y:c) s.push_back({T,x,y,x+y+k}); } maxst=max(maxst,(ll)s.size()); sort(s.begin(),s.end(),[](const St&p,const St&q){return p.k<q.k;});
  ll worst=0; for(size_t i=0;i<s.size();){ size_t j=i; while(j<s.size()&&s[j].k==s[i].k) j++; size_t c=j-i; if(c>1){ // Prim style growth with limit W0-1, then exact
      vector<char> in(c,0); vector<size_t> st{0}; in[0]=1; size_t cnt=1; auto win=[&](size_t p,size_t q){ const St&A=s[i+p],&B=s[i+q]; ll u=A.T==B.T&&A.x==B.x?-1:LF(n-1,0,A.T,A.x,B.T,B.x); ll v=A.T==B.T&&A.y==B.y?-1:LF(n-1,0,A.T,A.y,B.T,B.y); if(u<0||v<0) return (ll)0; return L-u-v; };
      while(!st.empty()){ size_t p=st.back(); st.pop_back(); for(size_t q=0;q<c;q++) if(!in[q]&&win(p,q)<=W0-1){ in[q]=1; cnt++; st.push_back(q);} }
      if(cnt<c){ vector<ll> d(c,LLONG_MAX); vector<char> t(c,0); size_t cur=0; t[0]=1; ll w=0; for(size_t z=1;z<c;z++){ size_t b=0; ll bd=LLONG_MAX; for(size_t q=0;q<c;q++) if(!t[q]){ d[q]=min(d[q],win(cur,q)); if(d[q]<bd){bd=d[q];b=q;} } w=max(w,bd); t[b]=1; cur=b;} worst=max(worst,w);} } i=j; }
  if(worst>=W0){ found++; printf("reorder %lld of %lld states %zu %s\n",worst,L,s.size(),mm().c_str()); fflush(stdout);} }
int part=0,parts=1; ll idx=0;
void rec(int m,int t0){ if(m==n&&!t0) return; ll f=(D[m-1]+2)<<(n-m+1); if(f-2<W0) return; if(m==n){ if((idx++)%parts!=part) return; cls.clear(); lp.clear(); }
  vector<pair<ll,int>> lev; int lim=m>=2?1<<(m-2):1; for(int T=0;T<lim;T++) if(!(T&(T>>1))&&setok(T)) lev.push_back({val(T),T}); sort(lev.begin(),lev.end());
  for(size_t i=0;i<lev.size();){ size_t j=i; while(j<lev.size()&&lev[j].first==lev[i].first) j++; int k=j-i; P[m]=lev[i].first; D[m]=2*(1+D[m-1]-P[m]); a[m]=D[m]-D[m-1]-1; if(m==n&&D[m]<W0) break; for(int x=1;x<(1<<k);x++){ bool t=x&(x-1); M[m].clear(); for(int q=0;q<k;q++) if(x>>q&1) M[m].push_back(lev[i+q].second); if(m==n){ tot++; leaf(); } else rec(m+1,t0?t0:(t?m:0)); } i=j; } }
int main(int c,char**v){ n=atoi(v[1]); W0=atoll(v[2]); if(c>4){part=atoi(v[3]);parts=atoi(v[4]);} for(int i=0;i<20;i++) Rn[i]=mix(i*i+12345); rec(1,0); printf("n %d rules examined %lld too long %lld most states %lld found %lld\n",n,surv,wide,maxst,found); }
