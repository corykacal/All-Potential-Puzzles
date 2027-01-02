#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int n; ll W0; ll D[20],a[20],P[20]; vector<int> M[20]; ll tot=0,tied=0,surv=0; map<string,ll> kinds; map<int,ll> nsc;
ll val(int s){ ll v=0; for(int i=0;s>>i;i++) if(s>>i&1) v+=a[i+1]; return v; }
bool inM(int r,int s){ for(int x:M[r]) if(x==s) return true; return false; }
bool setok(int T){ for(int r=1;T>>(r-1);r++) if(T>>(r-1)&1){ int T1=T&((1<<(r-1))-1); ll v=val(T1); if(v>P[r]||(v==P[r]&&!inM(r,T1))) return false; } return true; }
double cntS(int m,int A,int B){ if(m==0) return 1; if(A>>(m-1)&1) return cntS(m-1,B,A^(1<<(m-1))); double s=0; for(int T:M[m]) s+=cntS(m-1,A,T)*cntS(m-1,B,T); return s; }
void rec(int m,int t0){ 
  // best possible D_n from here with nothing shared
  if(m>n){ tot++; if(!t0||t0==n) {if(t0)tied++; return;} tied++; if(D[n]<W0) return; surv++; double c=cntS(n,0,0); nsc[(int)log2(c)]++; return; }
  ll f=(D[m-1]+2)<<(n-m+1); if(f-2<W0) return; 
  vector<pair<ll,int>> lev; int lim=m>=2?1<<(m-2):1; for(int T=0;T<lim;T++) if(!(T&(T>>1))&&setok(T)) lev.push_back({val(T),T}); sort(lev.begin(),lev.end());
  for(size_t i=0;i<lev.size();){ size_t j=i; while(j<lev.size()&&lev[j].first==lev[i].first) j++; int k=j-i; P[m]=lev[i].first; D[m]=2*(1+D[m-1]-P[m]); a[m]=D[m]-D[m-1]-1; for(int x=1;x<(1<<k);x++){ bool t=x&(x-1); if(m==n&&!t0) continue; M[m].clear(); for(int q=0;q<k;q++) if(x>>q&1) M[m].push_back(lev[i+q].second); rec(m+1,t0?t0:(t?m:0)); } i=j; } }
int main(int c,char**v){ n=atoi(v[1]); W0=atoll(v[2]); rec(1,0); printf("n %d leaves %lld tied-below-top with D>=W0 %lld\n",n,tot,surv); for(auto&p:nsc) printf(" 2^%d:%lld",p.first,p.second); puts(""); }
