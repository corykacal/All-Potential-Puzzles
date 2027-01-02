#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int n; ll D[20],a[20],P[20]; vector<int> M[20]; ll cnt[20],tied[20],topt[20];
ll val(int s){ ll v=0; for(int i=0;s>>i;i++) if(s>>i&1) v+=a[i+1]; return v; }
// admissible: every subset T1+{r} ok
unordered_map<int,char> memo[20];
bool inM(int r,int s){ for(int x:M[r]) if(x==s) return true; return false; }
bool setok(int T){ // all subsets with max r: value rule; enough to check for each r in T the part T1=T below r and, since subsets of T1 have smaller values, only equality matters for T1 itself
  for(int r=1;T>>(r-1);r++) if(T>>(r-1)&1){ int T1=T&((1<<(r-1))-1); ll v=val(T1); if(v>P[r]||(v==P[r]&&!inM(r,T1))) return false; } return true; }
void rec(int m,int ties){ if(m>n) return; map<ll,vector<int>> lev; int lim=m>=2?1<<(m-2):1; for(int T=0;T<lim;T++) if(!(T&(T>>1))&&setok(T)) lev[val(T)].push_back(T);
  for(auto&p:lev){ int k=p.second.size(); for(int x=1;x<(1<<k);x++){ M[m].clear(); for(int i=0;i<k;i++) if(x>>i&1) M[m].push_back(p.second[i]); int t=ties+(M[m].size()>1); cnt[m]++; if(t) tied[m]++; if(ties) topt[m]++; P[m]=p.first; D[m]=2*(1+D[m-1]-P[m]); a[m]=D[m]-D[m-1]-1; rec(m+1,t);} } }
int main(int c,char**v){ n=atoi(v[1]); rec(1,0); for(int m=1;m<=n;m++) printf("%d rules %lld tied %lld tied below the top %lld\n",m,cnt[m],tied[m],topt[m]); }
