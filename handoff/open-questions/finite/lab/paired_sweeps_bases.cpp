// n<=5: all scripts with n+1 alternations (bases of F2^n). Compare min over all with min over two-visit ones, for all (G,H).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned char uc;
int n,m; vector<pair<int,int>> E; 
int main(int c,char**v){ n=atoi(v[1]); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j}); m=E.size(); int N=1<<n,NG=1<<m;
  // nu[G][mask] max matching
  vector<vector<uc>> wl(N,vector<uc>(NG)); // wl[mask][G]=|mask|-nu
  for(int G=0;G<NG;G++){ vector<int> nu(N,0); for(int s=1;s<N;s++){int i=__builtin_ctz(s); int r=s^(1<<i); nu[s]=nu[r]; for(int e=0;e<m;e++)if(G>>e&1){int q=(1<<E[e].first)|(1<<E[e].second); if((q&s)==q&&(q>>i&1))nu[s]=max(nu[s],1+nu[s^q]);}} for(int s=0;s<N;s++)wl[s][G]=__builtin_popcount(s)-nu[s]; }
  vector<vector<int>> perms; vector<int> p(n); iota(p.begin(),p.end(),0); do perms.push_back(p); while(next_permutation(p.begin(),p.end()));
  vector<vector<int>> pmask; for(auto&q:perms){vector<int> t(N); for(int s=0;s<N;s++){int r=0; for(int i=0;i<n;i++)if(s>>i&1)r|=1<<q[i]; t[s]=r;} pmask.push_back(t);} 
  set<array<u64,2>> raw,canon; vector<int> P(n);
  auto pack=[&](vector<int> a){sort(a.begin(),a.end()); u64 r=0; for(int x:a)r=r<<8|x; return r;};
  long cntall=0;
  vector<array<u64,2>> all;
  function<void(int,u64)> rec=[&](int k,u64 span){ if(k==n){ cntall++; 
      // inverse transpose
      vector<int> A(n); // rows A[j]=P_j as row vector, find b_j with sum_j P_j[i] b_j[l]=delta
      // matrix X with rows P_j ; X^T B = I -> B=(X^T)^-1, B row j=b_j . Solve: augment X^T (rows i: bits j) with I
      vector<int> L(n,0),R(n); for(int i=0;i<n;i++){for(int j=0;j<n;j++)if(P[j]>>i&1)L[i]|=1<<j; R[i]=1<<i;}
      for(int j=0;j<n;j++){int q=j; while(!(L[q]>>j&1))q++; swap(L[q],L[j]);swap(R[q],R[j]); for(int i=0;i<n;i++)if(i!=j&&(L[i]>>j&1)){L[i]^=L[j];R[i]^=R[j];}}
      vector<int> b(R); int s=0; for(int x:b)s^=x; b.push_back(s); vector<int> a; int pr=0; for(int j=0;j<n;j++){a.push_back(pr^P[j]);pr=P[j];} a.push_back(pr);
      all.push_back({pack(a),pack(b)}); return; }
    for(int x=1;x<N;x++)if(!(span>>x&1)){ P[k]=x; u64 sp=span; for(int y=0;y<N;y++)if(span>>y&1)sp|=1ull<<(x^y); rec(k+1,sp);} };
  // symmetry: P1 may be relabeled to 2^k-1
  for(int k=1;k<=n;k++){P[0]=(1<<k)-1; rec(1,1ull|1ull<<P[0]);}
  sort(all.begin(),all.end()); all.erase(unique(all.begin(),all.end()),all.end());
  auto unp=[&](u64 r){vector<int>a; for(int i=0;i<=n;i++){a.push_back(r&255);r>>=8;} return a;};
  for(auto&s:all){ auto a=unp(s[0]),b=unp(s[1]); array<u64,2> best={~0ull,~0ull}; for(auto&t:pmask){vector<int> x,y; for(int i:a)x.push_back(t[i]); for(int i:b)y.push_back(t[i]); best=min(best,{pack(x),pack(y)});} canon.insert(best);} 
  fprintf(stderr,"scripts %ld multiset pairs %zu canonical %zu\n",cntall,all.size(),canon.size());
  // for each canonical, tables
  map<pair<int,int>,int> id; for(int e=0;e<m;e++)id[E[e]]=id[{E[e].second,E[e].first}]=e;
  vector<vector<int>> gi; for(auto&q:perms){vector<int> t(NG,0); vector<int> em(m); for(int e=0;e<m;e++)em[e]=1<<id[{q[E[e].first],q[E[e].second]}]; for(int G=1;G<NG;G++)t[G]=t[G&(G-1)]|em[__builtin_ctz(G)]; gi.push_back(t);} 
  vector<uc> f((size_t)NG*NG,255),f2((size_t)NG*NG,255); int two=0;
  for(auto&s:canon){ auto a=unp(s[0]),b=unp(s[1]); vector<uc> ga(NG,0),gb(NG,0); int ta=0,tb=0; for(int x:a){for(int G=0;G<NG;G++)ga[G]+=wl[x][G]; ta+=__builtin_popcount(x);} for(int x:b){for(int G=0;G<NG;G++)gb[G]+=wl[x][G]; tb+=__builtin_popcount(x);} bool t2=(ta==2*n&&tb==2*n); two+=t2;
    for(int G=0;G<NG;G++){ uc*r=&f[(size_t)G*NG]; uc g=ga[G]; for(int H=0;H<NG;H++)r[H]=min<uc>(r[H],g+gb[H]); if(t2){r=&f2[(size_t)G*NG]; for(int H=0;H<NG;H++)r[H]=min<uc>(r[H],g+gb[H]);} } }
  fprintf(stderr,"two-visit classes %d\n",two);
  // symmetrize over S_n and swap
  auto path=[&](int G){int b=99; for(auto&q:perms){int x=1; for(int i=0;i+1<n;i++)x+=!(G>>id[{q[i],q[i+1]}]&1); b=min(b,x);} return b;}; vector<int> pa(NG); for(int G=0;G<NG;G++)pa[G]=path(G);
  long pairs=0,bad=0; map<array<int,3>,int> hist; vector<char> seenG(NG,0);
  for(int G=0;G<NG;G++){ bool can=true; for(auto&t:gi)if(t[G]<G){can=false;break;} if(!can)continue; vector<int> stab; for(size_t q=0;q<gi.size();q++)if(gi[q][G]==G)stab.push_back(q);
    for(int H=0;H<NG;H++){ bool ok=true; for(int q:stab)if(gi[q][H]<H){ok=false;break;} if(!ok)continue; int hc=NG; for(auto&t:gi)hc=min(hc,t[H]); if(hc<G)continue;
      int x=255,y=255; for(auto&t:gi){ size_t g=t[G],h=t[H]; x=min<int>(x,min(f[g*NG+h],f[h*NG+g])); y=min<int>(y,min(f2[g*NG+h],f2[h*NG+g])); }
      int ord=99; for(auto&q:perms){int z=2; for(int i=0;i+1<n;i++){int e=id[{q[i],q[i+1]}]; z+=!(G>>e&1)+!(H>>e&1);} ord=min(ord,z);} 
      pairs++; bad+=x!=y; printf("%d %d f=%d f2=%d lower=%d order=%d common=%d%s\n",G,H,x,y,2*n+pa[G]+pa[H],2*n+ord,2*n+2*pa[G&H],x!=y?" BAD":""); hist[{x!=y,y-(2*n+pa[G]+pa[H]),2*n+ord-y}]++; } }
  fprintf(stderr,"pairs %ld bad %ld\n",pairs,bad); for(auto&h:hist)fprintf(stderr,"bad=%d f2-lower=%d order-f2=%d : %d\n",h.first[0],h.first[1],h.first[2],h.second);
}
