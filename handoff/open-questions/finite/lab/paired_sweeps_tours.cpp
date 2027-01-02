// fixed column tree T on n+1 dots; rows: best closed tour of the dots versus best tour crossing each tree edge exactly twice
#include <bits/stdc++.h>
using namespace std; typedef unsigned char uc;
int main(int c,char**v){int n=atoi(v[1]); long samples=c>2?atol(v[2]):0; double pr=c>3?atof(v[3]):0.4; mt19937_64 rng(c>4?atoi(v[4]):1);
 vector<pair<int,int>>E; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j}); int m=E.size(); long NG=samples?samples:1l<<m; int N=1<<n; int k; 
 while(cin>>k){ vector<array<int,2>> te(n); for(auto&e:te)cin>>e[0]>>e[1]; vector<vector<int>> pm(n+1,vector<int>(n+1,-1)); for(int i=0;i<=n;i++){ pm[i][i]=0; for(int r=0;r<n;r++)for(int e=0;e<n;e++){int a=te[e][0],b=te[e][1]; if(pm[i][a]>=0&&pm[i][b]<0)pm[i][b]=pm[i][a]|1<<e; if(pm[i][b]>=0&&pm[i][a]<0)pm[i][a]=pm[i][b]|1<<e;}}
  // noncrossing tours
  vector<vector<int>> tours; vector<int> p(n); iota(p.begin(),p.end(),1); do{ if(p[0]>p[n-1])continue; vector<int> cnt(n,0); int u=0; bool ok=true; vector<int> t; for(int i=0;i<=n&&ok;i++){int w=i<n?p[i]:0; t.push_back(pm[u][w]); for(int e=0;e<n;e++)if(pm[u][w]>>e&1)if(++cnt[e]>2)ok=false; u=w;} if(ok)tours.push_back(t);}while(next_permutation(p.begin(),p.end()));
  map<int,long> h; int shown=0; vector<int> nu(N); vector<uc> dp((size_t)N*(n+1));
  for(long g=0;g<NG;g++){ long G=0; if(samples){for(int e=0;e<m;e++)if((rng()>>11)*0x1p-53<pr)G|=1l<<e;} else G=g;
   int nb[16]={0}; for(int e=0;e<m;e++)if(G>>e&1){nb[E[e].first]|=1<<E[e].second;nb[E[e].second]|=1<<E[e].first;}
   nu[0]=0; for(int s=1;s<N;s++){int i=__builtin_ctz(s),r=s&(s-1); int b=nu[r]; for(int q=nb[i]&r;q;q&=q-1)b=max(b,1+nu[r^(q&-q)]); nu[s]=b;}
   int mxg=0; for(auto&t:tours){int z=0; for(int x:t)z+=nu[x]; mxg=max(mxg,z);} int best2=2*n-mxg;
   uc adj[16][16]; for(int i=0;i<=n;i++)for(int j=0;j<=n;j++)adj[i][j]=__builtin_popcount(pm[i][j])-nu[pm[i][j]];
   fill(dp.begin(),dp.end(),99); dp[0]=0; for(int s=0;s<N;s++)for(int a=0;a<=n;a++){int x=dp[(size_t)s*(n+1)+a]; if(x>=best2)continue; for(int d=1;d<=n;d++)if(!(s>>(d-1)&1)){uc&y=dp[(size_t)(s|1<<(d-1))*(n+1)+d]; y=min<int>(y,x+adj[a][d]);}} int best=99; for(int d=1;d<=n;d++)best=min(best,dp[(size_t)(N-1)*(n+1)+d]+adj[d][0]); best=min(best,best2);
   h[best2-best]++; if(best<best2&&shown<5){shown++; printf("tour %d noncrossing %d G:",best,best2); for(int e=0;e<m;e++)if(G>>e&1)printf(" %d-%d",E[e].first,E[e].second); puts("");}
  } printf("tree"); for(auto&e:te)printf(" %d-%d",e[0],e[1]); printf(" nctours %zu:",tours.size()); for(auto&x:h)printf(" gap%d:%ld",x.first,x.second); puts(""); fflush(stdout);} }
