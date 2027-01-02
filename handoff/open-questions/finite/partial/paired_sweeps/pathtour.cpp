// H = path 1..n, columns cost n+1 so dots 0..n in a line. Row cost: best closed tour of dots (TSP) vs best up/down tour.
#include <bits/stdc++.h>
using namespace std; typedef unsigned char uc;
int main(int c,char**v){int n=atoi(v[1]); long samples=c>2?atol(v[2]):0; double pr=c>3?atof(v[3]):0.4; mt19937_64 rng(c>4?atoi(v[4]):1); vector<pair<int,int>>E; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j}); int m=E.size(); long NG=samples?samples:1l<<m; map<int,long> h; int shown=0;
 vector<vector<int>> adj(n+1,vector<int>(n+1));
 int N=1<<n; // visited subsets of dots 1..n, start 0
 vector<uc> dp((size_t)N*(n+1)); vector<int> nu(N);
 for(long g=0;g<NG;g++){ long G=0; if(samples){for(int e=0;e<m;e++)if((rng()>>11)*0x1p-53<pr)G|=1l<<e;} else G=g;
  // interval matchings via recursion over subset of interval: compute nu on all subsets lazily: small n ok
  int nb[16]={0}; for(int e=0;e<m;e++)if(G>>e&1){nb[E[e].first]|=1<<E[e].second;nb[E[e].second]|=1<<E[e].first;}
  nu[0]=0; for(int s=1;s<N;s++){int i=__builtin_ctz(s),r=s&(s-1); int b=nu[r]; for(int q=nb[i]&r;q;q&=q-1)b=max(b,1+nu[r^(q&-q)]); nu[s]=b;}
  for(int i=0;i<=n;i++)for(int j=i;j<=n;j++){int s=((1<<j)-1)^((1<<i)-1); adj[i][j]=adj[j][i]=j-i-nu[s];}
  int best2=99; for(int s=0;s<1<<(n-1);s++){ // up visits s, down visits rest
    int cost=0,pu=0,pd=0; for(int d=1;d<n;d++){if(s>>(d-1)&1){cost+=adj[pu][d];pu=d;}else{cost+=adj[pd][d];pd=d;}} cost+=adj[pu][n]+adj[pd][n]; best2=min(best2,cost);} 
  fill(dp.begin(),dp.end(),99); dp[0]=0; for(int s=0;s<N;s++)for(int a=0;a<=n;a++){int x=dp[(size_t)s*(n+1)+a]; if(x>=best2)continue; for(int d=1;d<=n;d++)if(!(s>>(d-1)&1)){uc&y=dp[(size_t)(s|1<<(d-1))*(n+1)+d]; y=min<int>(y,x+adj[a][d]);}} int best=99; for(int d=1;d<=n;d++)best=min(best,dp[(size_t)(N-1)*(n+1)+d]+adj[d][0]);
  h[best2-best]++; if(best<best2&&shown<20){shown++; printf("tour %d updown %d G:",best,best2); for(int e=0;e<m;e++)if(G>>e&1)printf(" %d-%d",E[e].first+1,E[e].second+1); puts("");}
 } for(auto&x:h)printf("gap %d: %ld\n",x.first,x.second);}
