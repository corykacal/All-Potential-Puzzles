// connectivity, one plain piece, doors (0,1) on both rings, b bells. usage: N1 c1 N2 c2 b
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int main(int c,char**v){int N1=atoi(v[1]),c1=atoi(v[2]),N2=atoi(v[3]),c2=atoi(v[4]),b=atoi(v[5]);int n=N1+N2-2;vector<int>Q[2];int q=N1;for(int i=0;i<N1;i++)Q[0].push_back(i);for(int i=0;i<N2;i++)Q[1].push_back(i==0?0:i==c2?c1:q++);
 size_t S=(size_t)n<<n; vector<int>f(S,-1); auto ok=[&](size_t s){int z=s>>n;u32 m=s&((1u<<n)-1);return !(m>>z&1)&&__builtin_popcount(m)==b;};
 for(size_t s=0;s<S;s++)if(ok(s))f[s]=s; auto fd=[&](int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;};
 long tot=0;for(size_t s=0;s<S;s++)if(f[s]>=0){tot++;int z=s>>n;u32 m=s&((1u<<n)-1);for(int r=0;r<2;r++){ // forward turn: piece at X passes door
   int x=z==0?2:(m&1); if((r==0&&x==1)||(r==1&&x==0))continue; u32 t=m;int nz=z;int N=Q[r].size();u32 cl=0;for(int k:Q[r])cl|=1u<<k;t&=~cl;for(int k=0;k<N;k++){int to=Q[r][(k+1)%N];if(m>>Q[r][k]&1)t|=1u<<to;if(Q[r][k]==z)nz=to;}
   int a=fd(s),d=fd(((size_t)nz<<n)|t);if(a!=d)f[a]=d;}}
 map<int,long>cn;for(size_t s=0;s<S;s++)if(f[s]>=0)cn[fd(s)]++;long big=0;for(auto&x:cn)big=max(big,x.second);printf("%d %d %d %d p1 b%d: comps %zu biggest %ld of %ld\n",N1,c1,N2,c2,b,cn.size(),big,tot);}
