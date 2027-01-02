// exhaustive: args n rulemask(hex as decimal list) ; enumerates all legal poses
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long u;
int n,L,N,T=3; vector<char> A;
int sw(int j,int b){ if(((b>>j)^(b>>(n-1)))&1){b^=1<<j; if(j!=n-1)b^=1<<(n-1);} return b;}
bool same(int s,int m,int t,int l){ if(!A[s]||!A[t]||abs(m-l)>1)return 0; int B=T*n; return s==t||(m/B==l/B&&(s^t)==(1<<(m/B)));}
bool fr(int j,int p,int k,int q){int s=sw(j,p/L),m=p%L; if(m%T!=1%T||!A[s])return 0;int i=m/T/n,kk=m/T%n; int t=s^(1<<i); if(!A[t]||kk!=k)return 0;int a=sw(k,s),b=sw(k,t);if(a>b)swap(a,b);return a<=q/L&&q/L<=b;}
bool ok(int j,int p,int k,int q){return same(sw(j,p/L),p%L,sw(k,q/L),q%L)||fr(j,p,k,q)||fr(k,q,j,p);}
int main(int c,char**v){n=atoi(v[1]);double dens=atof(v[2]);int seed=atoi(v[3]),runs=atoi(v[4]);if(c>5)T=atoi(v[5]);L=T*n*n;N=L<<n;mt19937 g(seed);
 for(int r=0;r<runs;r++){A.assign(1<<n,0);string S;for(int s=0;s<1<<n;s++){A[s]=(g()%1000)<dens*1000;S+=A[s]?'1':'0';}
  typedef vector<u> B;int W=(N+63)/64;vector<vector<vector<B>>>t(n,vector<vector<B>>(n));
  for(int j=0;j<n;j++)for(int k=j+1;k<n;k++){t[j][k].assign(N,B(W));for(int p=0;p<N;p++)for(int q=0;q<N;q++)if(ok(j,p,k,q))t[j][k][p][q/64]|=1ull<<(q%64);}
  vector<u> P; 
  function<void(int,u,vector<B>&)> go=[&](int d,u key,vector<B>&l){ if(d==n){P.push_back(key);return;}
   for(int w=0;w<W;w++)for(u x=l[d][w];x;x&=x-1){int a=w*64+__builtin_ctzll(x);auto l2=l;bool g=1;for(int e=d+1;e<n&&g;e++){bool any=0;for(int y=0;y<W;y++){l2[e][y]&=t[d][e][a][y];any|=l2[e][y]!=0;}g=any;}if(g)go(d+1,key*N+a,l2);}};
  vector<B> l(n,B(W,~0ull));for(auto&b:l)if(N%64)b[W-1]=(1ull<<(N%64))-1;
  go(0,0,l);sort(P.begin(),P.end());
  vector<int>up(P.size());iota(up.begin(),up.end(),0);function<int(int)>rt=[&](int x){while(up[x]!=x)x=up[x]=up[up[x]];return x;};
  auto rd=[&](u p){int s=0;for(int j=n-1;j>=0;j--){if((ll)(p%N)>=N/2)s|=1<<j;p/=N;}return s;};
  ll pieces=P.size();set<pair<int,int>>ch;set<int>seen;bool bad=0;
  for(size_t x=0;x<P.size();x++){int s=rd(P[x]);seen.insert(s);if(!A[s])bad=1;u w=1,q=P[x];for(int j=n-1;j>=0;j--,w*=N){if(q%N+1<(u)N){auto it=lower_bound(P.begin(),P.end(),P[x]+w);if(it!=P.end()&&*it==P[x]+w){int y=it-P.begin();int z=rd(*it);if(z==s){int a=rt(x),b=rt(y);if(a!=b)up[a]=b,pieces--;}else ch.insert({s,z});}}q/=N;}}
  int al=0,ed=0;for(int s=0;s<1<<n;s++)if(A[s]){al++;for(int i=0;i<n;i++)if(!(s>>i&1)&&A[s|1<<i])ed++;}
  printf("%s poses %zu settings %d seen %zu pieces %lld edges %d ch %zu %s\n",S.c_str(),P.size(),al,seen.size(),pieces,ed,ch.size(),bad||pieces!=al||(int)seen.size()!=al||(int)ch.size()!=ed?"FAIL":"ok");fflush(stdout);}
}
