// generic ring board: rings = cyclic lists of places, doors on edges with shape masks.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
struct Board{ int n,k; vector<vector<int>> ring; vector<int> cnt; 
  vector<vector<u64>> C; u64 total; vector<vector<u32>> nx; vector<unsigned char> st; // st[rank*n+place]
  u64 multi(vector<int>&c){u64 r=1;int s=0;for(int x:c){s+=x;r=r*C[s][x];}return r;}
  u64 rank(const unsigned char*s){ vector<int>c=cnt; u64 m=total,r=0; int left=n;
    // multinomial ranking: number of arrangements with first symbol t = m*c[t]/left
    for(int i=0;i<n;i++){ for(int t=0;t<s[i];t++) if(c[t]) r+=m*c[t]/left; m=m*c[s[i]]/left; c[s[i]]--; left--; } return r;}
  void init(){ C.assign(65,vector<u64>(65,0)); for(int i=0;i<65;i++){C[i][0]=1;for(int j=1;j<=i&&j<40;j++)C[i][j]=C[i-1][j-1]+(j<=i-1?C[i-1][j]:0);}
    k=cnt.size(); total=multi(cnt); st.resize(total*n); vector<unsigned char>s; for(int t=0;t<k;t++)for(int i=0;i<cnt[t];i++)s.push_back(t);
    u64 q=0; do{ memcpy(&st[q*n],s.data(),n); q++; }while(next_permutation(s.begin(),s.end()));
    assert(q==total);
    nx.assign(ring.size(),vector<u32>(total)); vector<unsigned char>u(n);
    for(u64 i=0;i<total;i++) for(size_t r=0;r<ring.size();r++){ memcpy(u.data(),&st[i*n],n); auto&R=ring[r]; int L=R.size(); for(int j=0;j<L;j++)u[R[(j+1)%L]]=st[i*n+R[j]]; nx[r][i]=rank(u.data()); } }
  struct Door{int r,e;u32 mask;};
  vector<u32> uf; u32 find(u32 x){while(uf[x]!=x){uf[x]=uf[uf[x]];x=uf[x];}return x;}
  bool go(const vector<Door>&D,int r,u64 i){ for(auto&d:D) if(d.r==r && !(d.mask>>st[i*n+ring[r][d.e]]&1))return false; return true;}
  u32 comps(const vector<Door>&D){ uf.resize(total); iota(uf.begin(),uf.end(),0u); u32 c=total; for(size_t r=0;r<ring.size();r++)for(u64 i=0;i<total;i++)if(go(D,r,i)){u32 a=find(i),b=find(nx[r][i]);if(a!=b){uf[a]=b;c--;}} return c;}
  // size of largest component, number of components
  pair<u32,u32> big(const vector<Door>&D){u32 c=comps(D);vector<u32>z(total,0);u32 m=0;for(u64 i=0;i<total;i++)m=max(m,++z[find(i)]);return{c,m};}
  // can a set of states be isolated?
  u64 isolated(const vector<Door>&D){ vector<char>t(total,0); for(size_t r=0;r<ring.size();r++)for(u64 i=0;i<total;i++)if(go(D,r,i)&&nx[r][i]!=i){t[i]=1;t[nx[r][i]]=1;} u64 c=0;for(char x:t)c+=!x;return c;}
};
inline Board two(int a,int i,int b,int j,vector<int>cnt){ // crossings at place 0 and place 1
  Board B; B.n=a+b-2; vector<int>A(a),Q(b); int id=2; for(int x=0;x<a;x++)A[x]=x==0?0:x==i?1:id++; for(int x=0;x<b;x++)Q[x]=x==0?0:x==j?1:id++; B.ring={A,Q}; B.cnt=cnt; B.init(); return B;}
