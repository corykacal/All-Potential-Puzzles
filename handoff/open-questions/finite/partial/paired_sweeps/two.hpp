// exact two-visit price by iterative deepening with a visited table
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
struct Two{ int n; u32 g[16],h[16]; u32 full; 
  struct St{ u32 P,RO,RC,CO,CC; array<unsigned short,12> D; bool operator==(const St&o)const{return P==o.P&&RO==o.RO&&RC==o.RC&&CO==o.CO&&CC==o.CC&&D==o.D;} };
  struct H{ size_t operator()(const St&s)const{u64 x=s.P; auto mix=[&](u64 v){x=(x^v)*0x9E3779B97F4A7C15ull; x^=x>>29;}; mix(s.RC|(u64)s.RO<<16|(u64)s.CO<<32|(u64)s.CC<<48); for(int i=0;i<12;i+=4)mix(s.D[i]|(u64)s.D[i+1]<<16|(u64)s.D[i+2]<<32|(u64)s.D[i+3]<<48); return x;}};
  unordered_map<St,int,H> seen; vector<int> word; long nodes; long cap=-1;
  int lb(const St&s){ // remaining visits minus bound on pairs
    int tot=0; int c2=0; for(int side=0;side<2;side++){ u32 open=side?s.CO:s.RO, cl=side?s.CC:s.RC; u32*a=side?h:g; u32 alive=full&~cl; int pot=0; for(u32 q=alive;q;q&=q-1){int i=__builtin_ctz(q); int r=(open>>i&1)?1:2; tot+=r; pot+=min(r,__builtin_popcount(a[i]&alive));} c2+=pot/2; } return tot-c2; }
  bool ok(const St&s){ // fixed bits consistent
    if((full&~(s.CO|s.CC))&s.RC)return false; // column j unopened but row j finished
    for(u32 q=s.CO&~s.CC;q;q&=q-1){int j=__builtin_ctz(q); u32 R=(s.P^s.D[j])&s.RC; if(R!=(s.RC&(1u<<j)))return false;} 
    return true; }
  bool dfs(const St&s,int left,int last){ // last: previous sweep code for ordering within a block
    nodes++; if(cap>0&&nodes>cap)return false; if(s.RC==full&&s.CC==full)return true; if(lb(s)>left)return false; auto it=seen.find(s); if(it!=seen.end()&&it->second>=left)return false; seen[s]=left;
    auto row=[&](u32 a)->bool{ St t=s; t.P^=a; t.RC|=a&s.RO; t.RO|=a; if(!ok(t))return false; word.push_back(a); if(dfs(t,left-1,0))return true; word.pop_back(); return false; };
    auto col=[&](u32 b)->bool{ St t=s; for(u32 q=b;q;q&=q-1){int j=__builtin_ctz(q); if(s.CO>>j&1){ if((s.P^s.D[j])!=(1u<<j))return false; t.CC|=1u<<j; t.D[j]=0;} else {t.CO|=1u<<j; t.D[j]=s.P;}} if(!ok(t))return false; word.push_back(-(int)b); if(dfs(t,left-1,0))return true; word.pop_back(); return false;};
    for(u32 q=full&~s.CC;q;q&=q-1){int i=__builtin_ctz(q); for(u32 z=h[i]&~s.CC;z;z&=z-1){int j=__builtin_ctz(z); if(j>i&&col(1u<<i|1u<<j))return true;} if(col(1u<<i))return true;}
    for(u32 q=full&~s.RC;q;q&=q-1){int i=__builtin_ctz(q); for(u32 z=g[i]&~s.RC;z;z&=z-1){int j=__builtin_ctz(z); if(j>i&&row(1u<<i|1u<<j))return true;} if(row(1u<<i))return true;}
    return false; }
  void init(int n_,const vector<pair<int,int>>&G,const vector<pair<int,int>>&Hh){ n=n_; full=(1u<<n)-1; memset(g,0,sizeof g); memset(h,0,sizeof h); for(auto&e:G){g[e.first]|=1u<<e.second; g[e.second]|=1u<<e.first;} for(auto&e:Hh){h[e.first]|=1u<<e.second;h[e.second]|=1u<<e.first;} }
  // is there a two-visit script of cost <= L ?
  bool can(int L){ seen.clear(); word.clear(); nodes=0; St s; s.P=s.RO=s.RC=s.CO=s.CC=0; s.D.fill(0); return dfs(s,L,0);} 
};
inline string show(const vector<int>&w){ string s; for(int x:w){ s+=x>0?" R":" C"; for(int a=abs(x),i=0;a>>i;i++)if(a>>i&1)s+=char(i<9?'1'+i:'a'+i-9);} return s;}
inline bool valid(int n,const vector<int>&w){ vector<u32> M(n,0); u32 P=0,Q=0; for(int x:w){ if(x>0)P^=x; else {Q^=-x; for(int i=0;i<n;i++)if(P>>i&1)M[i]^=-x;}} if(P||Q)return false; for(int i=0;i<n;i++)if(M[i]!=(1u<<i))return false; return true;}
