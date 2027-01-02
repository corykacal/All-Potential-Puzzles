// reads n, sizes, cuts, allowed, pair tables; checks exactness from scratch
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n,sz[8],cut_[8]; vector<vector<vector<u64>>> T; // T[x*n+y][a] bitset over y
int W;
int main(){ while(scanf("%d",&n)==1){ for(int i=0;i<n;i++)scanf("%d",sz+i);for(int i=0;i<n;i++)scanf("%d",cut_+i);
 int m;scanf("%d",&m);set<int>A;for(int i=0;i<m;i++){int s;scanf("%d",&s);A.insert(s);}
 W=0;for(int i=0;i<n;i++)W=max(W,(sz[i]+63)/64);
 T.assign(n*n,{});for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y)T[x*n+y].assign(sz[x],vector<u64>(W,0));
 static char buf[1<<16];
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)for(int a=0;a<sz[x];a++){scanf("%s",buf);for(int b=0;b<sz[y];b++)if(buf[b]=='1'){T[x*n+y][a][b/64]|=1ull<<(b%64);T[y*n+x][b][a/64]|=1ull<<(a%64);}}
 vector<u64> P; u64 mul[8];mul[0]=1;for(int i=1;i<n;i++)mul[i]=mul[i-1]*sz[i-1];
 vector<vector<u64>> dom(n,vector<u64>(W,0));
 function<void(int,u64,vector<vector<u64>>&)> rec=[&](int i,u64 code,vector<vector<u64>>&D){
  if(i==n){P.push_back(code);return;}
  for(int w=0;w<W;w++){u64 b=D[i][w];while(b){int a=w*64+__builtin_ctzll(b);b&=b-1;
   vector<vector<u64>> D2=D;bool ok=true;for(int j=i+1;j<n&&ok;j++){u64 any=0;for(int q=0;q<W;q++){D2[j][q]&=T[i*n+j][a][q];any|=D2[j][q];}if(!any)ok=false;}
   if(ok)rec(i+1,code+a*mul[i],D2);}}};
 for(int i=0;i<n;i++)for(int a=0;a<sz[i];a++)dom[i][a/64]|=1ull<<(a%64);
 rec(0,0,dom); sort(P.begin(),P.end());
 auto rd=[&](u64 c){int s=0;for(int i=0;i<n;i++){int a=c/mul[i]%sz[i];if(a>=cut_[i])s|=1<<i;}return s;};
 vector<int> par(P.size());iota(par.begin(),par.end(),0);function<int(int)>f=[&](int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;};
 set<pair<int,int>> sw;
 for(size_t k=0;k<P.size();k++)for(int i=0;i<n;i++){int a=P[k]/mul[i]%sz[i];if(a+1<sz[i]){auto it=lower_bound(P.begin(),P.end(),P[k]+mul[i]);if(it!=P.end()&&*it==P[k]+mul[i]){int j=it-P.begin();if(a+1==cut_[i])sw.insert({rd(P[k]),i});else par[f(k)]=f(j);}}}
 map<int,set<int>> comp;for(size_t k=0;k<P.size();k++)comp[rd(P[k])].insert(f(k));
 bool ok=true;string why;
 for(auto&c:comp){if(!A.count(c.first)){ok=false;why+=" badreading";}if(c.second.size()!=1){ok=false;why+=" split"+to_string(c.second.size());}}
 for(int s:A)if(!comp.count(s)){ok=false;why+=" missing";}
 for(int s:A)for(int i=0;i<n;i++)if(!(s>>i&1)&&A.count(s|1<<i)&&!sw.count({s,i})){ok=false;why+=" noswitch";}
 printf("%s poses=%zu |A|=%d%s\n",ok?"EXACT":"FAIL",P.size(),m,why.substr(0,80).c_str());fflush(stdout);}
}
