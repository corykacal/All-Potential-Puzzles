// all rules on five switches without a seven-of-eight corner, connected, with two walls that cross and touch
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <unordered_set>
#include <cstring>
using namespace std; typedef uint32_t u32;
static int faces3[8][1]; 
int main(){
  // 4-switch data
  vector<u32> f3,f2;
  for(int i=0;i<4;i++)for(int b=0;b<2;b++){u32 m=0;for(int v=0;v<16;v++)if(((v>>i)&1)==b)m|=1u<<v;f3.push_back(m);}
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int b=0;b<4;b++){u32 m=0;for(int v=0;v<16;v++)if(((v>>i)&1)==(b&1)&&((v>>j)&1)==(b>>1))m|=1u<<v;f2.push_back(m);}
  vector<u32> good; for(u32 r=0;r<65536;r++){bool ok=true;for(u32 m:f3)if(__builtin_popcount(r&m)==7){ok=false;break;}if(ok)good.push_back(r);}
  // classes of 4
  vector<vector<int>> g4; int p[4]={0,1,2,3}; do{for(int f=0;f<16;f++){vector<int>m(16);for(int v=0;v<16;v++){int u=0;for(int i=0;i<4;i++)if(v>>i&1)u|=1<<p[i];m[v]=u^f;}g4.push_back(m);}}while(next_permutation(p,p+4));
  vector<char> seen(65536,0); vector<u32> reps; for(u32 r:good){if(seen[r])continue;reps.push_back(r);for(auto&m:g4){u32 c=0;for(int v=0;v<16;v++)if(r>>v&1)c|=1u<<m[v];seen[c]=1;}}
  printf("good4 %zu reps %zu\n",good.size(),reps.size());
  // group of 5
  static u32 T[3840][4][256]; int ng=0; int q[5]={0,1,2,3,4}; do{for(int f=0;f<32;f++){int m[32];for(int v=0;v<32;v++){int u=0;for(int i=0;i<5;i++)if(v>>i&1)u|=1<<q[i];m[v]=u^f;}
    for(int k=0;k<4;k++)for(int b=0;b<256;b++){u32 c=0;for(int t=0;t<8;t++)if(b>>t&1)c|=1u<<m[8*k+t];T[ng][k][b]=c;}ng++;}}while(next_permutation(q,q+5));
  auto canon=[&](u32 r){u32 best=~0u;for(int g=0;g<ng;g++){u32 c=T[g][0][r&255]|T[g][1][r>>8&255]|T[g][2][r>>16&255]|T[g][3][r>>24];if(c<best)best=c;}return best;};
  static const u32 D[5]={0xAAAAAAAAu,0xCCCCCCCCu,0xF0F0F0F0u,0xFF00FF00u,0xFFFF0000u};
  auto sh=[&](u32 x,int i){return ((x&D[i])>>(1<<i))|((x&~D[i])<<(1<<i));};
  auto flood=[&](u32 s,u32 in){while(1){u32 n=s;for(int i=0;i<5;i++)n|=sh(s,i);n&=in;if(n==s)return s;s=n;}};
  long tot=0,conn=0,mix=0; unordered_set<u32> cls,all;
  for(u32 r0:reps){
    for(u32 r1:good){ bool ok=true; for(u32 m:f2){int a=__builtin_popcount(r0&m),b=__builtin_popcount(r1&m); if(a+b==7){ok=false;break;}} if(!ok)continue; tot++;
      u32 r=r0|(r1<<16); if(!r)continue; if(flood(r&-r,r)!=r)continue; conn++;
      // walls
      u32 W[5]; for(int i=0;i<5;i++)W[i]=r&sh(r,i);
      bool mixed=false;
      for(int i=0;i<5&&!mixed;i++){u32 left=W[i];while(left&&!mixed){u32 h=flood(left&-left,W[i]);left&=~h;
         for(int j=i+1;j<5&&!mixed;j++){u32 l2=W[j]&h;while(l2){ u32 k=flood(l2&-l2,W[j]); l2&=~k; u32 c=h&k; u32 cr=c&sh(sh(r,i),j); if(cr&&cr!=c){mixed=true;break;} } } } }
      if(mixed){mix++; cls.insert(canon(r));}
    }}
  printf("pairs without corner %ld connected %ld mixed %ld classes %zu\n",tot,conn,mix,cls.size());
  FILE*o=fopen("mixed5.txt","w"); vector<u32> v(cls.begin(),cls.end()); sort(v.begin(),v.end()); for(u32 x:v)fprintf(o,"%u\n",x); fclose(o);
}
