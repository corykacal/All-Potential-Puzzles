// max of (steps - poses) over all machines without legal squares, board W x H, 3 levels
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int H=atoi(v[1]),WM=atoi(v[2]);int N=1<<H;vector<int>best(WM+1,-999);
 vector<array<int,3>> bb(WM+1);
 int full=N-1;auto rev=[&](int a){int r=0;for(int i=0;i<H;i++)if(a>>i&1)r|=1<<(H-1-i);return r;};
 for(int b0=0;b0<N;b0++)for(int b2=b0;b2<N;b2++)for(int b1=0;b1<N;b1++){
  if(make_tuple(min(rev(b0),rev(b2)),max(rev(b0),rev(b2)),rev(b1))<make_tuple(b0,b2,b1))continue;
  // distinct states
  vector<array<int,3>> S;set<array<int,3>> seen;int un=b0|b1|b2;
  for(int a=0;a<8;a++)for(int r=un;;r=(r-1)&un){array<int,3>s={a&1?r&b0:0,a&2?r&b1:0,a&4?r&b2:0};
    int p=s[0]&s[1],q=s[1]&s[2];if(!(p&p>>1)&&!(q&q>>1))seen.insert(s);if(!r)break;}
  S.assign(seen.begin(),seen.end());int n=S.size();
  vector<int> self(n),sq0(n),sq1(n),sq2(n),p(n),q(n);
  for(int i=0;i<n;i++){auto&s=S[i];int e=0;for(int k=0;k<3;k++)e+=__builtin_popcount(s[k]&s[k]>>1)-__builtin_popcount(s[k]);
    e+=__builtin_popcount(s[0]&s[1])+__builtin_popcount(s[1]&s[2]);self[i]=e;sq0[i]=s[0]&s[0]>>1;sq1[i]=s[1]&s[1]>>1;sq2[i]=s[2]&s[2]>>1;p[i]=s[0]&s[1];q[i]=s[1]&s[2];}
  vector<vector<pair<int,int>>> T(n);
  for(int i=0;i<n;i++)for(int j=0;j<=i;j++)if(!((sq0[i]&sq0[j])|(sq1[i]&sq1[j])|(sq2[i]&sq2[j])|(p[i]&p[j])|(q[i]&q[j]))){
    int h=__builtin_popcount(S[i][0]&S[j][0])+__builtin_popcount(S[i][1]&S[j][1])+__builtin_popcount(S[i][2]&S[j][2]);
    T[i].push_back({j,h});if(i!=j)T[j].push_back({i,h});}
  vector<int> D=self;
  for(int w=1;w<=WM;w++){int m=*max_element(D.begin(),D.end());if(m>best[w]){best[w]=m;bb[w]={b0,b1,b2};}
    vector<int>E(n,-999);if(w<WM)for(int j=0;j<n;j++)for(auto&t:T[j])E[j]=max(E[j],D[t.first]+t.second+self[j]);D=E;}
 }
 printf("H=%d:",H);for(int w=1;w<=WM;w++)printf(" W%d:%d(%x,%x,%x)",w,best[w],bb[w][0],bb[w][1],bb[w][2]);puts("");}
