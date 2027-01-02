// test: for every S_i in Even(B), T_j in Even(W), m blocks each, <S_i,T_j>=delta, exist pairs s_i in S_i,t_j in T_j with <s_i,t_j>=delta?
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
int n,m; 
// positions: row block j at 2j, col block j at 2j+1, cyclic time; linking <S,T>= sum over t in T of prefix(S,t) where prefix=#{s in S: s<=t}
int pre[1<<8]; // prefix parity transform: pre[S] bit t= parity of S bits 0..t
int main(int c,char**v){ n=atoi(v[1]); m=atoi(v[2]); long samples=c>3?atol(v[3]):0; mt19937_64 rng(c>4?atoi(v[4]):1); int N=1<<m;
  for(int S=0;S<N;S++){int p=0,r=0; for(int t=0;t<m;t++){p^=S>>t&1; r|=p<<t;} pre[S]=r;}
  auto link=[&](int S,int T){return __builtin_parity(pre[S]&T);};
  vector<vector<int>> sub(N); vector<int> ev; for(int S=0;S<N;S++)if(__builtin_popcount(S)%2==0){ev.push_back(S); for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)if((S>>a&1)&&(S>>b&1))sub[S].push_back(1<<a|1<<b);} 
  long tot=0,bad=0; vector<int> S(n),T(n),s(n),t(n);
  function<bool(int)> f=[&](int i){ if(i==n)return true; for(int x:sub[S[i]]){bool ok=true; for(int j=0;j<i&&ok;j++)ok=!link(x,t[j]); if(!ok)continue; s[i]=x; for(int y:sub[T[i]]){ if(!link(x,y))continue; ok=true; for(int j=0;j<i&&ok;j++)ok=!link(s[j],y); if(!ok)continue; t[i]=y; if(f(i+1))return true;}} return false;};
  auto test=[&](){tot++; if(!f(0)){bad++; if(bad<4){printf("BAD S:");for(int x:S)printf(" %x",x);printf(" T:");for(int x:T)printf(" %x",x);puts("");}}};
  if(!samples){ function<void(int)> g=[&](int i){ if(i==n){test();return;} for(int x:ev){bool ok=x!=0; for(int j=0;j<i&&ok;j++)ok=!link(x,T[j]); if(!ok)continue; S[i]=x; for(int y:ev){ if(!link(x,y))continue; ok=true; for(int j=0;j<i&&ok;j++)ok=!link(S[j],y); if(!ok)continue; T[i]=y; g(i+1);} } }; g(0);} 
  else { for(long k=0;k<samples;k++){ // random: sequential choice w/ rejection
      bool good=true; for(int i=0;i<n&&good;i++){ vector<int> X; for(int x:ev){bool ok=x!=0; for(int j=0;j<i&&ok;j++)ok=!link(x,T[j]); if(ok)X.push_back(x);} S[i]=X[rng()%X.size()]; vector<int> Y; for(int y:ev){ bool ok=link(S[i],y); for(int j=0;j<i&&ok;j++)ok=!link(S[j],y); if(ok)Y.push_back(y);} if(Y.empty()){good=false;break;} T[i]=Y[rng()%Y.size()]; } if(good)test(); } }
  printf("n=%d m=%d total %ld bad %ld\n",n,m,tot,bad);
}
