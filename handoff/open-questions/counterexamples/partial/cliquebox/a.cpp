// own check of the clique box: rules are literal lists, switches are real pieces that stay fixed during play.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef vector<pair<int,int>> Rule; // piece,value
int N,P,K; // P switches first: pieces 0..P-1 switches, then N x, then hidden
vector<Rule> R; int id[9][9];
int build(vector<int> leaves,int&next,vector<Rule>&out){ // balanced: returns piece that implies an on leaf
  if(leaves.size()==1) return leaves[0];
  int h=leaves.size()/2; vector<int>a(leaves.begin(),leaves.begin()+h),b(leaves.begin()+h,leaves.end());
  int l=build(a,next,out),r=build(b,next,out); int y=next++; out.push_back({{y,0},{l,1},{r,1}}); return y;}
void make(int n,int kind){N=n;P=n*(n-1)/2;R.clear();int c=0;for(int v=0;v<n;v++)for(int u=0;u<v;u++)id[u][v]=id[v][u]=c++;
  for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)R.push_back({{P+u,0},{P+v,0},{id[u][v],1}});
  int nx=P+n;
  if(n<=3){Rule r;for(int i=0;i<n;i++)r.push_back({P+i,1});R.push_back(r);}
  else if(kind==0){ int y=nx++;R.push_back({{P,1},{P+1,1},{y,1}});for(int i=2;i<n-2;i++){int z=nx++;R.push_back({{y,0},{P+i,1},{z,1}});y=z;}R.push_back({{y,0},{P+n-2,1},{P+n-1,1}});}
  else { Rule r;int at=0;for(int b=0;b<3;b++){int sz=(n-at+(2-b))/(3-b);vector<int>l;for(int i=0;i<sz;i++)l.push_back(P+at+i);at+=sz;r.push_back({build(l,nx,R),1});}R.push_back(r);}
  K=nx-P;}
int f[1<<16];int fd(int a){while(f[a]!=a)a=f[a]=f[f[a]];return a;}
int main(int c,char**v){int n=atoi(v[1]),kind=atoi(v[2]);long samples=c>3?atol(v[3]):0;make(n,kind);
  // each state needs a set of switches on; -1 when a rule without a switch fails
  vector<long>need(1<<K);for(int s=0;s<1<<K;s++){long q=0;for(auto&r:R){bool ok=false;int sw=-1;for(auto&l:r){if(l.first<P)sw=l.first;else if(((s>>(l.first-P))&1)==l.second)ok=true;}if(!ok){if(sw<0){q=-1;break;}q|=1L<<sw;}}need[s]=q;}
  int big=0;for(auto&r:R)big=max(big,(int)r.size());
  vector<int>st;for(int s=0;s<1<<K;s++)if(need[s]>=0)st.push_back(s);
  long tot=samples?samples:1L<<P,bad=0;mt19937_64 g(5);size_t maxl=0;vector<char>leg(1<<K);
  for(long t=0;t<tot;t++){long G=samples?(long)(g()&((1L<<P)-1)):t; if(samples&&t%3==1)G|=g()&((1L<<P)-1); if(samples&&t%3==2)G&=g();
    vector<int>L;for(int s:st)if(!(need[s]&~G)){L.push_back(s);leg[s]=1;f[s]=s;}
    maxl=max(maxl,L.size());long Q=0;
    for(int s:L)for(int i=0;i<K;i++){int u=s^(1<<i);if(u>s||!leg[u])continue;int a=__builtin_ctz(s),b=__builtin_ctz(u);if(a==b)f[fd(s)]=fd(u);else Q|=1L<<id[a][b];}
    int roots[9];for(int i=0;i<n;i++)roots[i]=-1;bool ok=Q==G;
    for(int s:L){int a=__builtin_ctz(s);if(a>=n){ok=false;break;}int r=fd(s);if(roots[a]<0)roots[a]=r;else if(roots[a]!=r)ok=false;}
    for(int i=0;i<n;i++)if(roots[i]<0)ok=false;
    if(!ok&&bad++<3)printf("BAD graph %ld\n",G);for(int s:L)leg[s]=0;}
  printf("N=%d %s pieces=%d rules=%zu longest=%d switches=%d graphs=%ld bad=%ld most legal states=%zu\n",n,kind?"balanced":"chain",K,R.size(),big,P,tot,bad,maxl);}
