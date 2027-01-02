#define main main0
#include "t.cpp"
#undef main
// test: with base links arbitrary single cycles, number of cycles after switching M equals 1 + corank A[M]
int crank(vector<u> A,u M){int k=__builtin_popcount(M);int r=0;vector<u>R;for(size_t i=0;i<A.size();i++)if(M>>i&1)R.push_back(A[i]&M);while(R.size()){u x=R.back();R.pop_back();if(x){r++;u b=x&-x;for(auto&y:R)if(y&b)y^=x;}}return k-r;}
int main(int c,char**v){S0=atoi(v[1])*1234567ull+99;n=atoi(v[2]);int k=atoi(v[3]);long N=atol(v[4]);for(int i=0;i<20;i++)rng();long bad=0,ok=0;map<int,long>h;int L=n-1; // vertex v = n-1, cycle 0..L-1
 for(long it=0;it<N;it++){vector<int>E(L);iota(E.begin(),E.end(),0);for(int i=L-1;i>0;i--)swap(E[i],E[rnd(i+1)]);int e[6][4];int a[6],b[6],tw[6];bool g=1;for(int i=0;i<k;i++){a[i]=min(E[2*i],E[2*i+1]);b[i]=max(E[2*i],E[2*i+1]);int d=(b[i]-a[i]);if(d==1||d==L-1)g=0;tw[i]=rnd(2);int x=a[i],x1=(x+1)%L,y=b[i],y1=(y+1)%L;
    // edges x-x1, y-y1. orientable split: x-y1, x1-y. twisted: x-y, x1-y1. sw: bc,BC -> bC,Bc
    e[i][0]=x;e[i][1]=x1;if(!tw[i]){e[i][2]=y;e[i][3]=y1;}else{e[i][2]=y1;e[i][3]=y;}}
  if(!g)continue;vector<u>A(k,0);for(int i=0;i<k;i++){A[i]|=(u)tw[i]<<i;for(int j=0;j<k;j++)if(i!=j){bool in1=a[i]<a[j]&&a[j]<b[i],in2=a[i]<b[j]&&b[j]<b[i];if(in1!=in2)A[i]|=1u<<j;}}
  for(u M=0;M<1u<<k;M++){ // multigraph cycles: use union count on edges (2-cycles allowed)
    vector<array<int,2>>adj(L,{-1,-1});vector<array<int,2>>ed;vector<char>rm(L,0);for(int i=0;i<k;i++)if(M>>i&1){rm[a[i]]=rm[b[i]]=1;ed.push_back({e[i][0],e[i][3]});ed.push_back({e[i][2],e[i][1]});}
    for(int i=0;i<L;i++)if(!rm[i])ed.push_back({i,(i+1)%L});vector<int>p(L);iota(p.begin(),p.end(),0);function<int(int)>f=[&](int x){return p[x]==x?x:p[x]=f(p[x]);};for(auto&q:ed)p[f(q[0])]=f(q[1]);int cc=0;for(int i=0;i<L;i++)cc+=p[i]==i;
    if(cc!=1+crank(A,M))bad++;else ok++;h[cc]++;}}
 printf("n %d k %d ok %ld bad %ld",n,k,ok,bad);for(auto&x:h)printf(" %d:%ld",x.first,x.second);puts("");}
