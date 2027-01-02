// colour connectivity. rings N1,N2, second crossing at c1 on A, c2 on B. doors gA,gB = edge between g-1 and g.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
struct R{int comps; size_t total; size_t big; int iso;};
R run(int N1,int c1,int N2,int c2,int gA,int gB,int p,int b,int m){
  int n=N1+N2-2; vector<int>A(N1),B(N2); for(int i=0;i<N1;i++)A[i]=i; int q=N1; for(int i=0;i<N2;i++)B[i]=i==0?0:i==c2?c1:q++;
  string s=string(p,0)+string(b,1)+string(m,2); unordered_map<string,int> id; vector<string> v; do{id[s]=v.size();v.push_back(s);}while(next_permutation(s.begin(),s.end()));
  vector<int> f(v.size()); iota(f.begin(),f.end(),0); function<int(int)> fd=[&](int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;};
  for(size_t i=0;i<v.size();i++) for(int r=0;r<2;r++){ auto&Q=r?B:A;int N=Q.size(),g=r?gB:gA,bl=r?2:1; if(v[i][Q[(g-1+N)%N]]==bl)continue; string t=v[i]; for(int k=0;k<N;k++)t[Q[(k+1)%N]]=v[i][Q[k]]; int a=fd(i),c=fd(id[t]); if(a!=c)f[a]=c; }
  map<int,size_t> cnt; for(size_t i=0;i<v.size();i++)cnt[fd(i)]++; R o{(int)cnt.size(),v.size(),0,0}; for(auto&x:cnt){o.big=max(o.big,x.second); o.iso+=x.second==1;} return o; }
int main(int c,char**v){ string mode=v[1]; int lo=atoi(v[2]),hi=atoi(v[3]);
 if(mode=="doors"){ // all door placements, standard counts
  for(int N1=3;N1<=hi;N1++)for(int N2=3;N2<=N1;N2++){int n=N1+N2-2; if(n<lo||n>hi)continue; for(int c1=1;c1<=N1/2;c1++)for(int c2=1;c2<=N2/2;c2++){ int ok=0,share=0,okshare=0; for(int a=0;a<N1;a++)for(int b=0;b<N2;b++){ auto r=run(N1,c1,N2,c2,a,b,2,N1-2,N2-2); bool good=r.comps==1; 
     // shared endpoint
     auto pa=[&](int i){i=(i+N1)%N1; return i==0?-1:i==c1?-2:i;}; auto pb=[&](int i){i=(i+N2)%N2; return i==0?-1:i==c2?-2:100+i;};
     bool sh=false; for(int x:{pa(a-1),pa(a)})for(int y:{pb(b-1),pb(b)})if(x==y)sh=true; ok+=good; share+=sh; okshare+=good&&sh; }
    printf("N1 %d c1 %d N2 %d c2 %d: placements %d connected %d, doors share a place %d, both %d\n",N1,c1,N2,c2,N1*N2,ok,share,okshare); fflush(stdout);} } }
 else { // doors at X between 0 and 1, all counts
  for(int N1=3;N1<=hi;N1++)for(int N2=3;N2<=N1;N2++){int n=N1+N2-2; if(n<lo||n>hi)continue; for(int c1=1;c1<N1;c1++)for(int c2=1;c2<N2;c2++){ for(int p=0;p<=n;p++)for(int b=0;b+p<=n;b++){int m=n-p-b; auto r=run(N1,c1,N2,c2,1,1,p,b,m); if(r.comps>1)printf("BAD N1 %d c1 %d N2 %d c2 %d p %d b %d m %d: comps %d of %zu, biggest %zu, isolated %d\n",N1,c1,N2,c2,p,b,m,r.comps,r.total,r.big,r.iso);} fflush(stdout);} } }
}
