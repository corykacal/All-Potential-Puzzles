// words (u,v,w), n=2. params: l2 a N ; for list of e: greedy collapse of {c<=e} u D onto D; report leftover cells by dim & comps
#include <bits/stdc++.h>
using namespace std; typedef double d;
d L[2],a; int N;
int main(int c,char**v){ L[0]=1;L[1]=atof(v[1]);a=atof(v[2]);N=atoi(v[3]);int H=atoi(v[4]);
 d al=acos(1-a);
 vector<array<d,2>> y(N),p(N); vector<char> ok(N,1);
 for(int i=0;i<N;i++){ d t=4.0*i/N; int q=(int)t; d f=t-q; d X[4][2]={{1-f,f},{-f,1-f},{f-1,-f},{f,f-1}}; y[i]={X[q][0],X[q][1]};
  auto F=[&](d r){return L[0]*(1-cos(r*y[i][0]))+L[1]*(1-cos(r*y[i][1]));};
  d lo=0,hi=M_PI; if(F(hi)<a){ok[i]=0;continue;} for(int k=0;k<60;k++){d m=(lo+hi)/2; if(F(m)>=a)hi=m;else lo=m;} p[i]={hi*y[i][0],hi*y[i][1]}; }
 auto cost=[&](int i,int j,int k){ d best=1e9; d r0=fabs(p[j][0])+fabs(p[j][1]);
   auto g=[&](d r){ d s=0; for(int q=0;q<2;q++){d V=r*y[j][q]; s+=fabs(p[i][q])+fabs(V-p[i][q])+fabs(V-p[k][q])+fabs(p[k][q]);} return s/2;};
   best=g(r0); for(int q=0;q<2;q++) for(int z:{i,k}) if(fabs(y[j][q])>1e-12){ d r=p[z][q]/y[j][q]; if(r>r0&&r<=M_PI) best=min(best,g(r)); } return best;};
 size_t V=(size_t)N*N*N; vector<float> f(V); for(int i=0;i<N;i++)for(int j=0;j<N;j++)for(int k=0;k<N;k++) f[((size_t)i*N+j)*N+k]= ok[i]&&ok[j]&&ok[k]?cost(i,j,k)/al:1e9;
 // simplices: base vertex + chain type. Ordered set partitions of subsets: chain of increments 0<m1<m2<m3 masks strictly increasing
 vector<vector<int>> types; for(int A=1;A<8;A++){types.push_back({A});for(int B=A+1;B<8;B++)if((A&B)==A){types.push_back({A,B});for(int C=B+1;C<8;C++)if((B&C)==B)types.push_back({A,B,C});}}
 types.insert(types.begin(),vector<int>{}); int T=types.size(); map<vector<int>,int> id; for(int t=0;t<T;t++)id[types[t]]=t;
 auto sh=[&](size_t b,int m){int k=b%N,j=b/N%N,i=b/N/N; if(m&1)i=(i+1)%N; if(m&2)j=(j+1)%N; if(m&4)k=(k+1)%N; return ((size_t)i*N+j)*N+k;};
 struct Fc{int m,t;}; vector<vector<Fc>> fac(T),cof(T);
 for(int t=1;t<T;t++){auto&x=types[t]; {vector<int>y2; for(size_t q=1;q<x.size();q++)y2.push_back(x[q]^x[0]); fac[t].push_back({x[0],id[y2]});} for(size_t q=0;q<x.size();q++){auto y2=x;y2.erase(y2.begin()+q);fac[t].push_back({0,id[y2]});}}
 auto inD=[&](size_t b,int t){int k=b%N,j=b/N%N,i=b/N/N; bool x=i==j,z=j==k; for(int m:types[t]){ if(!!(m&1)!=!!(m&2))x=0; if(!!(m&2)!=!!(m&4))z=0;} return x||z;};
 for(int ei=5;ei<c;ei++){ d e=atof(v[ei])+1e-6; vector<char> in(V*T,0); 
  auto fullD=[&](size_t b,int t){int j=b/N%N; return inD(b,t);};
  size_t cnt=0; for(size_t b=0;b<V;b++)for(int t=0;t<T;t++){ bool g=f[b]<=e; for(int m:types[t]) g=g&&f[sh(b,m)]<=e; bool dd=inD(b,t); if(dd){in[b*T+t]=2;} else if(g){in[b*T+t]=1;cnt++;} }
  // cofaces
  auto sb=[&](size_t b,int m){int k=b%N,j=b/N%N,i=b/N/N; if(m&1)i=(i+N-1)%N; if(m&2)j=(j+N-1)%N; if(m&4)k=(k+N-1)%N; return ((size_t)i*N+j)*N+k;};
  for(auto&x:cof)x.clear(); for(int t=0;t<T;t++)for(auto&q:fac[t])cof[q.t].push_back({q.m,t});
  // crit cells: repeat collapse; if stuck, count components of non-collapsed, remove a top cell as critical
  deque<size_t> Q; auto tryc=[&](size_t s)->bool{ if(in[s]!=1)return false; size_t b=s/T;int t=s%T; int n=0;size_t w=0; for(auto&q:cof[t]){size_t s2=sb(b,q.m)*T+q.t; if(in[s2]){n++;w=s2; if(n>1)return false;}} if(n!=1||in[w]!=1)return false; in[s]=0;in[w]=0; for(size_t z:{s,w}){size_t bb=z/T;int tt=z%T; for(auto&q:fac[tt])Q.push_back(sh(bb,q.m)*T+q.t);} return true;};
  map<int,int> crit; size_t ptr[4]={0,0,0,0}; auto drain=[&]{while(!Q.empty()){size_t s=Q.front();Q.pop_front();tryc(s);}};
  for(size_t s=0;s<V*T;s++){if(tryc(s))drain();}
  for(int dim=3;dim>=0;dim--) for(size_t s=0;s<V*T;s++) if(in[s]==1&&(int)types[s%T].size()==dim){ in[s]=0;crit[dim]++; for(auto&q:fac[s%T])Q.push_back(sh(s/T,q.m)*T+q.t); drain(); }
  printf("e=%.3f cells=%zu critical:",e,cnt); for(auto&q:crit)printf(" dim%d:%d",q.first,q.second); puts("");fflush(stdout);
 }}
