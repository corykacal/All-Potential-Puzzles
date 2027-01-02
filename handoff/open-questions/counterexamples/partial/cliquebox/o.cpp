// three face mazes whose open cells form an induced path: has the intersection of the three cylinders a cycle?
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long U;int n;vector<U> paths;vector<int> nb[36];
void grow(int last,U set,U ban){ paths.push_back(set);for(int b:nb[last])if(!(ban>>b&1)){U nb2=0;for(int c:nb[last])nb2|=1ULL<<c;grow(b,set|1ULL<<b,ban|nb2|1ULL<<last);}}
int main(int c,char**v){n=atoi(v[1]);long tries=atol(v[2]);for(int i=0;i<n;i++)for(int j=0;j<n;j++){if(i)nb[i*n+j].push_back(i*n+j-n);if(i<n-1)nb[i*n+j].push_back(i*n+j+n);if(j)nb[i*n+j].push_back(i*n+j-1);if(j<n-1)nb[i*n+j].push_back(i*n+j+1);}
 for(int s=0;s<n*n;s++)grow(s,1ULL<<s,1ULL<<s);sort(paths.begin(),paths.end());paths.erase(unique(paths.begin(),paths.end()),paths.end());
 // keep only inclusion-maximal paths: a cycle for smaller mazes stays a cycle for larger ones
 if(paths.size()<20000){vector<U>m;for(U p:paths){bool k=true;for(U q:paths)if(p!=q&&!(p&~q)){k=false;break;}if(k)m.push_back(p);}paths=m;}
 mt19937_64 g(3);long P=paths.size(),tot=0,cyc=0,edgesmax=0;auto test=[&](U A,U B,U C){static int f[216];int N=n*n*n;static char L[216];long e=0;for(int x=0;x<n;x++)for(int y=0;y<n;y++)for(int z=0;z<n;z++){int i=(x*n+y)*n+z;f[i]=i;L[i]=(A>>(x*n+y)&1)&&(B>>(y*n+z)&1)&&(C>>(x*n+z)&1);}
  auto fd=[&](int a){while(f[a]!=a)a=f[a]=f[f[a]];return a;};bool cy=false;for(int i=0;i<N;i++)if(L[i]){int z=i%n,y=i/n%n,x=i/n/n;int t[3]={x<n-1?i+n*n:-1,y<n-1?i+n:-1,z<n-1?i+1:-1};for(int j:t)if(j>=0&&L[j]){e++;int a=fd(i),b=fd(j);if(a==b)cy=true;f[a]=b;}}
  tot++;cyc+=cy;edgesmax=max(edgesmax,e);};
 if(tries==0){for(U A:paths)for(U B:paths)for(U C:paths)test(A,B,C);}else for(long t=0;t<tries;t++)test(paths[g()%P],paths[g()%P],paths[g()%P]);
 printf("n=%d path mazes=%ld triples=%ld with a cycle=%ld most moves=%ld\n",n,P,tot,cyc,edgesmax);}
