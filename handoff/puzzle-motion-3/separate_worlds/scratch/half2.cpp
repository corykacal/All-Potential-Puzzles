// look for machines in which two pieces each show every allowed pair of places. n bars k places, local search
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int n=atoi(v[1]),k=atoi(v[2]);double secs=atof(v[3]);mt19937 R(atoi(v[4]));
 int N=1;for(int i=0;i<n;i++)N*=k;vector<int>pw(n,1);for(int i=1;i<n;i++)pw[i]=pw[i-1]*k;auto dig=[&](int x,int i){return x/pw[i]%k;};
 vector<array<int,2>>pr;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)pr.push_back({i,j});int P=pr.size(),C=P*k*k;
 vector<vector<int>>cel(N);for(int x=0;x<N;x++)for(int p=0;p<P;p++)cel[x].push_back(p*k*k+dig(x,pr[p][0])*k+dig(x,pr[p][1]));
 vector<char>forb(C);vector<vector<int>>last;
 auto eval=[&](){vector<char>ok(N,1),seen(N,0);for(int x=0;x<N;x++)for(int f:cel[x])if(forb[f])ok[x]=0;vector<char>all(C,0);int tot=0;for(int x=0;x<N;x++)if(ok[x])for(int f:cel[x])if(!all[f])all[f]=1,tot++;
  last.clear();vector<array<int,2>>mi;for(int x=0;x<N;x++)if(ok[x]&&!seen[x]){vector<int>s{x};seen[x]=1;for(size_t h=0;h<s.size();h++){int y=s[h];for(int i=0;i<n;i++)for(int d:{-1,1}){int e=dig(y,i)+d;if(e<0||e>=k)continue;int z=y+d*pw[i];if(ok[z]&&!seen[z])seen[z]=1,s.push_back(z);}}vector<char>m(n*k,0);int t=0;for(int y:s)for(int i=0;i<n;i++)if(!m[i*k+dig(y,i)])m[i*k+dig(y,i)]=1,t++;mi.push_back({n*k-t,(int)s.size()});last.push_back(s);}
  sort(mi.begin(),mi.end());if(mi.size()<2)return 1000;return 4*(mi[0][0]+mi[1][0])+abs(mi[0][1]-mi[1][1])+2*((int)mi.size()-2);};
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};int best=9999;
 while(el()<secs){for(auto&f:forb)f=R()%100<35;int cur=eval();for(int it=0;it<6000&&el()<secs;it++){double T=1.5*(1-it/6000.)+.1;int q=1+R()%2;int fs[2];for(int a=0;a<q;a++){fs[a]=R()%C;forb[fs[a]]^=1;}int w=eval();if(w<=cur||exp((cur-w)/T)>(R()%1000000)/1e6)cur=w;else for(int a=0;a<q;a++)forb[fs[a]]^=1;
   if(cur<best){best=cur;} if(cur==0){eval();printf("FOUND n=%d k=%d pieces %zu:\n",n,k,last.size());for(auto&s:last){sort(s.begin(),s.end());printf("%zu: ",s.size());for(int y:s){for(int i=0;i<n;i++)printf("%d",dig(y,i));printf(" ");}puts("");}return 0;}}}
 printf("none best %d\n",best);}
