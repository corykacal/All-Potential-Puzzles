// path 0..N-1 with proper edge labels from k involutions, exit test at 0 by letter t; all else loops. BFS over subsets.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
int N,k; vector<int> lab; 
int cost(int t,vector<int>&dist,vector<u>&q,int stamp,vector<int>&seen){
  vector<u> evenMask(k,0); for(int i=0;i<N-1;i++)evenMask[lab[i]]|=1u<<i;
  q.clear();q.push_back((1u<<N)-1);seen[q[0]]=stamp;dist[q[0]]=0;
  for(size_t h=0;h<q.size();h++){u U=q[h];for(int c=0;c<k;c++){u V=U;if(c==t)V&=~1u;u m=evenMask[c];u lo=V&m,hi=(V>>1)&m;u d=lo^hi;V^=d|(d<<1);if(seen[V]!=stamp){seen[V]=stamp;dist[V]=dist[U]+1;if(!(V&(V-1)))return dist[V];q.push_back(V);}}}
  return -1;}
int main(int c,char**a){N=atoi(a[1]);k=atoi(a[2]);lab.assign(N-1,0);vector<int>dist(1<<N),seen(1<<N,0);vector<u>q;int st=0,best=0;vector<int>bl;int bt=0;long long sum=0,cnt=0;
 int maxmono= c>3?atoi(a[3]):99;
 function<void(int,int)> go=[&](int i,int used){if(i==N-1){for(int t=0;t<k&&t<=used;t++)if(t!=lab[0]){int s=cost(t,dist,q,++st,seen);sum+=s;cnt++;if(s>best)best=s,bl=lab,bt=t;}return;}
  for(int x=0;x<k&&x<=used;x++)if(!i||x!=lab[i-1]){lab[i]=x;go(i+1,max(used,x+1));}};
 go(0,0);printf("N=%d k=%d best=%d avg=%.1f full=%d labels=",N,k,best,double(sum)/cnt,N*(N-1)/2);for(int x:bl)printf("%c",'a'+x);printf(" test %c\n",'a'+bt);}
