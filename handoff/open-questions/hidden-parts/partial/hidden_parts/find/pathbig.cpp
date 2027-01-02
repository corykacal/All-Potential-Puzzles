#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
int main(int c,char**a){int N=atoi(a[1]),tr=atoi(a[2]);mt19937 R(atoi(a[3]));int best=0,mn=1e9;double s=0;string bl;
 for(int z=0;z<tr;z++){vector<int> L(N-1);L[0]=R()%3;for(int i=1;i<N-1;i++)L[i]=(L[i-1]+1+R()%2)%3;int t=(L[0]+1+R()%2)%3;u m[3]={0,0,0};for(int i=0;i<N-1;i++)m[L[i]]|=1u<<i;
  vector<bool> seen(1u<<N);vector<u> q{(1u<<N)-1},nq;int d=0;bool fin=false;while(!fin){d++;nq.clear();for(u U:q){for(int k=0;k<3&&!fin;k++){u V=U;if(k==t)V&=~1u;u x=(V^(V>>1))&m[k];V^=x|(x<<1);if(!seen[V]){seen[V]=1;nq.push_back(V);if(!(V&(V-1)))fin=true;}}if(fin)break;}swap(q,nq);}
  s+=d;mn=min(mn,d);if(d>best){best=d;bl="";for(int x:L)bl+=char('a'+x);bl+=" test ";bl+=char('a'+t);}}
 printf("N=%d min %d avg %.1f max %d  3N-6=%d  %s\n",N,mn,s/tr,best,3*N-6,bl.c_str());}
