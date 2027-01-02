// annealing: n bars with k_i places, maximize pieces
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int n=atoi(v[1]),k=atoi(v[2]);double secs=atof(v[3]);unsigned seed=atoi(v[4]);mt19937 R(seed);
 int N=1;for(int i=0;i<n;i++)N*=k;vector<int>pw(n,1);for(int i=1;i<n;i++)pw[i]=pw[i-1]*k;
 auto dig=[&](int x,int i){return x/pw[i]%k;};
 int P=n*(n-1)/2;vector<array<int,2>>pr;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)pr.push_back({i,j});
 int cells=P*k*k;vector<vector<int>>of(cells);for(int x=0;x<N;x++)for(int p=0;p<P;p++)of[p*k*k+dig(x,pr[p][0])*k+dig(x,pr[p][1])].push_back(x);
 vector<char>forb(cells);vector<int>bad(N,0);
 vector<int>seen(N,0),st(N);int tick=0;
 auto eval=[&](){tick++;int cnt=0;for(int x=0;x<N;x++)if(!bad[x]&&seen[x]!=tick){cnt++;int s=0;st[s++]=x;seen[x]=tick;while(s){int y=st[--s];for(int i=0;i<n;i++){int d=dig(y,i);if(d){int z=y-pw[i];if(!bad[z]&&seen[z]!=tick){seen[z]=tick;st[s++]=z;}}if(d<k-1){int z=y+pw[i];if(!bad[z]&&seen[z]!=tick){seen[z]=tick;st[s++]=z;}}}}}return cnt;};
 auto flip=[&](int f){if(forb[f]){forb[f]=0;for(int x:of[f])bad[x]--;}else{forb[f]=1;for(int x:of[f])bad[x]++;}};
 int best=0;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 double per=secs/6; while(el()<secs){for(int f=0;f<cells;f++)if((R()%100<40)!=(bool)forb[f])flip(f);int cur=eval();double s0=el();while(1){double e=el()-s0;if(e>per)break;double T=1.2*pow(0.1,e/per);for(int it=0;it<200;it++){int q=1+R()%3;int fs[3];int p=R()%P;for(int a=0;a<q;a++){fs[a]=(R()%2?p:R()%P)*k*k+R()%(k*k);flip(fs[a]);}int nw=eval();if(nw>=cur||exp((nw-cur)/T)>(R()%1000000)/1e6){cur=nw;if(cur>best){best=cur;}}else for(int a=q-1;a>=0;a--)flip(fs[a]);}}}
 printf("n=%d k=%d best %d\n",n,k,best);}
