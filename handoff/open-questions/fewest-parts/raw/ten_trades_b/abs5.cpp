// local search in the abstract model: t trades, N labels, each trade at 6 labels; cover drops 0..K-1
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef unsigned long long ull; static ull S0=1; inline ull rng(){S0^=S0<<13;S0^=S0>>7;S0^=S0<<17;return S0*0x2545F4914F6CDD1DULL;} inline int rnd(int k){return (rng()>>33)%k;}
int t,N,K; struct V{u pres;u A[7];}; 
int corank(const V&v,u M){M&=v.pres;int k=__builtin_popcount(M),r=0;u R[7];int m=0;for(int i=0;i<t;i++)if(M>>i&1)R[m++]=v.A[i]&M;while(m){u x=R[--m];if(x){r++;u b=x&-x;for(int i=0;i<m;i++)if(R[i]&b)R[i]^=x;}}return k-r;}
int main(int c,char**v){S0=atoll(v[1])*0x9E3779B97F4A7C15ULL+5;t=atoi(v[2]);K=atoi(v[3]);N=atoi(v[4]);double secs=atof(v[5]);long IT=atol(v[6]);int full=c>7?atoi(v[7]):0;int H=1<<t;for(int i=0;i<30;i++)rng();auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};int best=999;map<int,int>hist;
 while(el()<secs){vector<V>s(N);for(auto&x:s){x.pres=0;memset(x.A,0,sizeof x.A);}for(int i=0;i<t;i++){vector<int>p(N);iota(p.begin(),p.end(),0);for(int j=0;j<6;j++){swap(p[j],p[j+rnd(N-j)]);s[p[j]].pres|=1u<<i;}}
  vector<vector<int>>C(N,vector<int>(H));vector<int>D(H,0);for(int x=0;x<N;x++)for(int i=0;i<t;i++)for(int j=i;j<t;j++)if(rnd(2)){s[x].A[i]|=1u<<j;s[x].A[j]|=1u<<i;}
  for(int x=0;x<N;x++)for(int M=0;M<H;M++){C[x][M]=corank(s[x],M);D[M]+=C[x][M];}
  auto En=[&](const vector<int>&D){ull h=0;for(int M=0;M<H;M++)h|=1ull<<D[M];double e=0;for(int k=0;k<K;k++)if(!(h>>k&1)){int d=1;while(d<K&&!((k-d>=0&&(h>>(k-d)&1))||(h>>(k+d)&1)))d++;e+=1+.3*(d-1);}return e;};
  double E=En(D);int rb=99;for(long it=0;it<IT;it++){double Te=1.0*pow(.1,it/(double)IT);int x=rnd(N),y=-1;V ox=s[x],oy;if(rnd(3)==0){int i=rnd(t);y=rnd(N);if(!(s[x].pres>>i&1)||(s[y].pres>>i&1))continue;oy=s[y];s[x].pres^=1u<<i;s[y].pres^=1u<<i;}else{int i=rnd(t),j=rnd(t);if(!(s[x].pres>>i&1)||!(s[x].pres>>j&1))continue;s[x].A[i]^=1u<<j;if(i!=j)s[x].A[j]^=1u<<i;}
   vector<int>D2=D,cx(H),cy;for(int M=0;M<H;M++){cx[M]=corank(s[x],M);D2[M]+=cx[M]-C[x][M];}if(y>=0){cy.resize(H);for(int M=0;M<H;M++){cy[M]=corank(s[y],M);D2[M]+=cy[M]-C[y][M];}}
   double e=En(D2);if(e<=E||exp((E-e)/Te)*4294967296.0>(double)(rng()>>32)){E=e;D=D2;C[x]=cx;if(y>=0)C[y]=cy;ull h=0;for(int M=0;M<H;M++)h|=1ull<<D[M];int q=0;for(int k=0;k<K;k++)q+=!(h>>k&1);rb=min(rb,q);if(q<best){best=q;printf("K=%d missing %d t=%.1f\n",K,q,el());if(q==0){printf("D");for(int M=0;M<H;M++)printf(" %d",D[M]);puts("");for(auto&z:s)if(z.pres){printf(" [");for(int i=0;i<t;i++)if(z.pres>>i&1){printf("%d:",i);for(int j=0;j<t;j++)if(z.pres>>j&1)printf("%d",z.A[i]>>j&1);printf(" ");}printf("]");}puts("");return 0;}fflush(stdout);}}
   else{s[x]=ox;if(y>=0)s[y]=oy;}}
  hist[rb]++;}
 printf("K=%d end best missing %d;",K,best);for(auto&x:hist)printf(" %d:%d",x.first,x.second);puts("");}
