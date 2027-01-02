// trees of rooms, ranks g_v, h_e, prices p_e; Euler series of P_B; look for polynomials
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const int N=14; typedef array<ll,N> S;
S mul(const S&a,const S&b){S c{};for(int i=0;i<N;i++)if(a[i])for(int j=0;i+j<N;j++)c[i+j]+=a[i]*b[j];return c;}
S geo(int g){S s{};ll x=1;for(int i=0;i<N;i++){s[i]=x;x*=g;}return s;}
S lin(int h){S s{};s[0]=1;s[1]=-h;return s;}
int main(int c,char**v){int n=atoi(v[1]),G=atoi(v[2]),H=atoi(v[3]),P=atoi(v[4]),BM=atoi(v[5]);
 // enumerate trees by parent arrays
 vector<int> par(n,0); map<string,int> seen; ll cnt=0;
 vector<S> ge(10),li(10);for(int i=0;i<10;i++)ge[i]=geo(i),li[i]=lin(i);
 function<void(int)> rec=[&](int k){ if(k<n){for(par[k]=0;par[k]<k;par[k]++)rec(k+1);return;}
  int m=n-1; vector<int>g(n),h(m),p(m); ll tg=pow(G+1,n)+.5,th=pow(H+1,m)+.5,tp=pow(P,m)+.5;
  for(ll a=0;a<tg;a++){ll x=a;for(int i=0;i<n;i++)g[i]=x%(G+1),x/=(G+1);
  for(ll b=0;b<th;b++){x=b;for(int i=0;i<m;i++)h[i]=x%(H+1),x/=(H+1);
  for(ll q=0;q<tp;q++){x=q;for(int i=0;i<m;i++)p[i]=1+x%P,x/=P; int gg=0;for(int i:p)gg=__gcd(gg,i);if(gg!=1&&m>0)continue;
   int s=0; // start at root 0
   // state: after crossing directed edge d (2e: parent->child, 2e+1: child->parent), cost
   vector<vector<S>> F(2*m,vector<S>(BM+1,S{}));
   auto src=[&](int d){return d&1? d/2+1:par[d/2+1];};auto dst=[&](int d){return d&1? par[d/2+1]:d/2+1;};
   vector<vector<S>> tot(n,vector<S>(BM+1,S{})); tot[s][0]=ge[g[s]];
   for(int B=1;B<=BM;B++){for(int d=0;d<2*m;d++){int pr=p[d/2];if(pr>B)continue;S acc{};int u=src(d);
      if(pr==B&&u==s)acc=ge[g[s]];
      for(int f=0;f<2*m;f++)if(dst(f)==u){const S&X=F[f][B-pr];S w=ge[g[u]];if(f/2==d/2){for(int i=0;i<N;i++)w[i]-=ge[h[d/2]][i];}
        S y=mul(X,w);for(int i=0;i<N;i++)acc[i]+=y[i];}
      F[d][B]=mul(acc,li[h[d/2]]);
      S y=mul(F[d][B],ge[g[dst(d)]]);for(int i=0;i<N;i++)tot[dst(d)][B][i]+=y[i];}}
   for(int t=0;t<n;t++){S cum{};for(int B=0;B<=BM;B++){bool ch=false;for(int i=0;i<N;i++){cum[i]+=tot[t][B][i];if(tot[t][B][i])ch=true;}
      if(!ch)continue; bool poly=true;for(int i=N-6;i<N;i++)if(cum[i])poly=false; if(!poly)continue; bool triv=true;for(int i=1;i<N;i++)if(cum[i])triv=false;if(triv&&cum[0]<=1)continue;
      cnt++; string key;for(int i=0;i<N-6;i++)key+=to_string(cum[i])+" "; if(seen[key]++<3){printf("%s | par",key.c_str());for(int i=1;i<n;i++)printf(" %d",par[i]);printf(" g");for(int i:g)printf(" %d",i);printf(" h");for(int i:h)printf(" %d",i);printf(" p");for(int i:p)printf(" %d",i);printf(" b=%d B=%d\n",t,B);}}}
  }}}
 }; rec(1); printf("count %lld distinct %zu\n",cnt,seen.size());}
