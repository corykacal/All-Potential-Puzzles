// ranks only; reachable M_B must be acyclic (Hall); list polynomial chi != 1
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const int N=16; const ll M=1000000007; typedef array<ll,N> S;
S mul(const S&a,const S&b){S c{};for(int i=0;i<N;i++)if(a[i])for(int j=0;i+j<N;j++)c[i+j]=(c[i+j]+a[i]*b[j])%M;return c;}
S geo(ll g){S s{};ll x=1;for(int i=0;i<N;i++){s[i]=x;x=x*g%M;}return s;}
S lin(ll h){S s{};s[0]=1;s[1]=(M-h)%M;return s;}
int main(int c,char**v){int n=atoi(v[1]),G=atoi(v[2]),H=atoi(v[3]),P=atoi(v[4]),BM=atoi(v[5]);int show=atoi(v[6]);
 int m=n-1;vector<int> par(n,0);map<string,ll> seen;ll cnt=0,tested=0;vector<S> ge(12),li(12);for(int i=0;i<12;i++)ge[i]=geo(i),li[i]=lin(i);
 function<void(int)> rec=[&](int k){if(k<n){for(par[k]=(k>1?par[k-1]:0);par[k]<k;par[k]++)rec(k+1);return;}
  vector<int>g(n),h(m),p(m);ll tg=pow(G+1,n)+.5,th=pow(H+1,m)+.5,tp=pow(P,m)+.5;
  for(ll a=0;a<tg;a++){ll x=a;int sg=0;for(int i=0;i<n;i++)g[i]=x%(G+1),x/=(G+1),sg+=g[i];
  for(ll b=0;b<th;b++){x=b;int sh=0;for(int i=0;i<m;i++)h[i]=x%(H+1),x/=(H+1),sh+=h[i]; if(sh!=sg)continue;
   // Hall for all edge subsets (suffices connected)
   bool ok=true;for(int s=1;s<(1<<m)&&ok;s++){int w=0,vs=0;for(int i=0;i<m;i++)if(s>>i&1)w+=h[i],vs|=(1<<(i+1))|(1<<par[i+1]);int q=0;for(int i=0;i<n;i++)if(vs>>i&1)q+=g[i];if(w>q)ok=false;}if(!ok)continue;
  for(ll q=0;q<tp;q++){x=q;int gg=0;for(int i=0;i<m;i++)p[i]=1+x%P,x/=P,gg=__gcd(gg,p[i]);if(gg!=1)continue;tested++;
   int s=0;vector<int> dep(n,0);
   vector<vector<S>> F(2*m,vector<S>(BM+1,S{}));
   auto src=[&](int d){return d&1? d/2+1:par[d/2+1];};auto dst=[&](int d){return d&1? par[d/2+1]:d/2+1;};
   vector<vector<S>> tot(n,vector<S>(BM+1,S{}));tot[s][0]=ge[g[s]];
   for(int B=1;B<=BM;B++)for(int d=0;d<2*m;d++){int pr=p[d/2];if(pr>B)continue;S acc{};int u=src(d);if(pr==B&&u==s)acc=ge[g[s]];
      for(int f=0;f<2*m;f++)if(dst(f)==u){const S&X=F[f][B-pr];S w=ge[g[u]];if(f/2==d/2){if(g[u]==h[d/2])continue;for(int i=0;i<N;i++)w[i]=(w[i]+M-ge[h[d/2]][i])%M;}S y=mul(X,w);for(int i=0;i<N;i++)acc[i]=(acc[i]+y[i])%M;}
      F[d][B]=mul(acc,li[h[d/2]]);S y=mul(F[d][B],ge[g[dst(d)]]);for(int i=0;i<N;i++)tot[dst(d)][B][i]=(tot[dst(d)][B][i]+y[i])%M;}
   for(int e=0;e<n;e++){S cum{};for(int B=0;B<=BM;B++){bool ch=false;for(int i=0;i<N;i++){if(tot[e][B][i])ch=true;cum[i]=(cum[i]+tot[e][B][i])%M;}
     if(!ch)continue;bool poly=true;for(int i=N-6;i<N;i++)if(cum[i])poly=false;if(!poly)continue;bool triv=true;for(int i=1;i<N;i++)if(cum[i])triv=false;if(triv||cum[1])continue;
     cnt++;string key;for(int i=0;i<N-6;i++){ll z=cum[i];if(z>M/2)z-=M;key+=to_string(z)+" ";}
     if(seen[key]++<show){printf("%s | par",key.c_str());for(int i=1;i<n;i++)printf(" %d",par[i]);printf(" g");for(int i:g)printf(" %d",i);printf(" h");for(int i:h)printf(" %d",i);printf(" p");for(int i:p)printf(" %d",i);printf(" b=%d B=%d\n",e,B);}}}
  }}}};rec(1);printf("tested %lld count %lld distinct %zu\n",tested,cnt,seen.size());}
