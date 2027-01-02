// several hole letters, each a subset of cells (rooms 0..n-1, edges n..2n-2)
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long ull; const int N=12; const ll M=1000000007; typedef array<ll,N> S;
S mul(const S&a,const S&b){S c{};for(int i=0;i<N;i++)if(a[i])for(int j=0;i+j<N;j++)c[i+j]=(c[i+j]+a[i]*b[j])%M;return c;}
S geo(ll g){S s{};ll x=1;for(int i=0;i<N;i++){s[i]=x;x=x*g%M;}return s;}
S lin(ll h){S s{};s[0]=1;s[1]=(M-h)%M;return s;}
int main(int c,char**v){int n=atoi(v[1]),K=atoi(v[2]),P=atoi(v[3]),BM=atoi(v[4]);int show=atoi(v[5]); ll C[4]={123457,7654321,99991234,55501};
 int cells=2*n-1; ll NS=1LL<<cells; vector<int> par(n,0); map<string,ll> seen; ll cnt=0;
 vector<S> ge(1<<K),li(1<<K);for(int i=0;i<(1<<K);i++){ll s=0;for(int j=0;j<K;j++)if(i>>j&1)s+=C[j];ge[i]=geo(s%M);li[i]=lin(s%M);}
 map<ll,string> mono; for(int a=0;a<N;a++)for(int b=0;a+b<N;b++)for(int d=0;a+b+d<N;d++){ll x=1;for(int i=0;i<a;i++)x=x*C[0]%M;for(int i=0;i<b;i++)x=x*C[1]%M;for(int i=0;i<d;i++)x=x*C[2]%M;char z[50];sprintf(z,"x%dy%dz%d",a,b,d);mono[x]="+"+string(z);mono[(M-x)%M]="-"+string(z);}
 function<void(int)> rec=[&](int k){ if(k<n){for(par[k]=0;par[k]<k;par[k]++)rec(k+1);return;}
  int m=n-1; ll tp=pow(P,m)+.5; vector<int>p(m); ll tot_=1;for(int i=0;i<K;i++)tot_*=NS;
  for(ll a=0;a<tot_;a++){ll x=a;vector<int> L(K);bool ok=true;for(int i=0;i<K;i++){L[i]=x%NS;x/=NS;if(L[i]==0)ok=false;if(i&&L[i]<L[i-1])ok=false;}if(!ok)continue;
   // connectivity of each letter
   for(int i=0;i<K&&ok;i++){int s=L[i];int cur=s&-s;while(true){int nx=cur;for(int e=0;e<m;e++){int ce=1<<(n+e),cu=1<<par[e+1],cw=1<<(e+1);if(cur&ce)nx|=s&(cu|cw);if((cur&cu)||(cur&cw))nx|=s&ce;}if(nx==cur)break;cur=nx;}if(cur!=s)ok=false;}
   if(!ok)continue;
   vector<int>t(cells,0);for(int j=0;j<cells;j++)for(int i=0;i<K;i++)if(L[i]>>j&1)t[j]|=1<<i;
   for(ll q=0;q<tp;q++){x=q;int gg=0;for(int i=0;i<m;i++)p[i]=1+x%P,x/=P,gg=__gcd(gg,p[i]);if(gg!=1)continue;
   int s=0; vector<vector<S>> F(2*m,vector<S>(BM+1,S{}));
   auto src=[&](int d){return d&1? d/2+1:par[d/2+1];};auto dst=[&](int d){return d&1? par[d/2+1]:d/2+1;};
   vector<vector<S>> tot(n,vector<S>(BM+1,S{})); tot[s][0]=ge[t[s]];
   for(int B=1;B<=BM;B++)for(int d=0;d<2*m;d++){int pr=p[d/2];if(pr>B)continue;S acc{};int u=src(d);
      if(pr==B&&u==s)acc=ge[t[s]];
      for(int f=0;f<2*m;f++)if(dst(f)==u){const S&X=F[f][B-pr];S w=ge[t[u]];if(f/2==d/2){if(t[u]==t[n+d/2])continue;for(int i=0;i<N;i++)w[i]=(w[i]+M-ge[t[n+d/2]][i])%M;}
        S y=mul(X,w);for(int i=0;i<N;i++)acc[i]=(acc[i]+y[i])%M;}
      F[d][B]=mul(acc,li[t[n+d/2]]);
      S y=mul(F[d][B],ge[t[dst(d)]]);for(int i=0;i<N;i++)tot[dst(d)][B][i]=(tot[dst(d)][B][i]+y[i])%M;}
   for(int e=0;e<n;e++){S cum{};for(int B=0;B<=BM;B++){bool ch=false;for(int i=0;i<N;i++){if(tot[e][B][i])ch=true;cum[i]=(cum[i]+tot[e][B][i])%M;}
      if(!ch)continue;bool poly=true;for(int i=N-5;i<N;i++)if(cum[i])poly=false;if(!poly)continue;bool triv=true;for(int i=1;i<N;i++)if(cum[i])triv=false;if(triv||cum[1])continue;
      cnt++;string key;bool all=true;for(int i=1;i<N-5;i++)if(cum[i]){auto it=mono.find(cum[i]);if(it!=mono.end())key+=it->second+" ";else {key+="? ";all=false;}}
      if(seen[key]++<show){printf("%s | par",key.c_str());for(int i=1;i<n;i++)printf(" %d",par[i]);printf(" rooms");for(int i=0;i<n;i++)printf(" %d",t[i]);printf(" edges");for(int i=0;i<m;i++)printf(" %d",t[n+i]);printf(" p");for(int i:p)printf(" %d",i);printf(" b=%d B=%d\n",e,B);}}}
   }}
 };rec(1);printf("count %lld distinct %zu\n",cnt,seen.size());for(auto&z:seen)printf("# %s : %lld\n",z.first.c_str(),z.second);}
