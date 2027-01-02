// Exact shortest fixed list of one-step tilts for all m x n wall mazes. A* on packed states with triple tables, cases added until the list solves all.
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8; typedef unsigned __int128 u128; typedef unsigned long long u64;
int m,n,N,E; const char*L="RLDU"; struct T{int mz;u8 s,g;};
typedef vector<array<u8,4>> Tab;
Tab nxtOf(int mz){Tab t(N);int e=0;for(int i=0;i<N;i++)for(int d=0;d<4;d++)t[i][d]=i;
 for(int r=0;r<m;r++)for(int c=0;c+1<n;c++,e++)if(mz>>e&1){t[r*n+c][0]=r*n+c+1;t[r*n+c+1][1]=r*n+c;}
 for(int r=0;r+1<m;r++)for(int c=0;c<n;c++,e++)if(mz>>e&1){t[r*n+c][2]=r*n+c+n;t[r*n+c+n][3]=r*n+c;}return t;}
struct H{ vector<u128> k; vector<u8> g; size_t mask,cnt=0; void init(int b){k.assign(1ull<<b,0);g.assign(1ull<<b,255);mask=(1ull<<b)-1;cnt=0;}
 size_t find(u128 x){u64 h=(u64)x*0x9E3779B97F4A7C15ull^(u64)(x>>64)*0xC2B2AE3D27D4EB4Full;h^=h>>29;h*=0xBF58476D1CE4E5B9ull;h^=h>>32;size_t i=h&mask;while(g[i]!=255&&k[i]!=x)i=(i+1)&mask;return i;}};
int main(int c,char**v){m=atoi(v[1]);n=atoi(v[2]);int mode=atoi(v[3]);int trees=atoi(v[4]);int bits=atoi(v[5]);N=m*n;E=m*(n-1)+(m-1)*n;
 int W=N<=8?3:4; const int MX=128/W; vector<T> all;vector<Tab> tb(1<<E);
 for(int z=0;z<(1<<E);z++){tb[z]=nxtOf(z);auto&t=tb[z];vector<int>comp(N,-1);int k=0;for(int i=0;i<N;i++)if(comp[i]<0){vector<int>st{i};comp[i]=k;while(st.size()){int x=st.back();st.pop_back();for(int d=0;d<4;d++){int y=t[x][d];if(comp[y]<0){comp[y]=k;st.push_back(y);}}}k++;}
  int ec=__builtin_popcount(z);if(trees&&ec!=N-k)continue;
  for(int s=0;s<N;s++)for(int g=0;g<N;g++)if(s!=g&&comp[s]==comp[g]){bool ok=mode==0?(s==0&&g==N-1):mode==1?(s==0):mode==2?true:mode==3?(s==0&&g==n-1):(s==0&&g==N-n);if(!ok)continue;bool norm=true;for(int x=0;x<N&&norm;x++)if(comp[x]!=comp[s])for(int d=0;d<4;d++)if(t[x][d]!=x)norm=false;if(norm)all.push_back({z,(u8)s,(u8)g});}}
 fprintf(stderr,"cases %zu\n",all.size());vector<T>K;mt19937 rng(c>6?atoi(v[6]):1);H S;
 auto endp=[&](const vector<u8>&w,const T&t){int p=t.s;for(u8 d:w){p=tb[t.mz][p][d];if(p==t.g)return -1;}return p;};
 vector<u8> w;
 while(true){ // pick failing cases
  vector<pair<int,int>> bad;for(size_t i=0;i<all.size();i++){int p=endp(w,all[i]);if(p>=0){vector<int>D(N,-1);D[p]=0;deque<int>Q{p};auto&t=tb[all[i].mz];while(Q.size()){int x=Q.front();Q.pop_front();for(int d=0;d<4;d++){int y=t[x][d];if(D[y]<0){D[y]=D[x]+1;Q.push_back(y);}}}bad.push_back({-D[all[i].g],(int)i});}}
  if(bad.empty()){printf("OPTIMAL m=%d n=%d mode=%d trees=%d length=%zu cases=%zu core=%zu states=%zu word=",m,n,mode,trees,w.size(),all.size(),K.size(),S.cnt);for(u8 x:w)putchar(L[x]);puts("");return 0;}
  shuffle(bad.begin(),bad.end(),rng);stable_sort(bad.begin(),bad.end(),[](auto a,auto b){return a.first<b.first;});
  int add=K.size()<6?2:3;for(int i=0;i<add&&i<(int)bad.size();i++)K.push_back(all[bad[i].second]);
  if((int)K.size()>MX){printf("TOO MANY CASES, lower bound %zu\n",w.size());return 0;}
  int k=K.size(); vector<Tab> st(k);for(int i=0;i<k;i++){st[i]=tb[K[i].mz];for(int d=0;d<4;d++)st[i][K[i].g][d]=K[i].g;}
  // triple tables
  struct TT{int a,b,c;vector<u8>D;int val;};vector<TT> tt;int lim=k<=3?k:k;
  auto mk=[&](int a,int b,int c2){TT x{a,b,c2,vector<u8>(N*N*N,255),0};vector<vector<int>> pre(N*N*N);for(int p=0;p<N;p++)for(int q=0;q<N;q++)for(int r=0;r<N;r++)for(int d=0;d<4;d++){int y=(st[a][p][d]*N+st[b][q][d])*N+st[c2][r][d];int u=(p*N+q)*N+r;if(y!=u)pre[y].push_back(u);}
    int t0=(K[a].g*N+K[b].g)*N+K[c2].g;x.D[t0]=0;vector<int>Q{t0};for(size_t h=0;h<Q.size();h++)for(int u:pre[Q[h]])if(x.D[u]==255){x.D[u]=x.D[Q[h]]+1;Q.push_back(u);}x.val=x.D[(K[a].s*N+K[b].s)*N+K[c2].s];return x;};
  if(k<=2)tt.push_back(mk(0,k-1,k-1));
  else{ int tries=min(1500,k*(k-1)*(k-2)/6);vector<TT> c3;if(tries<1500){for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)for(int d=b+1;d<k;d++)c3.push_back(mk(a,b,d));}else for(int i=0;i<tries;i++){int a=rng()%k,b=rng()%k,d=rng()%k;if(a==b||b==d||a==d)continue;c3.push_back(mk(a,b,d));}
   stable_sort(c3.begin(),c3.end(),[](const TT&a,const TT&b){return a.val>b.val;});for(size_t i=0;i<c3.size()&&i<60;i++)tt.push_back(c3[i]);
   // cover each case
   vector<int>cov(k);for(auto&x:tt)cov[x.a]=cov[x.b]=cov[x.c]=1;for(auto&x:c3)if(!cov[x.a]||!cov[x.b]||!cov[x.c]){tt.push_back(x);cov[x.a]=cov[x.b]=cov[x.c]=1;}}
  (void)lim;
  const u64 M=(1<<W)-1;auto get=[&](u128 s,int i){return (int)((u64)(s>>(W*i))&M);};
  auto hh=[&](u128 s){u8 p[64];for(int i=0;i<k;i++){p[i]=(u64)s&M;s>>=W;}int b=0;for(auto&x:tt){int y=x.D[(p[x.a]*N+p[x.b])*N+p[x.c]];if(y>b)b=y;}return b;};
  auto mv=[&](u128 s,int d){u128 r=0;for(int i=k-1;i>=0;i--)r=r<<W|st[i][get(s,i)][d];return r;};
  u128 s0=0,gl=0;for(int i=k-1;i>=0;i--){s0=s0<<W|K[i].s;gl=gl<<W|K[i].g;}
  S.init(bits);vector<vector<u128>> B(300);int f=hh(s0);B[f].push_back(s0);{size_t i=S.find(s0);S.k[i]=s0;S.g[i]=0;S.cnt++;}
  bool done=false;int G=0;
  for(;f<250&&!done;f++){while(!B[f].empty()){u128 s=B[f].back();B[f].pop_back();int g=S.g[S.find(s)];if(s==gl){done=true;G=g;break;}
     for(int d=0;d<4;d++){u128 r=mv(s,d);if(r==s)continue;size_t i=S.find(r);if(S.g[i]!=255){if(S.g[i]<=g+1)continue;S.g[i]=g+1;}else{S.k[i]=r;S.g[i]=g+1;S.cnt++;if(S.cnt>S.mask*0.85){printf("CAP m=%d n=%d mode=%d trees=%d lower bound %d with %d cases\n",m,n,mode,trees,f,k);return 0;}}
      int q=max(f,g+1+hh(r));B[q].push_back(r);}}
    vector<u128>().swap(B[f]);if(done)break;}
  // reconstruct: predecessors by scanning
  vector<u8> path;u128 cur=gl;int cg=G;vector<vector<u128>> by(G);for(size_t i=0;i<=S.mask;i++)if(S.g[i]<G)by[S.g[i]].push_back(S.k[i]);
  for(int t=cg-1;t>=0;t--){bool ok=false;for(u128 p:by[t]){for(int d=0;d<4;d++)if(mv(p,d)==cur){path.push_back(d);cur=p;ok=true;break;}if(ok)break;}if(!ok){ // allow earlier g
     puts("recon fail");return 1;}}
  reverse(path.begin(),path.end());w=path;fprintf(stderr,"k=%d len=%zu states=%zu\n",k,w.size(),S.cnt);}
}
