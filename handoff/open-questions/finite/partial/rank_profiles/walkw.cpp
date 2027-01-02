// Wang-Landau walk on chain partitions of ranks 1..n-1 at minimum width; counts profile multisets seen.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n,m,W; vector<array<int,16>> ch; // ch[i][r] = set or 0
static u64 H[1<<12][700];
int typ(const array<int,16>&c){int t=0;for(int r=1;r<n;r++)if(c[r])t|=1<<(r-1);return t;}
bool ok(const array<int,16>&c){int p=0;for(int r=1;r<n;r++)if(c[r]){if((p&c[r])!=p)return false;p=c[r];}return true;}
int main(int a,char**v){n=atoi(v[1]);u64 target=strtoull(v[2],0,10);double secs=atof(v[3]);int seed=a>4?atoi(v[4]):1;const char*out=a>5?v[5]:0;
 m=n/2;mt19937_64 R(seed);
 vector<vector<int>> L(n+1);for(int s=0;s<1<<n;s++)L[__builtin_popcount(s)].push_back(s);
 W=L[m].size();ch.assign(W,{});for(int i=0;i<W;i++)ch[i][m]=L[m][i];
 for(auto&x:H)for(auto&y:x)y=R();
 // initial: match consecutively outward from middle
 auto match=[&](int r,int s){ // every set of rank r to a chain whose endpoint is rank s (towards middle)
  map<int,int> who;vector<vector<int>> adj(L[r].size());
  for(size_t i=0;i<L[r].size();i++)for(int j=0;j<W;j++)if(ch[j][s]){int A=L[r][i],B=ch[j][s];if((r<s)?((A&B)==A):((A&B)==B))adj[i].push_back(j);}
  vector<int> mt(W,-1);vector<char> vis;
  function<bool(int)> go=[&](int i){for(int j:adj[i])if(!vis[j]){vis[j]=1;if(mt[j]<0||go(mt[j])){mt[j]=i;return true;}}return false;};
  for(size_t i=0;i<L[r].size();i++){vis.assign(W,0);if(!go(i)){puts("init fail");exit(1);}}
  for(int j=0;j<W;j++)if(mt[j]>=0)ch[j][r]=L[r][mt[j]];
 };
 for(int r=m-1;r>=1;r--)match(r,r+1); for(int r=m+1;r<n;r++)match(r,r-1);
 map<int,int> dummy;vector<int> cnt(1<<(n-1),0);for(auto&c:ch)cnt[typ(c)]++;
 u64 h=0;for(int t=0;t<(int)cnt.size();t++)h^=H[t][cnt[t]];
 unordered_map<u64,unsigned> vis;vis.reserve(target*2);FILE*fo=out?fopen(out,"wb"):0;const array<int,16>*px=0,*py=0;int pi=-1,pj=-1;
 auto add=[&](u64 k)->unsigned&{auto it=vis.find(k);if(it==vis.end()){if(fo){vector<unsigned char>q(1<<n,255);for(int c=0;c<W;c++){const auto&z=c==pi?*px:c==pj?*py:ch[c];for(int r=1;r<n;r++)if(z[r])q[z[r]]=c;}fwrite(q.data(),1,q.size(),fo);}return vis[k]=0;}return it->second;};
 unsigned cur=++add(h);auto t0=chrono::steady_clock::now();u64 st=0;size_t last=0;double tn=10;
 while(vis.size()<target){
  if((++st&0xfffff)==0){double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if(el>secs)break;if(el>tn){fprintf(stderr,"%.0f s %zu\n",el,vis.size());tn+=10;}}
  int r=1+R()%(n-1);if(r==m)continue;int i=R()%W,j=R()%W;if(i==j||(!ch[i][r]&&!ch[j][r]))continue;
  int k=R()%3;array<int,16> x=ch[i],y=ch[j];
  if(k){swap(x[r],y[r]);}else{if(r<m)for(int q=1;q<=r;q++)swap(x[q],y[q]);else for(int q=r;q<n;q++)swap(x[q],y[q]);}
  if(!ok(x)||!ok(y))continue;
  int o1=typ(ch[i]),o2=typ(ch[j]),n1=typ(x),n2=typ(y);
  if((o1==n1&&o2==n2)||(o1==n2&&o2==n1)){ch[i]=x;ch[j]=y;continue;}
  auto upd=[&](int t,int d){h^=H[t][cnt[t]];cnt[t]+=d;h^=H[t][cnt[t]];};
  u64 oh=h;upd(o1,-1);upd(o2,-1);upd(n1,1);upd(n2,1);
  px=&x;py=&y;pi=i;pj=j;unsigned&nv=add(h);
  // accept with probability min(1,cur/nv)
  if(nv<=cur||(R()>>11)*0x1.0p-53<double(cur)/nv){ch[i]=x;ch[j]=y;cur=++nv;}
  else{upd(n1,-1);upd(n2,-1);upd(o1,1);upd(o2,1);cur=++vis[oh];}
 }
 double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
 printf("n=%d seen=%zu target=%llu steps=%llu time=%.1f\n",n,vis.size(),target,st,el);
 if(fo)fclose(fo);
}
