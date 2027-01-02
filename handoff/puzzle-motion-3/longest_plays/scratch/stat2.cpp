// complete lists of shortest plays (each play shortest in its own machine); test candidate lemmas on corners.
// K=3 only. corner code c(t): last end visited, or the next one if none.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <map>
#include <algorithm>
#include <ctime>
using namespace std; typedef unsigned long long u64;
#ifndef N
#define N 3
#endif
constexpr int ipow(int b,int e){return e?b*ipow(b,e-1):1;}
constexpr int S=ipow(3,N); constexpr int PP=N*(N-1)/2; constexpr int W=(S+63)/64;
struct B{u64 w[W];};
int dig[S][N],stride[N],pi_[PP+1],pj_[PP+1],pr[N][N]; 
vector<int> path; u64 nodes=0; int best=0; map<vector<int>,u64> hist; u64 maxi=0; int viol=0; int maxint=0;
uint16_t masks[PP+1];
bool legal(const uint16_t*m,int x){for(int p=0;p<PP;p++)if(!(m[p]>>(dig[x][pi_[p]]*3+dig[x][pj_[p]])&1))return false;return true;}
int dist(const uint16_t*m,int s,int t,int lim){static int d[S];static int st[S];static int stamp=0;stamp++;vector<int> q;q.push_back(s);st[s]=stamp;d[s]=0;for(size_t h=0;h<q.size();h++){int x=q[h];if(x==t)return d[x];if(d[x]>=lim)continue;for(int i=0;i<N;i++)for(int e=-1;e<=1;e+=2){int v=dig[x][i]+e;if(v<0||v>2)continue;int y=x+e*stride[i];if(st[y]==stamp||!legal(m,y))continue;st[y]=stamp;d[y]=d[x]+1;q.push_back(y);}}return 1<<20;}
void check(){ // statistics for the whole play
  int L=path.size()-1; static int c[S][N];
  for(int i=0;i<N;i++){int e=-1;for(int t=0;t<=L&&e<0;t++)if(dig[path[t]][i]!=1)e=dig[path[t]][i];if(e<0)e=0;for(int t=0;t<=L;t++){if(dig[path[t]][i]!=1)e=dig[path[t]][i];c[t][i]=e/2;}}
  static int cnt[1<<N];memset(cnt,0,sizeof cnt);for(int t=0;t<=L;t++){int k=0;for(int i=0;i<N;i++)k|=c[t][i]<<i;cnt[k]++;}
  int vis=0,mx=0,exc=0;for(int k=0;k<(1<<N);k++){if(cnt[k])vis++;mx=max(mx,cnt[k]);}
  if(mx>maxint){maxint=mx;printf("max interval %d len %d\n",mx,L);}
  // excess: L+1 - 2*vis
  int ex=L+1-2*vis; int miss=(1<<N)-vis; 
  vector<int> key={miss,ex}; auto it=hist.find(key); if(it==hist.end())hist[key]=1; else it->second++;
}

u64 exTot=0,exNoMiss=0,hallBad=0,plays=0; int shown=0;
bool aug(int e,vector<vector<int>>&adj,vector<int>&mt,vector<char>&seen){for(int x:adj[e]){if(seen[x])continue;seen[x]=1;if(mt[x]<0||aug(mt[x],adj,mt,seen)){mt[x]=e;return true;}}return false;}
void check2(){int L=path.size()-1; static int c[S][N]; plays++;
  for(int i=0;i<N;i++){int e=-1;for(int t=0;t<=L&&e<0;t++)if(dig[path[t]][i]!=1)e=dig[path[t]][i];if(e<0)e=0;for(int t=0;t<=L;t++){if(dig[path[t]][i]!=1)e=dig[path[t]][i];c[t][i]=e/2;}}
  static int cod[S];static char vis[1<<N];memset(vis,0,sizeof vis);for(int t=0;t<=L;t++){int k=0;for(int i=0;i<N;i++)k|=c[t][i]<<i;cod[t]=k;vis[k]=1;}
  vector<vector<int>> adj;
  for(int i=0;i<N;i++){int t=0;while(t<L){if(dig[path[t]][i]!=1&&dig[path[t+1]][i]==1){int a=t;int b=t+1;while(b<L&&dig[path[b+1]][i]==1)b++;if(b<L&&dig[path[b+1]][i]==dig[path[a]][i]){exTot++;vector<int> k;for(int s=a+1;s<=b;s++){int f=cod[s]^(1<<i);if(!vis[f])k.push_back(f);}sort(k.begin(),k.end());k.erase(unique(k.begin(),k.end()),k.end());if(k.empty()){exNoMiss++;if(shown<5){shown++;printf("no missed flip: bar %d times %d..%d :",i,a,b);for(int x:path){printf(" ");for(int z=0;z<N;z++)printf("%d",dig[x][z]);}printf("\n");}}adj.push_back(k);}t=b;}else t++;}}
  vector<int> mt(1<<N,-1);int M=0;for(size_t e=0;e<adj.size();e++){vector<char> seen(1<<N,0);if(aug(e,adj,mt,seen))M++;}
  if(M<(int)adj.size()){hallBad++;if(shown<5){shown++;printf("hall: ");for(int x:path){printf(" ");for(int z=0;z<N;z++)printf("%d",dig[x][z]);}printf("\n");}}
}
void rec(int len){nodes++; if(len>best){best=len;} check(); check2();
  int c=path.back(); uint16_t save[PP+1];memcpy(save,masks,sizeof save);
  for(int i=0;i<N;i++)for(int s=-1;s<=1;s+=2){int v=dig[c][i]+s;if(v<0||v>2)continue;int q=c+s*stride[i];
    for(int p=0;p<PP;p++)if(pi_[p]==i||pj_[p]==i)masks[p]|=1<<(dig[q][pi_[p]]*3+dig[q][pj_[p]]);
    if(dist(masks,path[0],q,len+1)==len+1){path.push_back(q);rec(len+1);path.pop_back();}
    memcpy(masks,save,sizeof save);}
}
int main(){int s=1;for(int i=0;i<N;i++){stride[i]=s;s*=3;}for(int x=0;x<S;x++){int y=x;for(int i=0;i<N;i++){dig[x][i]=y%3;y/=3;}}
  int P=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){pi_[P]=i;pj_[P]=j;P++;}
  for(int x=0;x<S;x++){bool ok=true;for(int i=0;i<N;i++){if(dig[x][i]>1)ok=false;if(i&&dig[x][i]<dig[x][i-1])ok=false;}if(!ok)continue;for(int p=0;p<PP;p++)masks[p]=1<<(dig[x][pi_[p]]*3+dig[x][pj_[p]]);path={x};rec(0);}
  printf("nodes %llu best %d\n",nodes,best);printf("plays %llu excursions %llu without missed flip %llu hall failures %llu\n",plays,exTot,exNoMiss,hallBad); int lastm=-1; map<int,int> mm; for(auto&kv:hist){int m=kv.first[0];mm[m]=max(mm.count(m)?mm[m]:-99,kv.first[1]);} for(auto&kv:mm)printf("missed %d max excess(L+1-2vis) %d\n",kv.first,kv.second);}
