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

u64 chHist[20]; u64 notMissed=0, sameKind[4];
void check2(){int L=path.size()-1; static int c[S][N]; plays++;
  for(int i=0;i<N;i++){int e=-1;for(int t=0;t<=L&&e<0;t++)if(dig[path[t]][i]!=1)e=dig[path[t]][i];if(e<0)e=0;for(int t=0;t<=L;t++){if(dig[path[t]][i]!=1)e=dig[path[t]][i];c[t][i]=e/2;}}
  static int cod[S];static char vis[1<<N];memset(vis,0,sizeof vis);for(int t=0;t<=L;t++){int k=0;for(int i=0;i<N;i++)k|=c[t][i]<<i;cod[t]=k;vis[k]=1;}
  static int ch[1<<N],lv[1<<N],rt[1<<N];memset(ch,0,sizeof ch);memset(lv,0,sizeof lv);memset(rt,0,sizeof rt);
  for(int i=0;i<N;i++){
    bool moved=false;
    for(int t=0;t<L;t++){int u=dig[path[t]][i],v=dig[path[t+1]][i];if(u==v)continue;
      if(u!=1){ // leave: what is the next end
        int b=t+1;while(b<L&&dig[path[b+1]][i]==1)b++; bool cross=b<L&&dig[path[b+1]][i]!=u; if(!cross){int x=cod[t]^(1<<i);if(vis[x])notMissed++;ch[x]++;lv[x]++;}}
      else { // arrive: what was the last end
        int a=t;while(a>0&&dig[path[a-1]][i]==1)a--; bool cross=a>0&&dig[path[a-1]][i]!=v; if(!cross){int x=cod[t+1]^(1<<i);if(vis[x])notMissed++;ch[x]++;rt[x]++;}}
    }}
  int mx=0;for(int k=0;k<(1<<N);k++){mx=max(mx,ch[k]);if(lv[k]>1)sameKind[0]++;if(rt[k]>1)sameKind[1]++;}
  chHist[mx]++; if(mx>2&&shown<5){shown++;printf("charge %d:",mx);for(int x:path){printf(" ");for(int z=0;z<N;z++)printf("%d",dig[x][z]);}printf("\n");}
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
  printf("nodes %llu best %d\n",nodes,best);printf("plays %llu notMissed %llu two leaves %llu two returns %llu\n",plays,notMissed,sameKind[0],sameKind[1]);for(int i=0;i<20;i++)if(chHist[i])printf("max charge %d: %llu plays\n",i,chHist[i]); int lastm=-1; map<int,int> mm; for(auto&kv:hist){int m=kv.first[0];mm[m]=max(mm.count(m)?mm[m]:-99,kv.first[1]);} for(auto&kv:mm)printf("missed %d max excess(L+1-2vis) %d\n",kv.first,kv.second);}
