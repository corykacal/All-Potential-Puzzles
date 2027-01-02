#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std;
static int m,k; static int sz[16],off[16],str[16]; static int N;
static uint64_t C[16][8]; // C[b][a]: bitmask over global places
static int base[16];
static vector<int> comp,mark; static vector<unsigned char> leg; static int stamp=0;
static vector<int> mem;
static void rec(int b,int id,uint64_t used,unsigned Y){ // used: places chosen
  if(b==m){mem.push_back(id);return;}
  int top=sz[b]; if(b<k&&!(Y>>b&1)) top=off[b];
  for(int a=0;a<top;a++){ if(C[b][a]&used) continue; rec(b+1,id+a*str[b],used|(1ull<<(base[b]+a)),Y);} }
extern "C" {
int init(int m_,int k_,const int*s,const int*o){m=m_;k=k_;N=1;for(int b=m-1;b>=0;b--){sz[b]=s[b];if(b<k)off[b]=o[b];str[b]=N;N*=sz[b];}int t=0;for(int b=0;b<m;b++){base[b]=t;t+=sz[b];}comp.assign(N,-1);mark.assign(N,0);leg.assign(N,0);return N;}
void setc(int b,int a,uint64_t v){C[b][a]=v;}
int count(unsigned Y){mem.clear();rec(0,0,0,Y);return mem.size();}
static inline bool okY(int t,unsigned Y){for(int b=0;b<k;b++)if(!(Y>>b&1)&&t/str[b]%sz[b]==off[b])return false;return true;}
static inline int pc(int t){int c=0;for(int b=0;b<k;b++)c+=t/str[b]%sz[b]==off[b];return c;}
int cuts(const unsigned*Ys,int nY,int maxbad,int per,int cap,int*out,unsigned rnd,int*lastsize){
  int w=0,bad=0; vector<int> ms;
  for(int y=0;y<nY;y++){ unsigned Y=Ys[y]; if(y&&bad&&__builtin_popcount(Y)!=__builtin_popcount(Ys[y-1])) return w; *lastsize=__builtin_popcount(Y);
    mem.clear(); rec(0,0,0,Y); ms=mem; for(int p:ms){leg[p]=1;comp[p]=-1;} if(ms.empty()) return -(int)Y;
    vector<vector<int>> cs;
    for(int s:ms) if(comp[s]<0){int c=cs.size();cs.push_back({s});comp[s]=c;auto&v=cs.back();for(size_t h=0;h<v.size();h++){int u=v[h];for(int b=0;b<m;b++){int d=u/str[b]%sz[b];for(int e=-1;e<=1;e+=2){if(d+e<0||d+e>=sz[b])continue;int t=u+e*str[b];if(leg[t]&&comp[t]<0){comp[t]=c;v.push_back(t);}}}}}
    for(int p:ms)leg[p]=0;
    if(cs.size()>1){ sort(cs.begin(),cs.end(),[](const vector<int>&a,const vector<int>&b){return a.size()<b.size();});
      auto pick=[&](vector<int>&v){int q=-1,best=99;for(int x:v){int c=pc(x);rnd=rnd*1103515245+12345;if(c<best||(c==best&&(rnd>>16)%7==0)){best=c;q=x;}}return q;};
      int q=pick(cs.back());
      for(int c=0;c<(int)cs.size()-1&&c<per;c++){auto&v=cs[c];stamp++;for(int x:v)mark[x]=stamp;int p=pick(v);int w0=w;if(w+4>cap)return w;out[w++]=Y;out[w++]=p;out[w++]=q;out[w++]=0;int n=0;
        for(int u:v)for(int b=0;b<m;b++){int d=u/str[b]%sz[b];for(int e=-1;e<=1;e+=2){if(d+e<0||d+e>=sz[b])continue;if(b<k&&d+e==off[b]&&!(Y>>b&1))continue;int t=u+e*str[b];if(mark[t]!=stamp){mark[t]=stamp;if(w>=cap)return w0;out[w++]=t;n++;}}}
        out[w0+3]=n;bad++;}
      if(bad>=maxbad)return w;}}
  return w;}
}
