#include <vector>
#include <cstdint>
#include <cstring>
#include <algorithm>
using namespace std;
// graph of poses; adjacency built from sizes
static int m,N; static vector<int> sz,str; static vector<uint32_t> dem; static int k;
extern "C" {
int init(int m_,int k_,const int*s,const int*ontop){ m=m_;k=k_; sz.assign(s,s+m); str.assign(m,1); N=1; for(int b=m-1;b>=0;b--){str[b]=N;N*=sz[b];}
  dem.assign(N,0); for(int p=0;p<N;p++) for(int i=0;i<k;i++) if(p/str[i]%sz[i]==ontop[i]) dem[p]|=1u<<i; return N;}
unsigned demand(int p){return dem[p];}
// returns number of ints written: records Y, p, q, nb, boundary...
int cuts(const unsigned char*L,const unsigned*Ys,int nY,int maxbad,int per,int cap,int*out,unsigned rnd){
  vector<int> legal; for(int p=0;p<N;p++) if(L[p]) legal.push_back(p);
  vector<int> comp(N,-1), mark(N,0); int w=0,bad=0,stamp=0; vector<int> st,mem;
  for(int y=0;y<nY;y++){ unsigned Y=Ys[y]; mem.clear(); for(int p:legal) if(!(dem[p]&~Y)){mem.push_back(p);comp[p]=-1;}
    vector<vector<int>> cs;
    for(int s:mem) if(comp[s]<0){ int c=cs.size(); cs.push_back({s}); comp[s]=c; auto&v=cs.back(); for(size_t h=0;h<v.size();h++){int u=v[h]; for(int b=0;b<m;b++){int d=u/str[b]%sz[b]; for(int e=-1;e<=1;e+=2){ if(d+e<0||d+e>=sz[b])continue; int t=u+e*str[b]; if(L[t]&&!(dem[t]&~Y)&&comp[t]<0){comp[t]=c;v.push_back(t);}}}}}
    if(cs.size()==0){ return -1; }
    if(cs.size()>1){ sort(cs.begin(),cs.end(),[](auto&a,auto&b){return a.size()<b.size();});
      int q=-1;{auto&v=cs.back(); int best=99; for(int x:v){int c=__builtin_popcount(dem[x]); rnd=rnd*1103515245+12345; if(c<best||(c==best&&(rnd>>16)%7==0)){best=c;q=x;}}}
      for(int c=0;c<(int)cs.size()-1&&c<per;c++){ auto&v=cs[c]; stamp++; for(int x:v)mark[x]=stamp; int p=-1,best=99; for(int x:v){int z=__builtin_popcount(dem[x]); rnd=rnd*1103515245+12345; if(z<best||(z==best&&(rnd>>16)%7==0)){best=z;p=x;}}
        int w0=w; if(w+4>cap) return w; out[w++]=Y;out[w++]=p;out[w++]=q;out[w++]=0; int n=0;
        for(int u:v) for(int b=0;b<m;b++){int d=u/str[b]%sz[b]; for(int e=-1;e<=1;e+=2){ if(d+e<0||d+e>=sz[b])continue; int t=u+e*str[b]; if(mark[t]!=stamp&&!(dem[t]&~Y)){mark[t]=stamp; if(w>=cap) return w0; out[w++]=t;n++;}}}
        out[w0+3]=n; bad++; }
      if(bad>=maxbad) return w; } }
  return w; }
}
