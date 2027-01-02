// for every connected rule on five switches without a seven-of-eight block look for one hidden part
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <random>
#include <immintrin.h>
using namespace std; typedef uint32_t u32;
#define pc __builtin_popcount
static u32 D[5]={0xAAAAAAAAu,0xCCCCCCCCu,0xF0F0F0F0u,0xFF00FF00u,0xFFFF0000u};
static inline u32 sh(u32 x,int i){return ((x&D[i])>>(1<<i))|((x&~D[i])<<(1<<i));}
static inline u32 flood(u32 s,u32 in){while(1){u32 n=s;for(int i=0;i<5;i++)n|=sh(s,i);n&=in;if(n==s)return s;s=n;}}
vector<u32> F; vector<u32> P;
mt19937 rng(1);
static int solve(u32 R,int tries,vector<u32>*ob=0,vector<pair<int,int>>*oe=0){
  u32 S=~0u; for(u32 m:P) if(!(m&R)) S&=~m;
  u32 bag[243]; int nb=0; u32 cube[243]; int nc=0;
  for(u32 m:F){ if(!(m&~R))cube[nc++]=m; u32 a=m&S; if(a&&!(a&~R)){ bool in=false; for(int i=0;i<nb&&!in;i++) if(!(a&~bag[i])) in=true; if(in)continue; int k=0; for(int i=0;i<nb;i++) if(bag[i]&~a) bag[k++]=bag[i]; nb=k; bag[nb++]=a; } }
  if(nb>40) return -1;
  struct E{int w,i,j;}; vector<E> e; for(int i=0;i<nb;i++)for(int j=i+1;j<nb;j++){u32 I=bag[i]&bag[j]; if(I)e.push_back({pc(I),i,j});}
  static signed char comp[243][40];
  for(int t=0;t<tries;t++){
    if(t) shuffle(e.begin(),e.end(),rng);
    stable_sort(e.begin(),e.end(),[](const E&a,const E&b){return a.w>b.w;});
    int cnt[243]; for(int c=0;c<nc;c++){cnt[c]=0;for(int i=0;i<nb;i++){ if(!(cube[c]&~bag[i])){comp[c][i]=i;cnt[c]++;} else comp[c][i]=-1; }}
    int cs[243]; if(oe)oe->clear();
    for(auto&x:e){ u32 I=bag[x.i]&bag[x.j]; int m=0; bool ok=true; for(int c=0;c<nc;c++) if(!(cube[c]&~I)){ if(comp[c][x.i]==comp[c][x.j]){ok=false;break;} cs[m++]=c; }
      if(!ok)continue; if(oe)oe->push_back({x.i,x.j});
      for(int q=0;q<m;q++){int c=cs[q]; int a=comp[c][x.i],b=comp[c][x.j]; for(int i=0;i<nb;i++) if(comp[c][i]==b) comp[c][i]=a; cnt[c]--; } }
    bool good=true; for(int c=0;c<nc;c++) if(cnt[c]!=1){good=false;break;}
    if(good){ if(ob)ob->assign(bag,bag+nb); return 1; }
  }
  return 0;
}
int main(int argc,char**argv){
  for(int t=0;t<243;t++){int x=t,d[5];for(int i=0;i<5;i++){d[i]=x%3;x/=3;}u32 m=0;for(int v=0;v<32;v++){bool ok=true;for(int i=0;i<5;i++)if(d[i]!=2&&d[i]!=((v>>i)&1))ok=false;if(ok)m|=1u<<v;}F.push_back(m);}
  sort(F.begin(),F.end(),[](u32 a,u32 b){return pc(a)>pc(b);});
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int b=0;b<4;b++){u32 m=0;for(int v=0;v<32;v++)if(((v>>i)&1)==(b&1)&&((v>>j)&1)==(b>>1))m|=1u<<v;P.push_back(m);}
  FILE*f=fopen(argv[1],"r"); int tries=atoi(argv[2]); u32 r; long ok=0,bad=0; FILE*o=fopen(argv[3],"w"); while(fscanf(f,"%u",&r)==1){ if(solve(r,tries)==1)ok++; else {bad++; fprintf(o,"%u\n",r);} } fclose(o); printf("served %ld not %ld\n",ok,bad); }
