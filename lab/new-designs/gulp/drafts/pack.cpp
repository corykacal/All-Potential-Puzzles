// interior W x D x H, x width, y depth from the hinge, z up. tongue lane fixed.
#include <bits/stdc++.h>
using namespace std; typedef unsigned int u32; typedef array<int,3> P3;
int W=5,D=3,H=2;
int id(int x,int y,int z){return x+W*(y+D*z);}
struct Piece{string name; vector<P3> c; int hollow; /*bitmask of cells that are cups, open to +z*/};
struct Pl{u32 m,h;};
vector<Piece> lib={
 {"crown",{{0,0,0},{1,0,0},{0,1,0},{1,1,0}},15},
 {"trophyT",{{1,0,0},{0,0,1},{1,0,1},{2,0,1}},4},
 {"goblet",{{0,0,0},{0,0,1}},2},
 {"keyL5",{{0,0,0},{1,0,0},{2,0,0},{3,0,0},{3,1,0}},0},
 {"keyY5",{{0,0,0},{1,0,0},{2,0,0},{3,0,0},{2,1,0}},0},
 {"daggerT5",{{0,0,0},{1,0,0},{2,0,0},{2,1,0},{2,-1,0}},0},
 {"barsScrew",{{0,0,0},{1,0,0},{0,0,1},{0,1,1}},0},
 {"barsScrewM",{{0,0,0},{0,1,0},{0,0,1},{1,0,1}},0},
 {"barsL3",{{0,0,0},{1,0,0},{0,0,1}},0},
 {"lampZ",{{0,0,0},{1,0,0},{1,0,1},{2,0,1}},0},
 {"lampL4",{{0,0,0},{1,0,0},{2,0,0},{2,0,1}},0},
 {"bar3",{{0,0,0},{1,0,0},{2,0,0}},0},
 {"bar2",{{0,0,0},{1,0,0}},0},
 {"tripod",{{0,0,0},{1,0,0},{0,1,0},{0,0,1}},0},
 {"pile5",{{0,0,0},{1,0,0},{0,1,0},{1,1,0},{0,0,1}},0},
};
vector<vector<Pl>> places;
vector<Pl> gen(const Piece&p,u32 region){
  vector<Pl> out; set<pair<u32,u32>> seen; int perm[3]={0,1,2};
  do{ for(int s=0;s<8;s++){ int sg[3]={s&1?-1:1,s&2?-1:1,s&4?-1:1};
    int inv=(perm[0]>perm[1])+(perm[0]>perm[2])+(perm[1]>perm[2]); int det=(inv%2?-1:1)*sg[0]*sg[1]*sg[2]; if(det<0) continue;
    vector<P3> q; int mn[3]={99,99,99},mx[3]={-99,-99,-99};
    for(auto&c:p.c){P3 r; for(int k=0;k<3;k++){r[k]=sg[k]*c[perm[k]]; mn[k]=min(mn[k],r[k]); mx[k]=max(mx[k],r[k]);} q.push_back(r);}
    bool up=(perm[2]==2&&sg[2]==1);
    for(int x=0;x+mx[0]-mn[0]<W;x++)for(int y=0;y+mx[1]-mn[1]<D;y++)for(int z=0;z+mx[2]-mn[2]<H;z++){
      u32 m=0,h=0; for(size_t i=0;i<q.size();i++){u32 b=1u<<id(q[i][0]-mn[0]+x,q[i][1]-mn[1]+y,q[i][2]-mn[2]+z); m|=b; if(up&&(p.hollow>>i&1))h|=b;}
      if((m&region)!=m)continue; if(seen.insert({m,h}).second)out.push_back({m,h}); } } }while(next_permutation(perm,perm+3));
  return out;}
struct Fang{u32 end,hol,shadow;int x,y,len;};
vector<Fang> fangs;
int main(int c,char**v){
  // args: tongue spec "a b" rows..., list of piece indices
  u32 region=(1u<<(W*D*H))-1; int tl=atoi(v[1]); for(int k=0;k<tl;k++) region&=~(1u<<id(2,D-1-k,0));
  vector<int> set_; for(int i=2;i<c;i++) set_.push_back(atoi(v[i]));
  int vol=0; for(int i:set_) vol+=lib[i].c.size();
  for(int i:set_) places.push_back(gen(lib[i],region));
  for(int len=1;len<=2;len++)for(int y=0;y<D;y++)for(int x=0;x<W;x++){ Fang f; f.x=x;f.y=y;f.len=len; u32 t=1u<<id(x,y,1),b=1u<<id(x,y,0);
    if(len==2&&!(region&b)) continue;
    f.end= len==2? t:0; f.hol= len==2? b: t; if(len==1&&y==0){f.end=t;f.hol=0;}
    f.shadow=0; if(len==2){ if(y==0) f.shadow=(1u<<id(x,1,1))|(1u<<id(x,1,0)); if(y==1) f.shadow=1u<<id(x,2,1);} 
    if((f.shadow&region)!=f.shadow) continue; fangs.push_back(f);} 
  vector<pair<u32,u32>> sols; int n=set_.size(); vector<int> ord(n); iota(ord.begin(),ord.end(),0);
  sort(ord.begin(),ord.end(),[&](int a,int b){return places[a].size()<places[b].size();});
  function<void(int,u32,u32)> rec=[&](int k,u32 occ,u32 hol){ if(k==n){sols.push_back({region&~occ,hol});return;}
    for(auto&p:places[ord[k]]) if(!(p.m&occ)) rec(k+1,occ|p.m,hol|p.h);} ;
  rec(0,0,0);
  printf("vol %d empties %d packings %zu\n",vol,__builtin_popcount(region)-vol,sols.size()); if(sols.size()==0) return 0;
  // patterns: nL long + nS short with distinct columns
  int F=fangs.size(); vector<vector<char>> fit(F,vector<char>()),sh(F,vector<char>());
  size_t N=sols.size(), B=(N+63)/64; vector<vector<uint64_t>> bf(F,vector<uint64_t>(B)),bs(F,vector<uint64_t>(B));
  for(int f=0;f<F;f++)for(size_t s=0;s<N;s++){auto[E,h]=sols[s]; auto&g=fangs[f]; bool a=(g.end&~E)==0&&(g.hol&~(E|h))==0; if(a){bf[f][s>>6]|=1ull<<(s&63); if((g.shadow&~E)==0) bs[f][s>>6]|=1ull<<(s&63);} }
  map<pair<int,int>,map<string,int>> st; struct Best{int fit,sh;vector<int> f;}; map<pair<int,int>,vector<Best>> best;
  function<void(int,vector<int>&,vector<uint64_t>&,vector<uint64_t>&)> go=[&](int i,vector<int>&cur,vector<uint64_t>&a,vector<uint64_t>&b){
    if(cur.size()>=2){ int nl=0; for(int f:cur) nl+=fangs[f].len==2; if(nl>=1){ int ca=0,cb=0; for(size_t k=0;k<B;k++){ca+=__builtin_popcountll(a[k]);cb+=__builtin_popcountll(b[k]);}
        auto key=make_pair(nl,(int)cur.size()-nl); auto&m=st[key]; m["all"]++; if(cb==0&&ca>0) m["fit_noshut"]++; if(cb==1){m["unique"]++; if(ca>=4) m["unique_fit>=4"]++; best[key].push_back({ca,cb,cur});} if(cb==2)m["two"]++; if(cb>2)m["more"]++; if(cb==0) return;} }
    if(cur.size()==4) return;
    for(int j=i;j<F;j++){ bool ok=true; int nl=fangs[j].len==2; for(int f:cur){ if(fangs[f].x==fangs[j].x&&abs(fangs[f].y-fangs[j].y)<1) ok=false; nl+=fangs[f].len==2;} if(!ok||nl>2) continue;
      vector<uint64_t> a2(B),b2(B); bool any=false; for(size_t k=0;k<B;k++){a2[k]=a[k]&bf[j][k]; b2[k]=b[k]&bs[j][k]; any|=b2[k]!=0;} if(!any&&cur.size()>=1){} cur.push_back(j); go(j+1,cur,a2,b2); cur.pop_back(); } };
  vector<uint64_t> A(B,~0ull); if(N%64) A[B-1]=(1ull<<(N%64))-1; vector<int> cur; vector<uint64_t> A2=A; go(0,cur,A,A2);
  for(auto&[k,m]:st){ printf("long %d short %d:",k.first,k.second); for(auto&[s,x]:m) printf(" %s=%d",s.c_str(),x); auto&b=best[k]; sort(b.begin(),b.end(),[](const Best&a,const Best&b){return a.fit>b.fit;}); for(size_t i=0;i<min<size_t>(3,b.size());i++){ printf("  [fit %d:",b[i].fit); for(int f:b[i].f) printf(" %c%d%d",fangs[f].len==2?'L':'s',fangs[f].x,fangs[f].y); printf("]");} puts(""); }
}
