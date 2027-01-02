// Exhaustive list of machines without legal squares on W columns x H rows x 3 levels that are connected
// and have steps - poses = need, and test whether the graph contracts to K_n.
// args: H W n ; for every row mark triple up to flips.  contact = touching rooms allowed, strict = every passage has an inner pose
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef array<int,3> St;
int H,W,n,need; 
struct Core{int nb; vector<array<int,3>> e;}; // e: a,b,longflag
map<vector<int>,int> cache; ll leaves=0,tested=0,okc=0,oks=0;
// does the multigraph contract to K_n ; strict: the non contracted edges must be long
bool contract(int nb,const vector<array<int,3>>&e,int strict){
  int m=e.size(),k=nb-n; if(k<0)return false; vector<int> lab(nb);iota(lab.begin(),lab.end(),0);
  // choose k edges to contract (forest) such that the rest is K_n: simple complete. recursion on edge order
  function<bool(int,int,vector<int>&)> rec=[&](int i,int left,vector<int>&l)->bool{
    if(left==0){ // all others are kept
      set<pair<int,int>> s;int cnt=0;for(int j=0;j<m;j++){int a=l[e[j][0]],b=l[e[j][1]];bool con=j<i&&false;(void)con;if(a==b){continue;}cnt++;if(!s.insert({min(a,b),max(a,b)}).second)return false;if(strict&&!e[j][2])return false;}
      return cnt==n*(n-1)/2;}
    if(m-i<left)return false;
    int a=l[e[i][0]],b=l[e[i][1]];
    if(a!=b){vector<int>l2=l;for(int&x:l2)if(x==b)x=a;if(rec(i+1,left-1,l2))return true;}
    return rec(i+1,left,l);};
  return rec(0,k,lab);}
vector<St> col; vector<vector<int>> nxt; 
int pid(int x,int y,int k){return (x*H+y)*3+k;}
int test(){ // build graph
  static int deg[400],alive[400]; int N=W*H*3; vector<vector<int>> g(N);vector<char> in(N,0);
  for(int x=0;x<W;x++)for(int y=0;y<H;y++)for(int k=0;k<3;k++)if(col[x][k]>>y&1)in[pid(x,y,k)]=1;
  auto ed=[&](int a,int b){if(in[a]&&in[b]){g[a].push_back(b);g[b].push_back(a);}};
  for(int x=0;x<W;x++)for(int y=0;y<H;y++)for(int k=0;k<3;k++){int p=pid(x,y,k);if(!in[p])continue;if(x+1<W)ed(p,pid(x+1,y,k));if(y+1<H)ed(p,pid(x,y+1,k));if(k<2)ed(p,pid(x,y,k+1));}
  vector<int> st;for(int i=0;i<N;i++){deg[i]=g[i].size();alive[i]=in[i];if(in[i]&&deg[i]<2)st.push_back(i);}
  while(st.size()){int p=st.back();st.pop_back();if(!alive[p]||deg[p]>1)continue;alive[p]=0;for(int q:g[p])if(alive[q]){deg[q]--;if(deg[q]<2)st.push_back(q);}}
  vector<int> id(N,-1);int nb=0;for(int i=0;i<N;i++)if(alive[i]&&deg[i]>2)id[i]=nb++;
  vector<array<int,3>> e; for(int i=0;i<N;i++)if(id[i]>=0)for(int q:g[i])if(alive[q]){int p=i,c=q,len=1;while(id[c]<0){int r=-1;for(int t:g[c])if(alive[t]&&t!=p){r=t;break;}p=c;c=r;len++;}
     if(id[c]==id[i])return 0; /* a closed chain is a loop: never K_n */ if(id[c]>id[i])e.push_back({id[i],id[c],len>1});}
  if((int)e.size()-nb!=need)return -1; tested++;
  sort(e.begin(),e.end()); vector<int> key={nb};for(auto&x:e){key.push_back(x[0]);key.push_back(x[1]);key.push_back(x[2]);}
  auto it=cache.find(key);if(it!=cache.end())return it->second;
  int r=contract(nb,e,0)?1:0; if(r&&contract(nb,e,1))r=2; cache[key]=r;return r;}
void show(int b0,int b1,int b2,const char*t){printf("%s %dx%d rows %d %d %d cols",t,W,H,b0,b1,b2);for(auto&s:col)printf(" %x.%x.%x",s[0],s[1],s[2]);puts("");fflush(stdout);}
int main(int c,char**v){H=atoi(v[1]);W=atoi(v[2]);n=atoi(v[3]);need=n*(n-1)/2-n;int N=1<<H;
 auto rev=[&](int a){int r=0;for(int i=0;i<H;i++)if(a>>i&1)r|=1<<(H-1-i);return r;};int shown1=0,shown2=0,nB=0;ll nodes=0;
 for(int b0=0;b0<N;b0++)for(int b2=b0;b2<N;b2++)for(int b1=0;b1<N;b1++){
  if(make_tuple(min(rev(b0),rev(b2)),max(rev(b0),rev(b2)),rev(b1))<make_tuple(b0,b2,b1))continue;
  set<St> seen;int un=b0|b1|b2;
  for(int a=0;a<8;a++)for(int r=un;;r=(r-1)&un){St s={a&1?r&b0:0,a&2?r&b1:0,a&4?r&b2:0};int p=s[0]&s[1],q=s[1]&s[2];if(!(p&p>>1)&&!(q&q>>1))seen.insert(s);if(!r)break;}
  vector<St> S(seen.begin(),seen.end());int m=S.size();vector<int> self(m);
  for(int i=0;i<m;i++){auto&s=S[i];int e=0;for(int k=0;k<3;k++)e+=__builtin_popcount(s[k]&s[k]>>1)-__builtin_popcount(s[k]);self[i]=e+__builtin_popcount(s[0]&s[1])+__builtin_popcount(s[1]&s[2]);}
  vector<vector<array<int,2>>> T(m);
  for(int i=0;i<m;i++)for(int j=0;j<m;j++){auto&a=S[i];auto&b=S[j];bool bad=false;for(int k=0;k<3;k++)if((a[k]&a[k]>>1)&(b[k]&b[k]>>1))bad=true;if((a[0]&a[1]&b[0]&b[1])||(a[1]&a[2]&b[1]&b[2]))bad=true;
    if(!bad){int h=0;for(int k=0;k<3;k++)h+=__builtin_popcount(a[k]&b[k]);T[i].push_back({j,h});}}
  vector<vector<int>> M(W,vector<int>(m,0)); // M[r][s]: best gain of r more columns after s
  for(int r=1;r<W;r++)for(int i=0;i<m;i++){int b=-999;for(auto&t:T[i])b=max(b,t[1]+self[t[0]]+M[r-1][t[0]]);M[r][i]=b;}
  int best=-999;for(int i=0;i<m;i++)best=max(best,self[i]+M[W-1][i]);if(best<need)continue;nB++;
  col.assign(W,St{0,0,0});
  // component labels for the poses of the last column
  function<void(int,int,int,const array<signed char,18>&)> go=[&](int x,int i,int val,const array<signed char,18>&L){nodes++;
    if(x==W-1){ if(val!=need)return; int c=-1;for(int k=0;k<3;k++)for(int y=0;y<H;y++)if(S[i][k]>>y&1){int l=L[k*H+y];if(c<0)c=l;else if(c!=l)return;}
      leaves++;int r=test();if(r>=1){okc++;if(r==2)oks++; if(r==2&&shown2<3){shown2++;show(b0,b1,b2,"STRICT");}else if(r==1&&shown1<3){shown1++;show(b0,b1,b2,"CONTACT");}}return;}
    for(auto&t:T[i]){int j=t[0];int nv=val+t[1]+self[j];if(nv+M[W-2-x][j]<need)continue;
      // merge components
      array<int,40> uf;for(int q=0;q<40;q++)uf[q]=q;function<int(int)> f;auto find=[&](int a){while(uf[a]!=a)a=uf[a];return a;};
      for(int k=0;k<3;k++)for(int y=0;y<H;y++)if(S[j][k]>>y&1){int p=20+k*H+y;
        if(S[i][k]>>y&1)uf[find(p)]=find(L[k*H+y]); if(y&&S[j][k]>>(y-1)&1)uf[find(p)]=find(p-1); if(k&&S[j][k-1]>>y&1)uf[find(p)]=find(p-H);}
      // every old component must continue
      int roots=0;array<signed char,18> L2;L2.fill(-1);array<int,40> nm;nm.fill(-1);int c=0;
      for(int k=0;k<3;k++)for(int y=0;y<H;y++)if(S[j][k]>>y&1){int r=find(20+k*H+y);if(nm[r]<0)nm[r]=c++;L2[k*H+y]=nm[r];}
      bool ok=true;for(int k=0;k<3&&ok;k++)for(int y=0;y<H;y++)if(S[i][k]>>y&1&&nm[find(L[k*H+y])]<0){ok=false;break;} (void)roots;
      // allow finishing early: an empty column after a single component
      if(!ok)continue; col[x+1]=S[j];go(x+1,j,nv,L2);}
  };
  for(int i=0;i<m;i++){if(self[i]+M[W-1][i]<need)continue;array<signed char,18> L;L.fill(-1);int c=0;auto&s=S[i];
    array<int,18> uf;for(int q=0;q<18;q++)uf[q]=q;auto find=[&](int a){while(uf[a]!=a)a=uf[a];return a;};
    for(int k=0;k<3;k++)for(int y=0;y<H;y++)if(s[k]>>y&1){int p=k*H+y;if(y&&s[k]>>(y-1)&1)uf[find(p)]=find(p-1);if(k&&s[k-1]>>y&1)uf[find(p)]=find(p-H);}
    array<int,18> nm;nm.fill(-1);for(int p=0;p<3*H;p++)if(s[p/H]>>(p%H)&1){int r=find(p);if(nm[r]<0)nm[r]=c++;L[p]=nm[r];}
    col[0]=s;go(0,i,self[i],L);}
 }
 printf("DONE %dx%d n=%d: row marks %d nodes %lld connected with right count %lld core graphs %zu contact boards %lld strict boards %lld\n",W,H,n,nB,nodes,leaves,cache.size(),okc,oks);}
