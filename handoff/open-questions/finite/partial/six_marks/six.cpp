// exact adaptive optimum: for each n, minimal cost over k-mark layouts
#include <bits/stdc++.h>
using namespace std;
typedef array<uint64_t,4> B;
static inline B AND(const B&a,const B&b){return {a[0]&b[0],a[1]&b[1],a[2]&b[2],a[3]&b[3]};}
static inline B ANDN(const B&a,const B&b){return {a[0]&~b[0],a[1]&~b[1],a[2]&~b[2],a[3]&~b[3]};}
static inline int pc(const B&a){return __builtin_popcountll(a[0])+__builtin_popcountll(a[1])+__builtin_popcountll(a[2])+__builtin_popcountll(a[3]);}
static inline int lo(const B&a){for(int i=0;i<4;i++)if(a[i])return 64*i+__builtin_ctzll(a[i]);return -1;}
int n,k,H; // budget 2H
int g[16];
vector<B> wet; // offset -H..H
vector<short> memo; // key rep,l,r,side ; -1 unknown
const int INF=10000;
// minimal worst cost from state (<= budget b) or INF
int cost(const B&S,int l,int r,int side){
  int c=pc(S); if(c<=1) return side? r:l;
  if(l+r>=H) return INF;
  int key=((lo(S)*(H+1)+l)*(H+1)+r)*2+side;
  short &m=memo[key]; if(m>=0) return m;
  int best=INF;
  for(int w=0;w<2;w++){
    int tr = w? !side: side;
    int step = (tr==side)?1:(l+r+1);
    if(step>=best) continue;
    int L=l+(!tr),R=r+tr;
    const B&W=wet[(tr?R:-L)+H];
    B Y=AND(S,W),N=ANDN(S,W);
    int a=cost(Y,L,R,tr); if(step+a>=best) continue;
    int b=cost(N,L,R,tr);
    best=min(best,step+max(a,b));
  }
  if(best>INF)best=INF;
  memo[key]=best; return best;
}
int evalLayout(){ // returns cost if <=2H else INF
  vector<char> mk(n,0);int x=0;for(int i=0;i<k;i++){mk[x]=1;x+=g[i];}
  wet.assign(2*H+1,B{0,0,0,0});
  for(int o=-H;o<=H;o++)for(int i=0;i<n;i++){
    if(mk[((i+o)%n+n)%n]) wet[o+H][i>>6]|=1ull<<(i&63);
    int j=i+n; if(mk[((i-o)%n+n)%n]) wet[o+H][j>>6]|=1ull<<(j&63);
  }
  memo.assign((size_t)2*n*(H+1)*(H+1)*2,-1);
  B F{0,0,0,0};for(int i=0;i<2*n;i++)F[i>>6]|=1ull<<(i&63);
  int a=cost(AND(F,wet[H]),0,0,1); if(a>2*H) return INF;
  int b=cost(ANDN(F,wet[H]),0,0,1);
  a=max(a,b); return a>2*H?INF:a;
}
long tested=0;
vector<vector<int>> wins;
bool canon(){ // g minimal among dihedral & asymmetric
  int cnt=0;
  for(int d=0;d<2;d++)for(int s=0;s<k;s++){
    int c=0;
    for(int i=0;i<k&&!c;i++){int y=d?g[((s-i)%k+k)%k]:g[(s+i)%k]; c=(y>g[i])-(y<g[i]);}
    if(c<0) return false; if(c==0) cnt++;
  }
  return cnt==1;
}
bool okgap(int u,int d,int v){int a=min(u,v),b=max(u,v); return d+a<=H+1 && (d+a<H+1 || d>b);}
bool firstonly=false, all=false; // all: no local gap test, every asymmetric layout is played
void rec(int i,int rem){
  if(firstonly && wins.size()) return;
  if(i==k-1){ if(rem<g[0])return; g[i]=rem;
    for(int j=0;j<k;j++) if(!all && !okgap(g[(j+k-1)%k],g[j],g[(j+1)%k])) return;
    if(!canon())return; tested++;
    if(evalLayout()<INF) wins.push_back(vector<int>(g,g+k)); return;}
  // remaining gaps each <=H
  int top=all?n:H; int maxd=min(top,rem-g[0]*(k-1-i)); int mind=max(g[0],rem-top*(k-1-i));
  for(int d=mind;d<=maxd;d++){ g[i]=d; if(!all&&i>=2&&!okgap(g[i-2],g[i-1],g[i]))continue; rec(i+1,rem-d);}
}
int main(int c,char**v){
  k=atoi(v[1]); int lo_=atoi(v[2]),hi=atoi(v[3]); firstonly=c>4&&atoi(v[4]); int cap=c>5?atoi(v[5]):1<<30;
  for(n=lo_;n<=hi;n++){
    bool done=false; 
    all=c>7; for(H=all?1:max(1,(n+ (2*k/3)-1)/(2*k/3)-1);2*H<n&&!done;H++){
      wins.clear();tested=0;
      for(g[0]=1;g[0]*k<=n;g[0]++) rec(1,n-g[0]);
      if(wins.size()){done=true;printf("n=%d cost=%d tested=%ld wins=%zu :",n,2*H,tested,wins.size());
        int q=0;for(auto&w:wins){if(q++>=min(cap,12))break;printf(" (");for(int i=0;i<k;i++)printf("%d%s",w[i],i+1<k?",":")");}
        puts("");}
      else if(c>6) printf("  n=%d H=%d none of %ld\n",n,H,tested);
    }
    if(!done){printf("n=%d cost=%d (lap)\n",n,n);}
    fflush(stdout);
  }
}
