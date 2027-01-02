// How many pushes does a maze with invisible walls cost in the worst case?
//
// A knob stands on a known map of rooms. Some passages are closed by hidden walls. A push along an
// open passage moves the knob, a push against a wall is felt and costs one push too. The player
// knows the map, the start and the goal. This program finds the exact least number of pushes that
// is enough for every allowed set of walls.
//
// Method: full search over what the player knows. A passage is unknown, open or closed. The player
// walks through known open passages to an unknown passage and tries it. All values are exact.
//
// Use:  walls_by_touch BOARD [k=K] [len=L] [task=reach|learn] [from=A] [to=B] [show]
//   BOARD  grid:RxC  path:N  cycle:N  complete:N  arms:MxL (M separate ways of length L)
//          or  edges:N:0-1,1-2,...
//   k=K    the player knows that there are at most K walls
//   len=L  the player knows that some open way has at most L steps
//   task=learn  feel every wall that can be felt, instead of reaching the goal
//   show   print one worst layout for a best plan (reach only)
// Build: g++ -O2 -std=c++17 -o walls_by_touch walls_by_touch.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef unsigned long long u64;
struct Key { u64 open, shut; int at; bool operator==(const Key&o)const{return open==o.open&&shut==o.shut&&at==o.at;} };
struct Hash { size_t operator()(const Key&k)const{ u64 h=k.open*0x9E3779B97F4A7C15ULL; h^=h>>29; h+=k.shut*0xBF58476D1CE4E5B9ULL; h^=h>>31; h+=k.at; h*=0x94D049BB133111EBULL; return h^(h>>30);} };
int n=0,s=0,t=-1,maxWalls=1000,maxLen=1000; bool learn=false;
vector<pair<int,int>> E; vector<vector<pair<int,int>>> adj; // (neighbor, edge)
int rowsN=0,colsN=0;
unordered_map<Key,int,Hash> memo;
void addEdge(int a,int b){E.push_back({a,b});}
// distances from a over the passages in mask
void bfs(int a,u64 mask,int*d){ fill(d,d+n,-1); static int q[64]; int h=0,e=0; q[e++]=a; d[a]=0;
  while(h<e){int v=q[h++]; for(auto&p:adj[v]) if((mask>>p.second&1)&&d[p.first]<0){d[p.first]=d[v]+1;q[e++]=p.first;}} }
u64 full(){return E.size()==64?~0ULL:((1ULL<<E.size())-1);}
// can the walls still be exactly as known, with some allowed completion?
bool possible(u64 shut){ if(learn) return true; if(__builtin_popcountll(shut)>maxWalls) return false;
  int d[64]; bfs(s,full()&~shut,d); return d[t]>=0&&d[t]<=maxLen; }
int value(Key k){
  if(!learn&&k.at==t) return 0;
  auto it=memo.find(k); if(it!=memo.end()) return it->second;
  int d[64]; bfs(k.at,k.open,d);
  int best=1<<20; bool any=false; u64 known=k.open|k.shut;
  for(size_t i=0;i<E.size();i++) if(!(known>>i&1)){
    int a=E[i].first,b=E[i].second;
    bool closedOk=-1, did=false; (void)did; int shutVal=-2;
    for(int side=0;side<2;side++){ int u=side?b:a,v=side?a:b; if(d[u]<0) continue; any=true;
      if(d[u]+1>=best) continue;
      closedOk=possible(k.shut|1ULL<<i);
      int o=value({k.open|1ULL<<i,k.shut,v}); int w=0;
      if(d[u]+1+o<best){ if(closedOk) w=value({k.open,k.shut|1ULL<<i,u}); best=min(best,d[u]+1+max(o,w)); }
      (void)shutVal;
    } }
  if(!any) best=0;
  memo.emplace(k,best); return best; }
int main(int c,char**v){
  if(c<2){fprintf(stderr,"see the header for the use\n");return 2;}
  string b=v[1]; auto col=b.find(':'); string kind=b.substr(0,col),arg=b.substr(col+1); int x=0,y=0; sscanf(arg.c_str(),"%dx%d",&x,&y);
  if(kind=="grid"){rowsN=x;colsN=y;n=x*y;for(int i=0;i<x;i++)for(int j=0;j<y;j++){if(j+1<y)addEdge(i*y+j,i*y+j+1);if(i+1<x)addEdge(i*y+j,i*y+j+y);}}
  else if(kind=="path"){n=x;for(int i=0;i+1<x;i++)addEdge(i,i+1);}
  else if(kind=="cycle"){n=x;for(int i=0;i<x;i++)addEdge(i,(i+1)%x);t=x/2;}
  else if(kind=="complete"){n=x;for(int i=0;i<x;i++)for(int j=i+1;j<x;j++)addEdge(i,j);}
  else if(kind=="arms"){n=x*(y-1)+2;for(int i=0;i<x;i++){int p=0;for(int j=0;j<y-1;j++){int q=1+i*(y-1)+j;addEdge(p,q);p=q;}addEdge(p,n-1);}}
  else if(kind=="edges"){n=x;string e=arg.substr(arg.find(':')+1);size_t p=0;while(p<e.size()){int a,d;sscanf(e.c_str()+p,"%d-%d",&a,&d);addEdge(a,d);p=e.find(',',p);if(p==string::npos)break;p++;}}
  if(t<0)t=n-1; bool show=false;
  for(int i=2;i<c;i++){string o=v[i];if(o=="show")show=true;else if(o=="task=learn")learn=true;else{auto q=o.find('=');string a=o.substr(0,q);int z=atoi(o.c_str()+q+1);if(a=="k")maxWalls=z;if(a=="len")maxLen=z;if(a=="from")s=z;if(a=="to")t=z;}}
  adj.resize(n);for(size_t i=0;i<E.size();i++){adj[E[i].first].push_back({E[i].second,i});adj[E[i].second].push_back({E[i].first,i});}
  if(!possible(0)){puts("no allowed layout");return 1;}
  int r=value({0,0,s}); printf("%s rooms=%d passages=%zu price=%d states=%zu\n",v[1],n,E.size(),r,memo.size());
  if(show&&!learn){ Key k{0,0,s}; string log;
    while(k.at!=t){ int d[64];bfs(k.at,k.open,d);int val=value(k);bool done=false;
      for(size_t i=0;i<E.size()&&!done;i++)if(!((k.open|k.shut)>>i&1))for(int side=0;side<2&&!done;side++){int u=side?E[i].second:E[i].first,w=side?E[i].first:E[i].second;if(d[u]<0)continue;
        int o=value({k.open|1ULL<<i,k.shut,w});bool ok=possible(k.shut|1ULL<<i);int z=ok?value({k.open,k.shut|1ULL<<i,u}):-1;
        if(d[u]+1+max(o,z)==val){done=true;log+=" "+to_string(u)+(z>=o?"|":">")+to_string(w);if(z>=o)k={k.open,k.shut|1ULL<<i,u};else k={k.open|1ULL<<i,k.shut,w};}}}
    int d[64];bfs(s,full()&~k.shut,d); printf("tries:%s\nwalls=%d shortest open way=%d\n",log.c_str(),__builtin_popcountll(k.shut),d[t]);
    if(rowsN){auto wall=[&](int a,int b){for(size_t i=0;i<E.size();i++)if(E[i]==make_pair(a,b))return (bool)(k.shut>>i&1);return false;};
      string line="+";for(int j=0;j<colsN;j++)line+="---+";puts(line.c_str());
      for(int i=0;i<rowsN;i++){string m="|",l="+";for(int j=0;j<colsN;j++){int q=i*colsN+j;m+=q==s?" S ":q==t?" G ":"   ";m+=(j+1==colsN||wall(q,q+1))?"|":" ";l+=(i+1==rowsN||wall(q,q+colsN))?"---+":"   +";}puts(m.c_str());puts(l.c_str());}}}
}
