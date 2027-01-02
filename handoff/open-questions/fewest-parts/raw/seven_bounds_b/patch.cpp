// Exhaustive search for supports: color patches glued along a fixed branch graph.
// stdin: v h k ; m ; then m lines a b r1..rk (net count of a->b per color)
// args: mode(min|all|first) total_ordinary [limit]
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
int v,h,k,m; int row[16][16][4]; bool high[16][16];
int need[4][16][16]; // demand of directed edges per color
int third[16][16];   // third vertex of triangle on directed ordinary edge, -1 if none
int cnt=0, total; int lo[5],hi[5]; // ordinary counters
vector<array<int,4>> tri; U nodes=0, sols=0, capn=~0ULL; int seen; 
vector<pair<int,int>> openq; // directed edges still wanted
int patchstart; int colLimit; bool minmode=false; int minfound; long long hist[64];
vector<int> order_; bool firstonly=false; bool stopf=false; U patches[4];
vector<vector<array<int,4>>> found;
int demandLeft[4];
void color(int ci);
bool put(int c,int a,int b){ // directed edge a->b in a new triangle, third set by caller
  return true;}
void grow(int ci){
  if(stopf) return; nodes++; if(nodes>capn){stopf=true;return;}
  int c=order_[ci];
  // choose wanted edge with fewest candidates
  int ba=-1,bb=-1; int bestn=99; vector<int> bestc;
  for(auto&p:openq){int a=p.first,b=p.second; // need triangle with directed edge a->b
    vector<int> cand; int x=third[b][a];
    int mx=min(v-1,seen);
    for(int y=0;y<=mx;y++){ if(y==a||y==b||y==x) continue; if(y>=seen&&y>seen) break;
      // edges b->y, y->a
      bool ok=true; int add=0;
      int q[2][2]={{b,y},{y,a}};
      for(auto&e:q){int s=e[0],t=e[1]; if(high[s][t]){ if(need[c][s][t]<=0){ok=false;break;} }
        else { if(third[s][t]>=0){ok=false;break;}
          if(third[t][s]>=0){ // opposite present: must be open in this patch and third differs
            int o=(s==b)?a:b; if(third[t][s]==o){ok=false;break;}
            bool isopen=false; for(auto&z:openq) if(z.first==s&&z.second==t){isopen=true;break;} if(!isopen){ok=false;break;} }
          else add++; } }
      if(ok && cnt+add<=hi[ci]) cand.push_back(y);
    }
    if((int)cand.size()<bestn){bestn=cand.size();bestc=cand;ba=a;bb=b; if(!bestn) return;}
  }
  if(ba<0){ // patch closed
    if(demandLeft[c]) return;
    if(cnt<lo[ci]) return;
    patches[ci]++;
    if(minmode){hist[cnt]++; return;}
    color(ci+1); return; }
  for(int y:bestc){
    // add triangle ba->bb->y
    auto so=openq; int sc=cnt,ss=seen; int D=0; if(y>=seen) seen=y+1;
    int e[3][3]={{ba,bb,y},{bb,y,ba},{y,ba,bb}};
    for(auto&q:e){int s=q[0],t=q[1],o=q[2]; if(high[s][t]){need[c][s][t]--;D++;} else {
        third[s][t]=o; if(third[t][s]>=0){ for(size_t i=0;i<openq.size();i++) if(openq[i].first==s&&openq[i].second==t){openq.erase(openq.begin()+i);break;} }
        else {cnt++; openq.push_back({t,s});} } }
    demandLeft[c]-=D; tri.push_back({ba,bb,y,c});
    grow(ci);
    tri.pop_back(); demandLeft[c]+=D;
    for(auto&q:e){int s=q[0],t=q[1]; if(high[s][t])need[c][s][t]++; else third[s][t]=-1;}
    openq=so; cnt=sc; seen=ss; if(stopf) return;
  }
}
void color(int ci){
  if(stopf) return;
  if(ci==k){ if(cnt!=total) return; sols++; if(found.size()<20) found.push_back(tri); if(firstonly) stopf=true; return; }
  int c=order_[ci]; // root: an H directed edge with least demand
  int ra=-1,rb=-1,rn=99; for(int a=0;a<h;a++)for(int b=0;b<h;b++) if(need[c][a][b]>0&&need[c][a][b]<rn){rn=need[c][a][b];ra=a;rb=b;}
  if(ra<0){fprintf(stderr,"empty color\n");exit(1);}
  for(int y=0;y<=min(v-1,seen);y++){ if(y==ra||y==rb) continue; int ss=seen,sc=cnt;
    int e[3][3]={{ra,rb,y},{rb,y,ra},{y,ra,rb}}; bool ok=true;
    for(auto&q:e){int s=q[0],t=q[1]; if(high[s][t]){if(need[c][s][t]<=0)ok=false;} else if(third[s][t]>=0||third[t][s]>=0) ok=false;}
    if(!ok) continue; if(y>=seen)seen=y+1; int D=0;
    for(auto&q:e){int s=q[0],t=q[1]; if(high[s][t]){need[c][s][t]--;D++;} else {third[s][t]=q[2];cnt++;openq.push_back({t,s});}}
    demandLeft[c]-=D; tri.push_back({ra,rb,y,c});
    if(cnt<=hi[ci]) grow(ci);
    tri.pop_back(); demandLeft[c]+=D; for(auto&q:e){int s=q[0],t=q[1]; if(high[s][t])need[c][s][t]++; else third[s][t]=-1;}
    openq.clear(); cnt=sc; seen=ss; if(stopf) return; }
}
int main(int argc,char**argv){
  string mode=argv[1]; total=atoi(argv[2]); if(argc>3) capn=strtoull(argv[3],0,10);
  if(scanf("%d%d%d%d",&v,&h,&k,&m)!=4) return 1;
  for(int i=0;i<m;i++){int a,b;scanf("%d%d",&a,&b);high[a][b]=high[b][a]=true;for(int c=0;c<k;c++){int r;scanf("%d",&r); if(r>0)need[c][a][b]=r; else need[c][b][a]=-r; demandLeft[c]+=abs(r);}}
  memset(third,-1,sizeof third); seen=h;
  // minima per color by increasing bound
  vector<int> mn(k); minmode=true;
  for(int c=0;c<k;c++){ order_={c}; int L; for(L=0;L<=total;L++){ memset(hist,0,sizeof hist); hi[0]=L; lo[0]=0; 
      int kk=k; order_={c}; color(0); if(hist[L]) break; if(stopf) break; }
    mn[c]=L; printf("color %d rim %d least ordinary %d count %lld nodes %llu\n",c,demandLeft[c],L,L<64?hist[L]:0,nodes); }
  int sum=accumulate(mn.begin(),mn.end(),0); printf("sum of minima %d total %d\n",sum,total); fflush(stdout);
  if(mode=="min"||sum>total){ printf("%s\n",sum>total?"EXCLUDED by minima":""); return 0; }
  minmode=false; firstonly=(mode=="first"); nodes=0; 
  order_.resize(k); iota(order_.begin(),order_.end(),0); 
  sort(order_.begin(),order_.end(),[&](int a,int b){return mn[a]>mn[b];});
  int pre=0; vector<int> suf(k+1,0); for(int i=k-1;i>=0;i--)suf[i]=suf[i+1]+mn[order_[i]];
  for(int i=0;i<k;i++){hi[i]=total-suf[i+1]; lo[i]=0;} lo[k-1]=total;
  memset(patches,0,sizeof patches); color(0);
  printf("solutions %llu nodes %llu %s patches",sols,nodes,(stopf&&!sols)?"CUT":"complete"); for(int i=0;i<k;i++)printf(" %llu",patches[i]); puts("");
  for(auto&f:found){ printf("T"); for(auto&t:f)printf(" %d,%d,%d,%d",t[0],t[1],t[2],t[3]); puts(""); if(firstonly)break; }
}
