// Peppermill. Exact depth with any shaft depths. Run: peppermill_uneven 3 3 3 3 3 3 3 3 3 3 1  (shafts, upper depths, lower depths, barrels of each kind)
// TWIN DRUMS, general model with honest falls. Drum A has N shafts of depth a[i], drum B has N shafts of depth b[j] (in barrels). Relative twist t: A-shaft i faces B-shaft (i+t)%N.
// Settled state with drum D down. Moves: twist one click left or right (upper leftovers slide over the lower deck and DROP wherever there is room), turn over (everything that can fall falls).
// Everything is deterministic. Cost = turnovers (0-1 BFS, twists free) and also total actions. Goal: every column that holds barrels has a single kind (spare anywhere), i.e. each lower shaft uniform.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; static uint64_t sx=88172645463325252ULL; static inline uint32_t rnd(){ sx^=sx<<7; sx^=sx>>9; return (uint32_t)(sx>>11);} 
int N; int a[6],b[6]; int kinds; 
struct St{ // stacks listed from floor to mouth, 3 bits per barrel, length separate
  unsigned char A[6][5],B[6][5]; unsigned char la[6],lb[6]; unsigned char t,d; };
static u64 mixk(u64 h,u64 v){h^=v+0x9E3779B97F4A7C15ULL+(h<<6)+(h>>2); h*=0xff51afd7ed558ccdULL; h^=h>>33; return h;}
static string key(const St&s){ string k; k.reserve(40); for(int i=0;i<N;i++){k+=char('0'+s.la[i]); for(int z=0;z<s.la[i];z++)k+=char('a'+s.A[i][z]);} k+='|'; for(int i=0;i<N;i++){k+=char('0'+s.lb[i]); for(int z=0;z<s.lb[i];z++)k+=char('a'+s.B[i][z]);} k+=char('0'+s.t); k+=char('0'+s.d); return k; }
static void settle(St&s){ for(int i=0;i<N;i++){int j=(i+s.t)%N; if(s.d==1){ while(s.la[i]&&s.lb[j]<b[j]){ s.B[j][s.lb[j]++]=s.A[i][--s.la[i]]; } } else { while(s.lb[j]&&s.la[i]<a[i]){ s.A[i][s.la[i]++]=s.B[j][--s.lb[j]]; } } } }
static bool goal(const St&s){ // lower drum: each shaft uniform; all barrels of one kind together except the leftovers that sit above
  for(int j=0;j<N;j++){ const unsigned char*p=s.d?s.B[j]:s.A[j]; int l=s.d?s.lb[j]:s.la[j]; for(int z=1;z<l;z++)if(p[z]!=p[0])return false; }
  return true; }
int main(int argc,char**argv){ // N a.. b.. kindsCounts: k0 k1 .. ; spare = last
  N=atoi(argv[1]); int p=2; int sa=0,sb=0; for(int i=0;i<N;i++){a[i]=atoi(argv[p++]);sa+=a[i];} for(int i=0;i<N;i++){b[i]=atoi(argv[p++]);sb+=b[i];} vector<int> bar; kinds=0; while(p<argc){int c=atoi(argv[p++]); for(int z=0;z<c;z++)bar.push_back(kinds); kinds++;} int K=bar.size();
  // forward exploration from a random settled start: find component, then reverse BFS from goal states
  St s; memset(&s,0,sizeof s); s.d=1; for(int i=K-1;i>0;i--)swap(bar[i],bar[rnd()%(i+1)]); int q=0; for(int j=0;j<N;j++)while(s.lb[j]<b[j]&&q<K)s.B[j][s.lb[j]++]=bar[q++]; for(int i=0;i<N&&q<K;i++)while(s.la[i]<a[i]&&q<K)s.A[i][s.la[i]++]=bar[q++]; if(q<K){puts("too many barrels");return 1;} settle(s);
  unordered_map<string,int> id; vector<St> st; vector<array<int,3>> to; id[key(s)]=0; st.push_back(s); auto add=[&](const St&x){auto k=key(x); auto it=id.find(k); if(it!=id.end())return it->second; int n=st.size(); id[k]=n; st.push_back(x); return n;}; size_t lim=6000000; for(size_t i=0;i<st.size()&&st.size()<lim;i++){ St x=st[i]; array<int,3> o; St y=x; y.t=(y.t+1)%N; settle(y); o[0]=add(y); y=x; y.t=(y.t+N-1)%N; settle(y); o[1]=add(y); y=x; y.d^=1; settle(y); o[2]=add(y); to.push_back(o);} 
  int S=st.size(); if((int)to.size()<S){printf("more than %zu situations\n",lim);return 0;} vector<int> deg(S+1,0); for(int i=0;i<S;i++)for(int z:to[i])deg[z+1]++; for(int i=0;i<S;i++)deg[i+1]+=deg[i]; vector<int> rev(deg[S]),pos(deg.begin(),deg.end()); vector<char> rc(deg[S]); for(int i=0;i<S;i++)for(int k=0;k<3;k++){int z=to[i][k]; rc[pos[z]]=k==2; rev[pos[z]++]=i;}
  auto bfs=[&](int mode){ vector<int> D(S,-1); deque<int> dq; int g=0; for(int i=0;i<S;i++)if(goal(st[i])){D[i]=0;dq.push_back(i);g++;} while(!dq.empty()){int x=dq.front();dq.pop_front(); for(int e=deg[x];e<deg[x+1];e++){int y=rev[e],w=mode?1:rc[e]; if(D[y]<0||D[y]>D[x]+w){D[y]=D[x]+w; if(w)dq.push_back(y);else dq.push_front(y);} }} long sum=0;int mx=0,un=0; for(int v:D){if(v<0)un++;else{sum+=v;mx=max(mx,v);}} printf("  %s: hardest %d, mean %.1f, cannot be solved %d of %d, solved states %d\n",mode?"every click counted":"turnovers only",mx,S>un?(double)sum/(S-un):0.0,un,S,g); };
  printf("N=%d A=",N); for(int i=0;i<N;i++)printf("%d",a[i]); printf(" B="); for(int i=0;i<N;i++)printf("%d",b[i]); printf(" barrels %d: situations %d\n",K,S); bfs(0); bfs(1);
  // is the whole thing strongly connected? (can every situation come back to the first one)
  vector<char> ok(S,0); vector<int> qv={0}; ok[0]=1; for(size_t i=0;i<qv.size();i++)for(int e=deg[qv[i]];e<deg[qv[i]+1];e++)if(!ok[rev[e]]){ok[rev[e]]=1;qv.push_back(rev[e]);} printf("  situations that can return to the first one: %zu of %d\n",qv.size(),S); }
