// 4 lids u,d (inner) l,r (outer) each 0..N-1. 4 pair mazes. Each maze: N*N cells, walls on unit edges.
#include <bits/stdc++.h>
using namespace std;
const int N=4; const int S=N*N*N*N;
typedef mt19937 RNG;
// maze m: A-edge (inner lid moves a->a+1 at outer b): bit a*N+b ; B-edge (outer moves b->b+1 at inner a): bit a*N+b
struct Mz{ unsigned A,B; };
struct P{ Mz m[4]; }; // 0:UL 1:UR 2:DL 3:DR
int SYM=0;
inline int id(int u,int d,int l,int r){return ((u*N+d)*N+l)*N+r;}
void sym(P&p){ if(SYM==1){p.m[3]=p.m[0];p.m[2]=p.m[1];} if(SYM==2){ p.m[1]=p.m[0];p.m[3]=p.m[2]; } }
struct R{int steps,push,reach,dec,deg3,dead;double score;};
vector<array<int,4>> nb; 
bool canmove(const P&p,int*s,int k,int dir){ // k 0 u,1 d,2 l,3 r
  int v=s[k], lo=dir>0?v:v-1; if(lo<0||lo>=N-1) return false;
  if(k<2){ for(int o=0;o<2;o++){ int b=s[2+o]; if(!((p.m[k*2+o].A>>(lo*N+b))&1)) return false;} }
  else { for(int i=0;i<2;i++){ int a=s[i]; if(!((p.m[i*2+(k-2)].B>>(a*N+lo))&1)) return false;} }
  return true; }
static int dist_[S],distg[S],back_[S];
int bfs(const P&p,int st,int*dist,bool push){
  fill(dist,dist+S,-1); vector<int>q={st}; dist[st]=0; 
  for(size_t i=0;i<q.size();i++){int x=q[i];int s[4]={x/(N*N*N),x/(N*N)%N,x/N%N,x%N};
    for(int k=0;k<4;k++)for(int d=-1;d<=1;d+=2){int t[4]={s[0],s[1],s[2],s[3]}; int dd=dist[x];
      while(canmove(p,t,k,d)){t[k]+=d;int y=id(t[0],t[1],t[2],t[3]); if(dist[y]<0){dist[y]=dd+1;q.push_back(y);} if(!push)break;} } }
  return q.size(); }
int deg(const P&p,int x){int s[4]={x/(N*N*N),x/(N*N)%N,x/N%N,x%N};int c=0;for(int k=0;k<4;k++)for(int d=-1;d<=1;d+=2)c+=canmove(p,s,k,d);return c;}
int lids(const P&p,int x){int s[4]={x/(N*N*N),x/(N*N)%N,x/N%N,x%N};int c=0;for(int k=0;k<4;k++){int a=0;for(int d=-1;d<=1;d+=2)a|=canmove(p,s,k,d);c+=a;}return c;}
R eval(const P&p){ R r; int g=id(N-1,N-1,N-1,N-1); r.reach=bfs(p,0,dist_,false); r.steps=dist_[g]; if(r.steps<0){r.score=-1e9;r.push=-1;return r;}
  static int dp[S]; bfs(p,0,dp,true); r.push=dp[g]; bfs(p,g,distg,false);
  r.dec=0;r.deg3=0; for(int x=0;x<S;x++) if(dist_[x]>=0&&dist_[x]+distg[x]==r.steps){ } 
  // walk a shortest path
  int x=0; while(x!=g){ int dg=deg(p,x); if(dg>=3||(x==0&&dg>=2))r.dec++; int s[4]={x/(N*N*N),x/(N*N)%N,x/N%N,x%N}; int nx=-1; for(int k=0;k<4&&nx<0;k++)for(int d=-1;d<=1&&nx<0;d+=2) if(canmove(p,s,k,d)){int t[4]={s[0],s[1],s[2],s[3]};t[k]+=d;int y=id(t[0],t[1],t[2],t[3]);if(distg[y]==distg[x]-1)nx=y;} x=nx;}
  int far=0; for(int x=0;x<S;x++) if(dist_[x]>=0) far=max(far,distg[x]);
  r.dead=far; return r; }
void freeCol(P&p){ // outer fully open: inner free
  for(int m=0;m<4;m++){ for(int a=0;a<N-1;a++) p.m[m].A|=1u<<(a*N+N-1); } }
int main(int c,char**v){ SYM=atoi(v[1]); int secs=atoi(v[2]); int seed=atoi(v[3]); double wd=atof(v[4]); RNG g(seed); auto t0=chrono::steady_clock::now();
  double best=-1e18; P bp; long it=0;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
    P p; for(auto&m:p.m){m.A=0xFFFF;m.B=0xFFFF;} double cur=-1e18; double T=3; 
    for(int i=0;i<12000;i++){ it++; T=3*pow(.02,i/12000.); P q=p; int n=1+g()%2; while(n--){int m=g()%4;unsigned b=1u<<(g()%16); if(g()&1)q.m[m].A^=b; else q.m[m].B^=b;} sym(q); freeCol(q);
      R r=eval(q); double s=r.steps<0?-1e9: r.push+0.25*r.steps+wd*r.dec; if(s>=cur||exp((s-cur)/T)*4294967296.0>g()){p=q;cur=s;} 
      if(s>best){best=s;bp=q; printf("%.1f push %d steps %d reach %d dec %d far %d |",s,r.push,r.steps,r.reach,r.dec,r.dead); for(auto&m:q.m)printf(" %04x %04x",m.A,m.B); puts("");fflush(stdout);} } }
  printf("its %ld\n",it); }
