// abstract rule: K turning pieces, n stations. bit = rim, 0 = bite. A contact may hold at most one rim. Optional fixed stop per piece.
#include <bits/stdc++.h>
using namespace std; mt19937 rg; int ri(int n){return rg()%n;}
int K,n; vector<array<int,4>> E; // i, station of contact on i, j, station on j
struct D{ vector<unsigned> rim; vector<unsigned> stop; }; // stop: forbidden stations
vector<vector<int>> mood; // K stations each
int S; vector<int> pw;
int solve(const D&d,int a,int b,int*comp,vector<array<int,3>>*route=0){ // turns: one piece any distance
  static vector<short> dist; static vector<int> par; dist.assign(S,-1); if(route)par.assign(S,-1);
  auto at=[&](int i,int p,int st){ // rim of piece i, turned by p stations counterclockwise, seen at fixed station st
     return d.rim[i]>>(((st-p)%n+n)%n)&1;};
  vector<int> p(K); auto legal=[&](int s){for(int i=0;i<K;i++){p[i]=s/pw[i]%n;if(d.stop[i]>>p[i]&1)return false;} for(auto&e:E)if(at(e[0],p[e[0]],e[1])&&at(e[2],p[e[2]],e[3]))return false;return true;};
  auto code=[&](int m){int s=0;for(int i=0;i<K;i++)s+=mood[m][i]*pw[i];return s;}; int s0=code(a),s1=code(b); if(!legal(s0)||!legal(s1))return -2;
  static vector<signed char> lg; lg.assign(S,-1); auto L=[&](int s){if(lg[s]<0)lg[s]=legal(s);return lg[s];};
  vector<int> q{s0};dist[s0]=0; for(size_t h=0;h<q.size();h++){int s=q[h];for(int i=0;i<K;i++){int pi=s/pw[i]%n;for(int e=-1;e<=1;e+=2){int t=s,c=pi;for(int k=1;k<n;k++){c=(c+e+n)%n;t=s+(c-pi)*pw[i];if(!L(t))break;if(dist[t]<0){dist[t]=dist[s]+1;if(route)par[t]=s;q.push_back(t);}}}}}
  if(comp)*comp=q.size(); if(route&&dist[s1]>=0){for(int s=s1;s!=s0;s=par[s]){int t=par[s];for(int i=0;i<K;i++)if(s/pw[i]%n!=t/pw[i]%n)route->push_back({i,t/pw[i]%n,s/pw[i]%n});}reverse(route->begin(),route->end());}
  return dist[s1];}
int main(int c,char**v){ int topo=atoi(v[1]);rg.seed(atoi(v[2]));long T=atol(v[3]); int maxb=atoi(v[4]); int useStop=atoi(v[5]);
  // pieces: 0 L eye,1 R eye,2 mouth,3.. extras. station 0 = right, counterclockwise. rim pattern at rest: hollow pointing down (station 3n/4)
  n=12; auto A=[&](int deg){return ((deg/30)%n+n)%n;};
  if(topo==1){K=3;E={{0,A(0),1,A(180)},{0,A(-60),2,A(120)},{1,A(240),2,A(60)}};}
  if(topo==2){K=5;E={{0,A(0),1,A(180)},{0,A(-60),2,A(120)},{1,A(240),2,A(60)},{0,A(120),3,A(-60)},{1,A(60),4,A(240)}};}
  if(topo==3){K=4;E={{0,A(-60),2,A(120)},{1,A(240),2,A(60)},{0,A(0),3,A(180)},{1,A(180),3,A(0)},{3,A(270),2,A(90)}};}
  if(topo==4){K=5;E={{0,A(0),1,A(180)},{0,A(-60),2,A(120)},{1,A(240),2,A(60)},{0,A(120),3,A(-60)},{1,A(60),4,A(240)},{3,A(0),4,A(180)}};}
  if(topo==5){K=3;E={{0,A(-60),2,A(120)},{1,A(240),2,A(60)}};}
  pw.assign(K,1);for(int i=1;i<K;i++)pw[i]=pw[i-1]*n;S=pw[K-1]*n;
  // moods: sad (30,-30,frown), happy (0,0,smile), asleep(180,180,smile)
  mood={{1,11,0},{0,0,6},{6,6,6}}; for(auto&m:mood)while((int)m.size()<K)m.push_back(0); if(K==5){mood[0][3]=1;mood[0][4]=11;}
  unsigned all=(1u<<n)-1; unsigned hollow=0;for(int k:{8,9,10})hollow|=1u<<k; // three stations round "down"
  double best=-1; D B; long t0=time(0); long it=0; D cur; double cs=-1; 
  auto rnd=[&](){D d;for(int i=0;i<K;i++){unsigned r=all&~hollow;int b=ri(maxb+1);while(b--)r&=~(1u<<ri(n)); d.rim.push_back(r); unsigned s=0;if(useStop&&ri(2)){s|=1u<<ri(n);} d.stop.push_back(s);}return d;};
  auto sc=[&](const D&d){int a=solve(d,0,1,0);if(a<0)return -1.;int b=solve(d,1,2,0);if(b<0)return -.5;int e=solve(d,2,0,0);if(e<0)return -.5;int bits=0;for(auto r:d.rim)bits+=n-3-__builtin_popcount(r);return min(a,min(b,e))+.3*(a+b+e)-.3*bits;};
  while(time(0)-t0<T){ D d; if(cs<0||ri(20)==0&&cs<best*.6)d=rnd(); else {d=cur;int i=ri(K);D r=rnd();if(useStop&&ri(3)==0)d.stop[i]=r.stop[i];else if(ri(2))d.rim[i]=r.rim[i];else{unsigned x=1u<<ri(n);if(!(hollow&x))d.rim[i]^=x;}}
     double s=sc(d);it++; if(s>=cs||ri(200)==0){cur=d;cs=s;} if(s>best){best=s;B=d;} if(it%20000==0)cs=-1; }
  int cp;printf("topo %d it %ld score %.1f sh %d ha %d as %d comp",topo,it,best,solve(B,0,1,&cp),solve(B,1,2,0),solve(B,2,0,0));printf(" %d\n",cp);
  for(int i=0;i<K;i++){printf("  piece %d rim ",i);for(int k=0;k<n;k++)printf("%d",B.rim[i]>>k&1);printf(" stop ");for(int k=0;k<n;k++)if(B.stop[i]>>k&1)printf("%d ",k);printf("\n");}
  vector<array<int,3>> R; solve(B,0,1,0,&R);for(auto&r:R)printf("%d:%d>%d ",r[0],r[1],r[2]);puts("");
}
