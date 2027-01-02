// claws (bars along meridians, P+1 stops) crossing rings; arcs in rings
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8; typedef unsigned u32;
int N=15,C=5,K=2,P=2,A; 
struct D{ int bits[8]; vector<int> len,ring; };
static vector<u8> dist; static vector<u32> q;
mt19937 rng;
struct Ev{int best; u32 st; long states; long goals;};
int pw3[9]; 
Ev eval(const D&d,int wall=-1,int wallring=-1,u32 single=~0u,long*reach=nullptr){ // wall: fixed stop at column in ring
  A=d.len.size(); int step=N/C; int S=P+1; long T=1; for(int i=0;i<A;i++)T*=N; long M=1; for(int i=0;i<C;i++)M*=S; long tot=T*M;
  dist.assign(tot,255); q.clear(); q.reserve(1<<20);
  vector<long> pa(A),pc(C); {long m=1; for(int i=0;i<A;i++){pa[i]=m;m*=N;} for(int i=0;i<C;i++){pc[i]=m;m*=S;}}
  vector<u32> am(A*N); for(int a=0;a<A;a++)for(int s=0;s<N;s++){u32 m=0;for(int j=0;j<d.len[a];j++)m|=1u<<((s+j)%N);am[a*N+s]=m;}
  vector<u32> solid((C)*(S)); // per claw pos: bitmask rings solid
  for(int i=0;i<C;i++)for(int p=0;p<S;p++){u32 m=0;for(int k=0;k<K;k++)if(d.bits[i]>>(k+p)&1)m|=1u<<k;solid[i*S+p]=m;}
  auto legal=[&](long x,vector<int>&s,vector<int>&p)->bool{ for(int i=0;i<A;i++){s[i]=x%N;x/=N;} for(int i=0;i<C;i++){p[i]=x%S;x/=S;}
    vector<u32> occ(K,0); if(wall>=0)occ[wallring]|=1u<<wall; for(int i=0;i<A;i++){u32 m=am[i*N+s[i]]; if(occ[d.ring[i]]&m)return false; occ[d.ring[i]]|=m;}
    for(int i=0;i<C;i++)for(int k=0;k<K;k++)if((solid[i*S+p[i]]>>k&1)&&(occ[k]>>(i*step)&1))return false; return true;};
  vector<int>s(A),p(C); Ev e{-1,0,0,0};
  if(single!=~0u){ if(!legal(single,s,p)){return e;} dist[single]=0;q.push_back(single);} else
  for(long x=(M-1)*T;x<tot;x++)if(legal(x,s,p)){dist[x]=0;q.push_back(x);e.goals++;}
  u32 occ[4];
  for(size_t h=0;h<q.size();h++){ long x=q[h]; int dd=dist[x]; long y=x; for(int i=0;i<A;i++){s[i]=y%N;y/=N;} for(int i=0;i<C;i++){p[i]=y%S;y/=S;}
    bool closed=true; for(int i=0;i<C;i++)if(p[i])closed=false; 
    if(single==~0u){ if(closed&&dd>e.best){e.best=dd;e.st=x;} }
    else {bool op=true; for(int i=0;i<C;i++)if(p[i]!=P)op=false; if(op&&e.best<0){e.best=dd;e.st=x;}}
    for(int k=0;k<K;k++)occ[k]=0; if(wall>=0)occ[wallring]|=1u<<wall; for(int i=0;i<A;i++)occ[d.ring[i]]|=am[i*N+s[i]];
    if(dd>=250)break;
    for(int i=0;i<C;i++){ u32 cov=0; for(int k=0;k<K;k++)if(occ[k]>>(i*step)&1)cov|=1u<<k; 
      for(int dir=-1;dir<=1;dir+=2){int pp=p[i];while(1){int np=pp+dir;if(np<0||np>P||(solid[i*S+np]&cov))break; pp=np; long z=x+(pp-p[i])*pc[i]; if(dist[z]==255){dist[z]=dd+1;q.push_back(z);}}}}
    for(int i=0;i<A;i++){ int k=d.ring[i]; u32 o=occ[k]&~am[i*N+s[i]]; for(int c=0;c<C;c++)if(solid[c*S+p[c]]>>k&1)o|=1u<<(c*step);
      for(int dir=-1;dir<=1;dir+=2){int ss=s[i];for(int t=1;t<N;t++){ss=(ss+dir+N)%N; if(am[i*N+ss]&o)break; long z=x+(long)(ss-s[i])*pa[i]; if(dist[z]==255){dist[z]=dd+1;q.push_back(z);}}}}
  }
  e.states=q.size(); return e; }
string show(const D&d,Ev e){ string r="best "+to_string(e.best)+" states "+to_string(e.states)+" bits"; for(int i=0;i<C;i++){r+=" ";for(int b=0;b<K+P;b++)r+=char('0'+(d.bits[i]>>b&1));} r+=" arcs"; for(size_t i=0;i<d.len.size();i++)r+=" r"+to_string(d.ring[i])+"L"+to_string(d.len[i]); long x=e.st; r+=" at"; for(size_t i=0;i<d.len.size();i++){r+=" "+to_string(x%N);x/=N;} return r;}
int main(int c,char**v){ // N C K P secs seed arcs-per-ring...
  N=atoi(v[1]);C=atoi(v[2]);K=atoi(v[3]);P=atoi(v[4]);double secs=atof(v[5]);rng.seed(atoi(v[6])); vector<int> per; for(int i=7;i<c;i++)per.push_back(atoi(v[i]));
  auto rnd=[&](int n){return (int)(rng()%n);}; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  auto ok=[&](const D&d){vector<int> t(K,0);for(size_t i=0;i<d.len.size();i++)t[d.ring[i]]+=d.len[i];for(int k=0;k<K;k++)if(t[k]>N-1)return false;return true;};
  int evals=0; set<string> seen; int top=0;
  while(el()<secs){ D d; do{d.len.clear();d.ring.clear();for(int k=0;k<K;k++)for(int j=0;j<per[k];j++){d.ring.push_back(k);d.len.push_back(2+rnd(5));}}while(!ok(d)); for(int i=0;i<C;i++)d.bits[i]=rnd(1<<(K+P));
    Ev e=eval(d);evals++; int stuck=0; while(el()<secs&&stuck<40){ D f=d; int m=rnd(3); if(m<2)f.bits[rnd(C)]^=1<<rnd(K+P); else {int j=rnd(f.len.size());f.len[j]=max(2,f.len[j]+(rnd(2)?1:-1));} if(rnd(3)==0)f.bits[rnd(C)]=rnd(1<<(K+P)); if(!ok(f))continue; Ev g=eval(f);evals++; if(g.best>=e.best){ if(g.best>e.best)stuck=0; else stuck++; d=f;e=g; if(e.best>top){top=e.best;} } else stuck++; }
    string r=show(d,e); if(e.best>=8&&seen.insert(r).second)puts(r.c_str()),fflush(stdout);} printf("evals %d top %d\n",evals,top);}
