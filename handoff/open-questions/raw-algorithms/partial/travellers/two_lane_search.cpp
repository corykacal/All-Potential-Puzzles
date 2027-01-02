// Networks of k devices R_p (lane one p passes, then lane two p passes, in a cycle) plus t toggles.
// Lane ones and toggles assigned to graph A (places a=0,b=1,inner), lane twos to graph C (c=0,d=1,inner).
// Target: 2-toggle. Phase 0: a->b and d->c open, b->a and c->d shut. Phase 1: the reverse.
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8;
int K,Tn,P,NA; // toggles 0..Tn-1 : first ta in A, rest in C
struct Net{int k,t,ta; int eA[6][2],eC[6][2],eT[6][2]; int init; };
int base[8],sz[8],n; int total;
static inline int dig(int s,int i){return s/base[i]%sz[i];}
struct Lane{int dev,u,v,kind;}; vector<Lane> LA,LC;
int walkbuf[1<<20];
static bool can(const Lane&l,int z,bool f){ if(l.kind==2) return f? z==0 : z==1;
  if(l.kind==0) return f? z<P : (z>=1&&z<=P); return f? z>=P : (z>P||z==0);}
static int mv(const Lane&l,int s,bool f){int z=dig(s,l.dev),m=sz[l.dev];int w=(z+(f?1:m-1))%m;return s+(w-z)*base[l.dev];}
// returns visited states at place 'to' ; seen stamps
static vector<int> stampv; static int stampc=0;
static void reach(const vector<Lane>&L,int np,int from,int s,vector<int>&same,vector<int>&other,int to){
  same.clear();other.clear(); if((int)stampv.size()<np*total) stampv.assign(np*total,0),stampc=0; stampc++;
  static vector<int> q; q.clear(); q.push_back(from*total+s); stampv[from*total+s]=stampc;
  for(size_t h=0;h<q.size();h++){int x=q[h]/total,g=q[h]%total; if(x==from)same.push_back(g); if(x==to)other.push_back(g);
    for(auto&l:L){int z=dig(g,l.dev); if(l.u==x&&can(l,z,1)){int y=l.v*total+mv(l,g,1);if(stampv[y]!=stampc){stampv[y]=stampc;q.push_back(y);}}
      if(l.v==x&&can(l,z,0)){int y=l.u*total+mv(l,g,0);if(stampv[y]!=stampc){stampv[y]=stampc;q.push_back(y);}}}}}
static vector<signed char> phase; static vector<int> touched;
static bool test(int init,int nA,int nC){
  static vector<int> st,sm,ot; st.clear(); for(int x:touched)phase[x]=-1; touched.clear();
  auto put=[&](int s,int p){ if(phase[s]==-1){phase[s]=p;touched.push_back(s);st.push_back(s);return true;} return phase[s]==p;};
  put(init,0);
  while(!st.empty()){int s=st.back();st.pop_back();int p=phase[s];
    for(int w=0;w<4;w++){ bool A=w<2; int from=w&1,to=1-from; bool open = A? (from==0)==(p==0) : (from==1)==(p==0);
      reach(A?LA:LC,A?nA:nC,from,s,sm,ot,to); if(ot.empty()==open) return false;
      for(int g:sm) if(!put(g,p)) return false; for(int g:ot) if(!put(g,1-p)) return false; } }
  return true;}
int main(int c,char**v){K=atoi(v[1]);Tn=atoi(v[2]);P=atoi(v[3]);int inA=atoi(v[4]),inC=atoi(v[5]);long lim=c>6?atol(v[6]):0;unsigned seed=c>7?atoi(v[7]):1;
  n=K+Tn;total=1;for(int i=0;i<n;i++){base[i]=total;sz[i]=i<K?2*P:2;total*=sz[i];} phase.assign(total,-1);
  int nA=2+inA,nC=2+inC; vector<pair<int,int>> pa,pc; for(int i=0;i<nA;i++)for(int j=0;j<nA;j++)if(i!=j)pa.push_back({i,j}); for(int i=0;i<nC;i++)for(int j=0;j<nC;j++)if(i!=j)pc.push_back({i,j});
  long cnt=0,found=0; 
  for(int ta=0;ta<=Tn;ta++){ // ta toggles in A
    vector<int> dims; for(int i=0;i<K;i++)dims.push_back(pa.size()); for(int i=0;i<K;i++)dims.push_back(pc.size()); for(int i=0;i<Tn;i++)dims.push_back(i<ta?pa.size():pc.size());
    double tot=1;for(int d:dims)tot*=d; vector<int> ix(dims.size(),0); mt19937_64 rng(seed); long it=0; fprintf(stderr,"ta %d graphs %.3g\n",ta,tot);
    while(true){ if(lim){ if(it++>=lim)break; for(size_t i=0;i<dims.size();i++)ix[i]=rng()%dims[i]; }
      bool ok=true; if(!lim) for(int i=0;i+1<K;i++) if(ix[i]>ix[i+1]) {ok=false;break;} // device order
      if(ok){ LA.clear();LC.clear(); int du=0,dd=0,eu=0,ed=0; for(int i=0;i<K;i++){LA.push_back({i,pa[ix[i]].first,pa[ix[i]].second,0});LC.push_back({i,pc[ix[K+i]].first,pc[ix[K+i]].second,1});}
        for(int i=0;i<Tn;i++){auto&q=i<ta?pa[ix[2*K+i]]:pc[ix[2*K+i]];(i<ta?LA:LC).push_back({K+i,q.first,q.second,2});}
        for(auto&l:LA){du|=(l.u==0||l.v==0);dd|=(l.u==1||l.v==1);}for(auto&l:LC){eu|=(l.u==0||l.v==0);ed|=(l.u==1||l.v==1);}
        // inner places need degree two
        static int deg[8]; for(int pass=0;pass<2&&ok;pass++){fill(deg,deg+8,0);for(auto&l:(pass?LC:LA))deg[l.u]++,deg[l.v]++;for(int i=2;i<(pass?nC:nA);i++)if(deg[i]==1)ok=false;}
        if(ok&&du&&dd&&eu&&ed) for(int s=0;s<total;s++){cnt++; if(test(s,nA,nC)){ if(found++<5){printf("FOUND p=%d state",P);for(int i=0;i<n;i++)printf(" %d",dig(s,i));printf(" A:");for(auto&l:LA)printf(" (%d:%d>%d k%d)",l.dev,l.u,l.v,l.kind);printf(" C:");for(auto&l:LC)printf(" (%d:%d>%d k%d)",l.dev,l.u,l.v,l.kind);puts("");fflush(stdout);} }}}
      if(!lim){int i=0;while(i<(int)dims.size()&&++ix[i]==dims[i])ix[i++]=0; if(i==(int)dims.size())break;} } }
  printf("K=%d T=%d p=%d inner %d %d tested %ld found %ld\n",K,Tn,P,inA,inC,cnt,found);}
