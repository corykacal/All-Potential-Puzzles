// R8 check 6. Flood fill of JOINT poses on a lattice (sliders 1/16, handle 1/8, transverse position {centre..lower edge} 1/32*k).
// Reads the tables written by r8_brute.py. No label, no convexity, no canonical pose is used after the start pose.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
#include <set>
#include <algorithm>
#include <string>
using namespace std; typedef uint64_t u64; typedef long long ll;
struct Con{int u,v;int b;}; struct Wal{int v;int thick;int lean;int isx;};
struct Sys{vector<Con> c; vector<Wal> w;};
int N,G,NR; vector<int> rhoval; vector<Sys> node; vector<Sys> right0,left0; // node[g]; right0[g]: interval (g,g+1) at g+0 ; left0[g]: interval (g-1,g) at g-0
int edge; // 1: walls absent at the lower groove edge (literal drawing)
const int STEP=32;
static Sys rd(FILE*f){Sys s;int nc,nw; if(fscanf(f,"%d %d",&nc,&nw)!=2)exit(1); s.c.resize(nc);s.w.resize(nw);
 for(auto&x:s.c) if(fscanf(f,"%d %d %d",&x.u,&x.v,&x.b)!=3)exit(1); for(auto&x:s.w) if(fscanf(f,"%d %d %d %d",&x.v,&x.thick,&x.lean,&x.isx)!=4)exit(1); return s;}
inline bool ok(const Sys&s,const int*v,int r){ for(auto&c:s.c) if(v[c.u]-v[c.v]>c.b) return false;
 int rho=rhoval[r]; for(auto&w:s.w){ if(edge && w.lean && rho==32) continue; int lean=w.lean?rho:0; int p=w.thick-(w.isx?lean:0), m=w.thick-(w.isx?0:lean); int x=v[w.v]; if(x<p && x>-m) return false;} return true;}
struct HS{vector<u64> t; u64 mask; size_t n=0; HS(int lg){t.assign(1ull<<lg,~0ull);mask=(1ull<<lg)-1;}
 static u64 h(u64 x){x^=x>>31;x*=0x7fb5d329728ea185ull;x^=x>>27;x*=0x81dadef4bc2dd44dull;x^=x>>33;return x;}
 bool add(u64 k){ if(n*10>t.size()*8){vector<u64> o;o.swap(t);t.assign(o.size()*2,~0ull);mask=t.size()-1;n=0;for(u64 q:o)if(q!=~0ull)add(q);} u64 i=h(k)&mask;while(t[i]!=~0ull){if(t[i]==k)return false;i=(i+1)&mask;}t[i]=k;n++;return true;}
 bool has(u64 k)const{u64 i=h(k)&mask;while(t[i]!=~0ull){if(t[i]==k)return true;i=(i+1)&mask;}return false;}};
inline u64 enc(int g,int r,const int*v){u64 k=g; k=k*4+r; for(int i=1;i<=N;i++) k=(k<<6)|(u64)(v[i]/STEP+24); return k;}
inline void dec(u64 k,int&g,int&r,int*v){ v[0]=0; for(int i=N;i>=1;i--){v[i]=((int)(k&63)-24)*STEP;k>>=6;} r=k&3; g=(int)(k>>2);}
int main(int a,char**b){ FILE*f=fopen(b[1],"r"); edge=atoi(b[2]); int starts; if(fscanf(f,"%d %d %d %d",&N,&G,&NR,&starts)!=4) return 1; rhoval.resize(NR); for(int&x:rhoval) if(fscanf(f,"%d",&x)!=1) return 1;
 node.resize(G+1);right0.resize(G+1);left0.resize(G+1); for(int g=0;g<=G;g++) node[g]=rd(f); for(int g=0;g<G;g++) right0[g]=rd(f); for(int g=1;g<=G;g++) left0[g]=rd(f);
 for(int q=0;q<starts;q++){ int g0; vector<int> v0(N+1,0); if(fscanf(f,"%d",&g0)!=1) return 1; for(int i=1;i<=N;i++) if(fscanf(f,"%d",&v0[i])!=1) return 1;
  HS S(20); vector<u64> st; int v[16],g,r; for(int i=0;i<=N;i++)v[i]=v0[i]; if(!ok(node[g0],v,0)){puts("start illegal");continue;} u64 k0=enc(g0,0,v);S.add(k0);st.push_back(k0);
  int gmin=g0,gmax=g0; map<int,ll> jamR,jamL; set<string> pat0,patG; vector<u64> all;
  while(!st.empty()){ u64 k=st.back();st.pop_back();all.push_back(k);dec(k,g,r,v); gmin=min(gmin,g);gmax=max(gmax,g);
   if(g==0||g==G){string s;for(int i=1;i<=N;i++)s+=v[i]>=8*STEP?'+':v[i]<=-8*STEP?'-':'0'; (g==0?pat0:patG).insert(s);}
   for(int i=1;i<=N;i++)for(int d=-STEP;d<=STEP;d+=2*STEP){v[i]+=d; if(ok(node[g],v,r)){u64 k2=enc(g,r,v);if(S.add(k2))st.push_back(k2);} v[i]-=d;}
   for(int d=-1;d<=1;d+=2){int r2=r+d; if(r2>=0&&r2<NR&&ok(node[g],v,r2)){u64 k2=enc(g,r2,v);if(S.add(k2))st.push_back(k2);} }
   if(g<G){ if(!ok(right0[g],v,r)) jamR[g]++; else if(ok(left0[g+1],v,r)){u64 k2=enc(g+1,r,v);if(S.add(k2))st.push_back(k2);} }
   if(g>0){ if(!ok(left0[g],v,r)) jamL[g]++; else if(ok(right0[g-1],v,r)){u64 k2=enc(g-1,r,v);if(S.add(k2))st.push_back(k2);} } }
  // fibre connectivity: flood each slice (fixed g) with the handle still
  HS T(20); map<int,int> comps; for(u64 k:all){ if(T.has(k))continue; dec(k,g,r,v); comps[g]++; vector<u64> s2{k};T.add(k); while(!s2.empty()){u64 x=s2.back();s2.pop_back();int g1,r1;dec(x,g1,r1,v);
     for(int i=1;i<=N;i++)for(int d=-STEP;d<=STEP;d+=2*STEP){v[i]+=d; if(ok(node[g1],v,r1)){u64 k2=enc(g1,r1,v);if(T.add(k2))s2.push_back(k2);} v[i]-=d;}
     for(int d=-1;d<=1;d+=2){int r2=r1+d; if(r2>=0&&r2<NR&&ok(node[g1],v,r2)){u64 k2=enc(g1,r2,v);if(T.add(k2))s2.push_back(k2);} } } }
  int mc=0; for(auto&c:comps) mc=max(mc,c.second);
  printf("start %d at %s end: poses %zu, handle range %.3f..%.3f, sign patterns at left end %zu {",q,g0==0?"left":"right",all.size(),gmin/8.0,gmax/8.0,pat0.size()); int c=0; for(auto&s:pat0) if(c++<3) printf("%s ",s.c_str()); printf("} right end %zu {",patG.size()); c=0; for(auto&s:patG) if(c++<3) printf("%s ",s.c_str()); printf("}, most pieces of a fixed-handle slice %d\n",mc);
  printf("   end-on faces, right:"); for(auto&j:jamR) if(j.first<G) printf(" %.3f(%lld)",j.first/8.0,j.second); printf("\n   end-on faces, left: "); for(auto&j:jamL) if(j.first>0) printf(" %.3f(%lld)",j.first/8.0,j.second); puts(""); }
}
