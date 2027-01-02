// Clean Break. Depth of every set of slice widths. Run: clean_break_census 12 8 8 8  (units round, fewest slices, most slices, widest slice)
// One ring of k wedges with unequal widths (units), N units around. A half turn of one half is legal only if a
// straight cut exists (two boundaries N/2 apart). States modulo sliding the ring and turning the whole object over.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <map>
#include <cstring>
using namespace std;
typedef unsigned char u8; typedef uint32_t u32;
static int fact[12];
struct St{ int k; int id[12]; int fl[12]; };
static u32 enc(const St&s){ // canonical: piece0 first unflipped
  int k=s.k; int p0=0; for(int i=0;i<k;i++) if(s.id[i]==0) p0=i;
  int id[12],fl[12];
  if(!s.fl[p0]){ for(int i=0;i<k;i++){int j=(p0+i)%k; id[i]=s.id[j]; fl[i]=s.fl[j];} }
  else { for(int i=0;i<k;i++){int j=(p0-i+k)%k; id[i]=s.id[j]; fl[i]=!s.fl[j];} }
  // lehmer of id[1..k-1]
  u32 r=0; for(int i=1;i<k;i++){ int c=0; for(int j=i+1;j<k;j++) if(id[j]<id[i]) c++; r+=c*fact[k-1-i]; }
  u32 f=0; for(int i=1;i<k;i++) f=f*2+fl[i];
  return (r<<(k-1))|f;
}
static void dec(u32 c,int k,St&s){ s.k=k; u32 f=c&((1u<<(k-1))-1); u32 r=c>>(k-1); s.id[0]=0; s.fl[0]=0; vector<int> av; for(int i=1;i<k;i++) av.push_back(i);
  for(int i=1;i<k;i++){ int q=r/fact[k-1-i]; r%=fact[k-1-i]; s.id[i]=av[q]; av.erase(av.begin()+q);} 
  for(int i=k-1;i>=1;i--){ s.fl[i]=f&1; f>>=1; } }
static int moves(const St&s,const int*sz,int N,St*out){ int k=s.k; int pos[13]; pos[0]=0; for(int i=0;i<k;i++) pos[i+1]=pos[i]+sz[s.id[i]]; int n=0;
  for(int i=0;i<k;i++){ if(pos[i]>=N/2) break; for(int j=i+1;j<k;j++) if(pos[j]-pos[i]==N/2){ St t=s; int a=i,b=j-1; for(int q=0;q<=b-a;q++){ t.id[a+q]=s.id[b-q]; t.fl[a+q]=!s.fl[b-q]; } out[n++]=t; } }
  return n; }
struct Res{ u32 states; int ecc; double mean; double br; u32 far; vector<u32> layers; };
static Res bfs(const vector<int>&sz,int N){ int k=sz.size(); u32 tot=(u32)fact[k-1]<<(k-1); static vector<signed char> d; d.assign(tot,-1); St s; s.k=k; for(int i=0;i<k;i++){s.id[i]=i;s.fl[i]=0;} vector<u32> cur{enc(s)},nx; d[cur[0]]=0; Res r; r.states=1; r.ecc=0; r.mean=0; r.br=0; r.far=cur[0]; r.layers.push_back(1); int lev=0; St o[12]; while(cur.size()){ nx.clear(); for(u32 c:cur){ dec(c,k,s); int n=moves(s,sz.data(),N,o); r.br+=n; for(int i=0;i<n;i++){ u32 e=enc(o[i]); if(d[e]<0){ d[e]=lev+1; nx.push_back(e);} } } lev++; if(nx.size()){ r.states+=nx.size(); r.ecc=lev; r.mean+=(double)lev*nx.size(); r.layers.push_back(nx.size()); r.far=nx[0]; } swap(cur,nx);} r.mean/=r.states; r.br/=r.states; return r; }
int main(int argc,char**argv){ fact[0]=1; for(int i=1;i<12;i++) fact[i]=fact[i-1]*i; int N=atoi(argv[1]); int kmin=atoi(argv[2]),kmax=atoi(argv[3]); int mx=atoi(argv[4]);
  // enumerate compositions up to dihedral
  for(int k=kmin;k<=kmax;k++){ vector<int> c(k,1); vector<vector<int>> L; 
    // recursive
    vector<int> cur; struct R{ static void go(int k,int left,int mx,vector<int>&cur,vector<vector<int>>&L){ if((int)cur.size()==k){ if(left==0){ // canonical check
          int n=k; vector<int> best=cur; for(int r=0;r<n;r++) for(int d=0;d<2;d++){ vector<int> t(n); for(int i=0;i<n;i++) t[i]= d? cur[(r-i+2*n)%n]:cur[(r+i)%n]; if(t<best) return; } L.push_back(cur);} return; } for(int v=1;v<=mx&&v<=left;v++){ cur.push_back(v); go(k,left-v,mx,cur,L); cur.pop_back(); } } };
    R::go(k,N,mx,cur,L);
    printf("N=%d k=%d partitions=%zu\n",N,k,L.size());
    vector<pair<int,string>> out; int dead=0; for(auto&v:L){ Res r=bfs(v,N); if(r.states<20){dead++; continue;} char b[400]; string a; for(int x:v) a+=to_string(x)+" "; snprintf(b,400,"  sizes %-20s states %8u  deepest %3d  mean %.1f  clean cuts/state %.2f  farthest layer %u",a.c_str(),r.states,r.ecc,r.mean,r.br,r.layers.back()); out.push_back({r.ecc,b}); }
    sort(out.begin(),out.end()); printf("  too small/locked: %d\n",dead); size_t n=out.size(); for(size_t i=0;i<n;i++) if(n<=14|| i<4 || i>=n-6 || i%(n/5)==0) printf("%s\n",out[i].second.c_str()); fflush(stdout); }
}
