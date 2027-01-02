// Moonstone. Searches all 4,096 lobe patterns on six caps. Run: moonstone_census cube
// Full census of polyhedral "cap" puzzles: every cap is a dial with lobes(1)/bites(0) at its contacts. Legal when no contact has two lobes.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
#include <map>
#include <set>
#include <cstring>
using namespace std;
int n,S; struct E{int a,pa,b,pb;}; vector<E> ed; vector<int> pw; int tot;
static int rotl(int p,int k){ k=((k%S)+S)%S; return ((p<<k)|(p>>(S-k)))&((1<<S)-1);} // lobes after k clockwise steps: sector s -> s+k
int main(int argc,char**argv){ string g=argv[1]; vector<vector<int>> nb; if(g=="cube"){ n=6;S=4; nb={{2,4,3,5},{2,5,3,4},{4,0,5,1},{4,1,5,0},{0,2,1,3},{0,3,1,2}}; } else if(g=="tetra"){ n=4;S=3; nb={{1,2,3},{0,3,2},{0,1,3},{0,2,1}}; } else if(g=="octa"){ n=8;S=3; // caps at (+-,+-,+-) bits; neighbours flip one bit; order depends on parity
    nb.resize(8); for(int i=0;i<8;i++){ int par=__builtin_popcount(i)&1; if(!par) nb[i]={i^1,i^2,i^4}; else nb[i]={i^1,i^4,i^2}; } }
  for(int a=0;a<n;a++)for(int i=0;i<S;i++){int b=nb[a][i]; if(b>a){int j=0;while(nb[b][j]!=a)j++; ed.push_back({a,i,b,j});}}
  pw.assign(n,1); tot=1; for(int i=0;i<n;i++){pw[i]=tot;tot*=S;}
  vector<int> types; for(int p=1;p<(1<<S)-1;p++){ int m=p; for(int k=1;k<S;k++) m=min(m,rotl(p,k)); if(m==p) types.push_back(p);} printf("%s caps %d contacts %zu types %zu raw %d\n",g.c_str(),n,ed.size(),types.size(),tot);
  int T=types.size(); long long all=1; for(int i=0;i<n;i++) all*=T; vector<char> leg(tot); vector<int> comp(tot),d(tot); struct B{int dia,sz,holes;vector<int> t;int s,e;double deg;int choice;}; vector<B> best; map<int,pair<int,int>> byholes; map<int,int> hist; set<vector<int>> seen; long long puzzles=0;
  for(long long z=0;z<all;z++){ vector<int> t(n); long long y=z; int lob=0; for(int i=0;i<n;i++){ t[i]=types[y%T]; y/=T; lob+=__builtin_popcount(t[i]); } int holes=(int)ed.size()-lob; if(holes<1) continue; 
    for(int u=0;u<tot;u++){ bool ok=true; int p[12]; for(int i=0;i<n;i++) p[i]=rotl(t[i],u/pw[i]%S); for(auto&e:ed) if((p[e.a]>>e.pa&1)&&(p[e.b]>>e.pb&1)){ok=false;break;} leg[u]=ok; }
    fill(comp.begin(),comp.end(),-1); int nc=0; vector<int> q; for(int u=0;u<tot;u++) if(leg[u]&&comp[u]<0){ q.clear(); q.push_back(u); comp[u]=nc; for(size_t i=0;i<q.size();i++){ int v=q[i]; for(int a=0;a<n;a++){ int k=v/pw[a]%S; for(int s=1;s<S;s+=S-2){ int w=v+((k+s)%S-k)*pw[a]; if(leg[w]&&comp[w]<0){comp[w]=nc;q.push_back(w);} } } } nc++; if(q.size()<12) continue; puzzles++;
        // diameter by double sweep then exact if promising
        auto bfs=[&](int s,int&far){ for(int v:q) d[v]=-1; vector<int> r{s}; d[s]=0; for(size_t i=0;i<r.size();i++){int v=r[i]; for(int a=0;a<n;a++){int k=v/pw[a]%S; for(int st=1;st<S;st+=S-2){int w=v+((k+st)%S-k)*pw[a]; if(leg[w]&&d[w]<0){d[w]=d[v]+1;r.push_back(w);}}}} far=r.back(); return d[far]; };
        int f1,f2; bfs(q[0],f1); int D=bfs(f1,f2); if(q.size()<=900){ for(int v:q){int f; int e=bfs(v,f); if(e>D){D=e;f1=v;f2=f;} } } double deg=0; for(int v:q) for(int a=0;a<n;a++){int k=v/pw[a]%S; for(int st=1;st<S;st+=S-2){int w=v+((k+st)%S-k)*pw[a]; if(leg[w])deg++;}} hist[D]++; auto&bh=byholes[holes]; if(D>bh.first) bh={D,(int)q.size()}; best.push_back({D,(int)q.size(),holes,t,f1,f2,deg/q.size(),0}); } }
  sort(best.begin(),best.end(),[](const B&a,const B&b){return a.dia>b.dia||(a.dia==b.dia&&a.sz<b.sz);}); printf("components with >=12 states: %lld\n",puzzles); printf("deepest by number of holes:"); for(auto&p:byholes) printf("  %d holes -> %d (in %d states)",p.first,p.second.first,p.second.second); printf("\n"); printf("depth histogram:"); for(auto&p:hist) printf(" %d:%d",p.first,p.second); printf("\n"); int shown=0; int lastD=-1; for(auto&b:best){ if(shown>=14) break; if(b.dia==lastD && shown%3) {} printf("  deepest %d states %d holes %d deg %.2f types",b.dia,b.sz,b.holes,b.deg); for(int x:b.t){printf(" ");for(int s=0;s<S;s++)printf("%d",x>>s&1);} printf(" start %d end %d\n",b.s,b.e); shown++; } }
