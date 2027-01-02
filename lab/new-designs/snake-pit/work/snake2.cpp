// snakes on a honeycomb graph. args: shape seed iters nstones lengths...
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef pair<int,int> P;
struct G{int n; vector<vector<int>> adj; vector<P> E; vector<vector<int>> hexv; vector<array<double,2>> pos;};
G build(const vector<P>&hx){ G g; map<pair<long,long>,int> id; map<P,int> em;
 for(auto&h:hx){ double cx=sqrt(3.)*(h.first+h.second/2.), cy=1.5*h.second; vector<int> vs;
  for(int k=0;k<6;k++){ double a=M_PI/180*(60*k+30); double x=cx+cos(a),y=cy+sin(a); auto key=make_pair(lround(x*100),lround(y*100));
   int f=-1; for(auto&q:id) if(labs(q.first.first-key.first)<4&&labs(q.first.second-key.second)<4) f=q.second;
   if(f<0){f=id.size(); id[key]=f; g.pos.push_back({x,y});} vs.push_back(f);}
  g.hexv.push_back(vs); for(int k=0;k<6;k++){int a=vs[k],b=vs[(k+1)%6]; if(a>b)swap(a,b); if(!em.count({a,b})){em[{a,b}]=g.E.size(); g.E.push_back({a,b});}}}
 g.n=id.size(); return g;}
set<array<int,3>> TR; bool tri(int a,int b,int c){return TR.count({a,b,c});}
struct Paths{ vector<vector<int>> p; vector<U> m; vector<vector<int>> A,B; };
Paths paths(const vector<vector<int>>&adj,int L){ Paths r; map<vector<int>,int> id; int n=adj.size(); vector<int> cur;
 function<void()> rec=[&]{ if((int)cur.size()==L){ if(cur.front()<cur.back()||L==1){id[cur]=r.p.size(); r.p.push_back(cur);} return;}
  for(int w:adj[cur.back()]) if(find(cur.begin(),cur.end(),w)==cur.end()&&(cur.size()<2||tri(cur[cur.size()-2],cur.back(),w))){cur.push_back(w);rec();cur.pop_back();}};
 for(int v=0;v<n;v++){cur={v};rec();}
 r.A.resize(r.p.size());r.B.resize(r.p.size());
 auto look=[&](vector<int> q){ if(q.front()>q.back()) reverse(q.begin(),q.end()); auto it=id.find(q); return it==id.end()?-1:it->second;};
 for(size_t i=0;i<r.p.size();i++){U m=0; for(int v:r.p[i]) m|=1ull<<v; r.m.push_back(m); auto&p=r.p[i];
  for(int w:adj[p.back()]) { bool ok=true; for(size_t k=1;k<p.size();k++) if(p[k]==w) ok=false; if(w==p[0]&&L<6) ok=false; if(!ok)continue; if(w==p[p.size()-2]||!tri(p[p.size()-2],p.back(),w))continue; vector<int> q(p.begin()+1,p.end()); q.push_back(w); int j=look(q); if(j>=0) r.A[i].push_back(j);}
  for(int w:adj[p.front()]) { bool ok=true; for(size_t k=0;k+1<p.size();k++) if(p[k]==w) ok=false; if(w==p.back()&&L<6) ok=false; if(!ok)continue; if(w==p[1]||!tri(p[1],p[0],w))continue; vector<int> q={w}; q.insert(q.end(),p.begin(),p.end()-1); int j=look(q); if(j>=0) r.B[i].push_back(j);}
 } return r;}
struct Res{int depth=-1; size_t states=0,comp=0,goals=0; vector<int> start;};
// pulls from path i with leading end: must track which end leads; canonical order can flip. store directed moves
struct Sys{ vector<Paths> P; vector<size_t> mul; size_t tot; int k;
};
struct Dir{ vector<vector<int>> nx; }; // directed path index 2*i+o : o=0 lead is back, o=1 lead is front
Dir direct(const Paths&r){ Dir d; d.nx.resize(2*r.p.size()); 
 for(size_t i=0;i<r.p.size();i++){ for(int j:r.A[i]){ // new path = p[1..]+w ; lead is new vertex
    int lead; { vector<int> q(r.p[i].begin()+1,r.p[i].end()); // does r.p[j] start with q?
      bool same=equal(q.begin(),q.end(),r.p[j].begin()); lead= same?0:1; }
    d.nx[2*i].push_back(2*j+lead);} 
   for(int j:r.B[i]){ vector<int> q(r.p[i].begin(),r.p[i].end()-1); bool same=equal(q.begin(),q.end(),r.p[j].begin()+1); d.nx[2*i+1].push_back(2*j+(same?1:0)); }}
 return d;}
int K; vector<Paths> PP; vector<Dir> DD; vector<size_t> mul_; 
Res solve(const vector<vector<int>>&adj,const vector<int>&len,U goalmask,bool all=false,vector<signed char>*out=nullptr){ 
 K=len.size(); PP.clear();DD.clear(); for(int L:len){PP.push_back(paths(adj,L)); DD.push_back(direct(PP.back()));}
 mul_.assign(K+1,1); for(int i=0;i<K;i++) mul_[i+1]=mul_[i]*PP[i].p.size(); Res r; if(mul_[K]>600000000ull||mul_[K]==0) return r;
 vector<vector<char>> ring(K); for(int i=0;i<K;i++) for(auto&p:PP[i].p){char f=0; for(size_t k=0;k+1<p.size();k++) if((goalmask>>p[k]&1)&&(goalmask>>p[k+1]&1)) f=1; ring[i].push_back(f);}
 static vector<signed char> d; d.assign(mul_[K],-1); vector<size_t> q; 
 function<void(int,size_t,U)> rec=[&](int i,size_t c,U m){ if(i==K){ d[c]=0;q.push_back(c);return;} for(size_t j=0;j<PP[i].p.size();j++) if(!ring[i][j]&&!(PP[i].m[j]&m)) rec(i+1,c+j*mul_[i],m|PP[i].m[j]);};
 rec(0,0,0); r.goals=q.size(); if(q.empty()) return r;
 vector<vector<int>> seen(K); int tick=0; for(int i=0;i<K;i++) seen[i].assign(2*PP[i].p.size(),0); vector<int> st; for(size_t h=0;h<q.size();h++){ size_t c=q[h]; int id[8]; size_t t=c; for(int i=0;i<K;i++){id[i]=t%PP[i].p.size(); t/=PP[i].p.size();}
  for(int i=0;i<K;i++){ U o=0; for(int j=0;j<K;j++) if(j!=i) o|=PP[j].m[id[j]]; 
   for(int e=0;e<2;e++){ st.assign(1,2*id[i]+e); seen[i][st[0]]=++tick; while(!st.empty()){int x=st.back();st.pop_back(); for(int y:DD[i].nx[x]) if(!(PP[i].m[y/2]&o)&&seen[i][y]!=tick){ seen[i][y]=tick; st.push_back(y); size_t c2=c+((size_t)(y/2)-id[i])*mul_[i]; if(d[c2]<0){d[c2]=d[c]+1;q.push_back(c2);} } } } } }
 r.comp=q.size(); size_t b=q.back(); r.depth=d[b]; size_t t=b; for(int i=0;i<K;i++){r.start.push_back(t%PP[i].p.size()); t/=PP[i].p.size();}
  return r;}
int main(int c,char**v){ string shape=v[1]; int seed=atoi(v[2]),iters=atoi(v[3]),ns=atoi(v[4]); vector<int> len; for(int i=5;i<c;i++) len.push_back(atoi(v[i]));
 vector<P> hx; hx.push_back({0,0}); vector<P> ring={{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}}; int nr=6;
 for(auto&h:ring) hx.push_back(h);
 if(shape=="f8") hx.push_back({1,1}); if(shape=="f9"){hx.push_back({1,1});hx.push_back({-1,-1});} if(shape=="f10"){hx.push_back({1,1});hx.push_back({-2,1});hx.push_back({1,-2});}
 if(shape=="f13"){for(P h:vector<P>{{1,1},{-1,2},{-2,1},{-1,-1},{1,-2},{2,-1}}) hx.push_back(h);}
 G g=build(hx); for(auto&h:g.hexv) for(int k=0;k<6;k++){int a=h[k],b=h[(k+1)%6],c=h[(k+2)%6]; TR.insert({a,b,c});TR.insert({c,b,a});} U gm=0; for(int x:g.hexv[0]) gm|=1ull<<x; fprintf(stderr,"n=%d e=%zu\n",g.n,g.E.size());
 mt19937 R(seed); auto mk=[&](const set<int>&s){vector<vector<int>> a(g.n); for(size_t e=0;e<g.E.size();e++) if(!s.count(e)){a[g.E[e].first].push_back(g.E[e].second);a[g.E[e].second].push_back(g.E[e].first);} return a;};
 function<set<int>()> rnd=[&]{set<int> s; while((int)s.size()<ns) s.insert(R()%g.E.size()); return s;};
 vector<int> okE; for(size_t e=0;e<g.E.size();e++) if(!(gm>>g.E[e].first&1)&&!(gm>>g.E[e].second&1)) okE.push_back(e);
 auto pick=[&]{return okE[R()%okE.size()];}; rnd=[&]{set<int> s; while((int)s.size()<ns) s.insert(pick()); return s;};
 set<int> cur=rnd(); Res best=solve(mk(cur),len,gm); Res top=best; set<int> tops=cur; int stuck=0;
 for(int it=0;it<iters;it++){ set<int> s=cur; if(ns){int k=1+R()%2; while(k--){auto p=s.begin();advance(p,R()%s.size()); s.erase(p); while((int)s.size()<ns) s.insert(pick());}} if(stuck>60){s=rnd();best.depth=-1;stuck=0;}
  Res r=solve(mk(s),len,gm); if(r.depth>=best.depth){ if(r.depth==best.depth)stuck++; else stuck=0; best=r;cur=s;} else stuck++; if(r.depth>top.depth){top=r;tops=s;} if(!ns)break;}
 solve(mk(tops),len,gm); printf("depth %d comp %zu goals %zu stones",top.depth,top.comp,top.goals); for(int e:tops) printf(" %d-%d",g.E[e].first,g.E[e].second); printf(" start"); for(size_t i=0;i<len.size();i++){printf(" ["); for(int x:PP[i].p[top.start[i]]) printf("%d ",x); printf("]");} puts("");
}
