// Shape Snake search. One S/C string of n cubes that folds into every solid given.
// g++ -O3 -march=native -o search search.cpp
//   search find SHAPES.json id1,id2[,..] SEED SECS [GOAL NCAP P0 P1 PROBES SLACK START]
//       one string folding into all solids, lowering the product of fold counts to GOAL (1)
//   search count SHAPES.json id TURNS                      exact fold counts + one fold
//   search grade SHAPES.json id TURNS                      difficulty numbers
// Ids "brick" and "heart" are built in; SHAPES.json may be "-".
// Counting: a fold is a Hamiltonian path of the solid's cells whose bends match TURNS, read in
// either direction if TURNS is a palindrome (the chain in hand has no marked head).
//   folds    = classes under the solid's rotations AND reflections
//   foldsRot = classes under rotations only (a mirror image is a different fold in the hand)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long U; typedef long long L; typedef array<int,3> P; typedef vector<P> Shape;
mt19937 rng;
static const int D[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
struct G{ string id; int n=0; U all=0; vector<P> p; signed char nb[64][6]; U nm[64];
  vector<vector<int>> sym; vector<char> proper; int rot=0; vector<int> rep,stab; };

G mk(const string&id,Shape s){ G g; g.id=id; sort(s.begin(),s.end()); g.n=s.size(); g.p=s;
  if(g.n<2||g.n>63) throw runtime_error("solid needs 2..63 cells");
  map<P,int> m; for(int i=0;i<g.n;i++) m[s[i]]=i;
  if((int)m.size()!=g.n) throw runtime_error("repeated cell");
  g.all=(1ULL<<g.n)-1;
  for(int i=0;i<g.n;i++){ g.nm[i]=0; for(int d=0;d<6;d++){ P q=s[i]; for(int k=0;k<3;k++) q[k]+=D[d][k];
    auto it=m.find(q); g.nb[i][d]=it==m.end()?-1:it->second; if(it!=m.end()) g.nm[i]|=1ULL<<it->second; } }
  P p={0,1,2};
  do for(int f=0;f<8;f++){ Shape q(g.n); P lo={99999,99999,99999},l0=lo;
    for(int i=0;i<g.n;i++) for(int k=0;k<3;k++){ q[i][k]=(f>>k&1)?-s[i][p[k]]:s[i][p[k]]; lo[k]=min(lo[k],q[i][k]); l0[k]=min(l0[k],s[i][k]); }
    vector<int> w(g.n); bool ok=true;
    for(int i=0;i<g.n&&ok;i++){ for(int k=0;k<3;k++) q[i][k]+=l0[k]-lo[k]; auto it=m.find(q[i]); if(it==m.end()) ok=false; else w[i]=it->second; }
    if(!ok) continue; int inv=(p[0]>p[1])+(p[0]>p[2])+(p[1]>p[2]); bool pr=((inv+__builtin_popcount(f))&1)==0;
    g.sym.push_back(w); g.proper.push_back(pr); g.rot+=pr;
  } while(next_permutation(p.begin(),p.end()));
  for(int i=0;i<g.n;i++){ int lo=i,st=0; for(auto&w:g.sym){ lo=min(lo,w[i]); st+=w[i]==i; } if(lo==i){ g.rep.push_back(i); g.stab.push_back(st); } }
  return g; }

// Prune after the head moved from `old` to `at`. ends = free cells with one way in left.
static inline bool prune(const G&g,U used,int old,int at,U&ends){
  U fr=g.all&~used; if(!fr) return true;
  U live=fr|(1ULL<<at); if(!(g.nm[at]&fr)) return false;
  ends&=fr; U t=g.nm[old]&fr;
  for(U m=t;m;m&=m-1){ int c=__builtin_ctzll(m); int k=__builtin_popcountll(g.nm[c]&live); if(k<2){ if(!k) return false; ends|=1ULL<<c; } }
  if(ends&(ends-1)) return false;
  if(!(t&(t-1))) return true;            // leaving a cell with <2 free neighbours cannot split the rest
  U seen=t&-t,f=seen; while(f){ int c=__builtin_ctzll(f); f&=f-1; U a=g.nm[c]&fr&~seen; seen|=a; f|=a; }
  return !(t&~seen); }
static U ends0(const G&g,int at){ U e=0; for(int i=0;i<g.n;i++) if(i!=at&&__builtin_popcountll(g.nm[i])<2) e|=1ULL<<i; return e; }

struct Counter{ const G&g; const string&t; L lim,cap,nodes=0,c=0; bool keep; vector<vector<signed char>> sol; signed char path[64]; bool capped=false;
  Counter(const G&g,const string&t,L lim,L cap,bool keep):g(g),t(t),lim(lim),cap(cap),keep(keep){}
  void rec(int i,U used,int at,int dir,U ends){
    if(i==g.n-1){ c++; if(keep) sol.emplace_back(path,path+g.n); return; }
    if(++nodes>cap){ capped=true; return; }
    U fr=~used; int lo=0,hi=6; bool S=false; if(i){ if(t[i]=='S'){ lo=dir; hi=dir+1; S=true; } }
    for(int d=lo;d<hi;d++){ if(i&&!S&&(d>>1)==(dir>>1)) continue; int q=g.nb[at][d]; if(q<0||!(fr>>q&1)) continue;
      U u=used|1ULL<<q,e=ends; if(i<g.n-2&&!prune(g,u,at,q,e)) continue;
      path[i+1]=q; rec(i+1,u,q,d,e); if(c>=lim||capped) return; } } };

struct Count{ L folds,foldsRot,nodes; bool exact; vector<signed char> first; };
// Stops (exact=false) once more than `lim` classes exist or `cap` nodes are used.
Count countFolds(const G&g,const string&t,L lim,L cap){
  bool pal=equal(t.begin(),t.end(),t.rbegin()); Count r{0,0,0,true,{}};
  if(lim>1000000000000LL) lim=1000000000000LL;
  if(!pal){ L w=0,S=g.sym.size(); // w = S * classes
    // paths from representative starts; each start orbit weighted by |orbit| = S/stab
    for(size_t k=0;k<g.rep.size();k++){ int s=g.rep[k]; L wt=S/g.stab[k]; Counter C(g,t,(lim*S-w)/wt+1,cap-r.nodes,r.first.empty());
      // keep only the first fold found: keep=true may store many, so restrict when unbounded
      if(C.keep&&lim>1000){ Counter F(g,t,1,cap-r.nodes,true); F.path[0]=s; F.rec(0,1ULL<<s,s,-1,ends0(g,s)); if(F.sol.size()) r.first=F.sol[0]; C.keep=false; }
      C.path[0]=s; C.rec(0,1ULL<<s,s,-1,ends0(g,s)); r.nodes+=C.nodes; w+=C.c*wt; if(C.keep&&C.sol.size()) r.first=C.sol[0];
      if(C.capped||w>lim*S){ r.exact=false; break; } }
    r.folds=r.exact?w/S:max<L>(w/S,w>lim*S?lim+1:0); r.foldsRot=r.exact?w/g.rot:r.folds*(S/g.rot); return r; }
  set<vector<signed char>> A,B; // palindrome: orbits of undirected paths, done explicitly
  for(int s:g.rep){ Counter C(g,t,min<L>(4*(lim+1)*(L)g.sym.size(),2000000),cap-r.nodes,true); C.path[0]=s; C.rec(0,1ULL<<s,s,-1,ends0(g,s)); r.nodes+=C.nodes;
    for(auto&p:C.sol){ if(r.first.empty()) r.first=p;
      vector<signed char> b[2]; // smallest image under proper / improper symmetries
      for(size_t k=0;k<g.sym.size();k++){ vector<signed char> q(g.n); for(int i=0;i<g.n;i++) q[i]=g.sym[k][p[i]];
        for(int z=0;z<2;z++){ auto&x=b[g.proper[k]]; if(x.empty()||q<x) x=q; reverse(q.begin(),q.end()); } }
      B.insert(b[1]); if(b[0].size()) B.insert(b[0]); A.insert(b[0].size()?min(b[0],b[1]):b[1]); }
    if(C.capped||C.c>=C.lim||(L)A.size()>lim){ r.exact=false; break; } }
  r.folds=A.size(); r.foldsRot=B.size(); return r; }

// Knuth's estimate of the steps an exact count needs, from random descents of the same tree.
double estimate(const G&g,const string&t,int probes){ double sum=0; int R=g.rep.size();
  for(int z=0;z<probes;z++){ int at=g.rep[rng()%R],dir=-1; U used=1ULL<<at,ends=ends0(g,at); double w=R;
    for(int i=0;i<g.n-1;i++){ sum+=w; int k=0,bq=0,bd=0; U bu=0,be=0;
      for(int d=0;d<6;d++){ if(i){ if((t[i]=='S')!=(d==dir)||(d^1)==dir) continue; } int q=g.nb[at][d]; if(q<0||(used>>q&1)) continue; U u=used|1ULL<<q,e=ends; if(i<g.n-2&&!prune(g,u,at,q,e)) continue; if(rng()%++k==0){ bq=q; bd=d; bu=u; be=e; } }
      if(!k) break; w*=k; at=bq; dir=bd; used=bu; ends=be; } }
  return sum/probes; }

// Joint walk: one head per solid, all bending or all going straight together.
struct Head{ U used,ends; int at,dir; };
struct Joint{ const vector<const G*>&g; int K,n; L nodes=0,cap; double ps; string t; vector<vector<Head>> tr;
  Joint(const vector<const G*>&g,L cap):g(g),K(g.size()),n(g[0]->n),cap(cap){}
  bool rec(int i){ if(i==n-1){ t+='E'; return true; } if(++nodes>cap) return false; vector<Head> cur=tr[i];
    vector<vector<Head>> m[2]; // m[1] straight, m[0] bend: per solid, legal next heads
    for(int s=0;s<2;s++){ if(i==0&&s) continue; m[s].resize(K); bool ok=true;
      for(int k=0;k<K&&ok;k++){ auto&h=cur[k]; for(int d=0;d<6;d++){ if(i){ if(s!=(d==h.dir)) continue; if((d^1)==h.dir) continue; }
          int q=g[k]->nb[h.at][d]; if(q<0||(h.used>>q&1)) continue; Head x{h.used|1ULL<<q,h.ends,q,d};
          if(i<n-2&&!prune(*g[k],x.used,h.at,q,x.ends)) continue; m[s][k].push_back(x); }
        if(m[s][k].empty()) ok=false; else shuffle(m[s][k].begin(),m[s][k].end(),rng); }
      if(!ok) m[s].clear(); }
    int first=(rng()%1000)<ps*1000; 
    for(int z=0;z<2;z++){ int s=z?!first:first; if(m[s].empty()) continue; t+=i?(s?'S':'C'):'E';
      vector<size_t> ix(K,0); L tries=0; while(true){ vector<Head> nx(K); for(int k=0;k<K;k++) nx[k]=m[s][k][ix[k]]; tr[i+1]=nx; if(rec(i+1)) return true; if(nodes>cap) return false;
        if(++tries>24) break; int k=0; while(k<K&&++ix[k]==m[s][k].size()) ix[k++]=0; if(k==K) break; }
      t.pop_back(); }
    return false; }
  template<class F> bool fresh(F&el,double secs){ for(int z=0;z<200&&el()<secs;z++){ tr.assign(n,vector<Head>(K)); for(int k=0;k<K;k++){ int s=rng()%n; tr[0][k]={1ULL<<s,ends0(*g[k],s),s,-1}; } t=""; nodes=0; if(rec(0)) return true; } return false; }
  void retrace(const string&u){ t=u; tr.assign(n,vector<Head>(K)); for(int k=0;k<K;k++){ const G&a=*g[k]; auto f=countFolds(a,u,0,1LL<<40).first; if(f.empty()) throw runtime_error("start chain does not fold into "+a.id);
      U s=1ULL<<f[0],e=ends0(a,f[0]); tr[0][k]={s,e,f[0],-1}; for(int i=1;i<n;i++){ int d=0; while(a.nb[f[i-1]][d]!=f[i]) d++; s|=1ULL<<f[i]; if(i<n-1) prune(a,s,f[i-1],f[i],e); tr[i][k]={s,e,f[i],d}; } } }
  // Replay the other way round, so a regrown tail can be either end of the chain.
  void flip(){ vector<vector<Head>> r(n,vector<Head>(K)); for(int k=0;k<K;k++){ const G&a=*g[k]; U u=0,e=0; int pa=-1;
      for(int i=0;i<n;i++){ int c=tr[n-1-i][k].at; int d=-1; u|=1ULL<<c; if(i){ for(d=0;d<6;d++) if(a.nb[pa][d]==c) break; if(i<n-1) prune(a,u,pa,c,e); } else e=ends0(a,c); r[i][k]={u,e,c,d}; pa=c; } }
    tr=r; reverse(t.begin(),t.end()); }
  bool regrow(int i){ t.resize(i); nodes=0; return rec(i); } };

Shape pix(const vector<string>&r,int dep){ Shape s; int H=r.size(); for(int y=0;y<H;y++) for(int x=0;x<(int)r[y].size();x++) if(r[y][x]!='.') for(int z=0;z<dep;z++) s.push_back({x,z,H-1-y}); return s; }
map<string,Shape> load(const string&f){ map<string,Shape> m; m["brick"]=pix({"XXXX","XXXX","XXXX"},3); m["heart"]=pix({"XX.XX","XXXXX","XXXXX",".XXX.","..X.."},2);
  if(f=="-") return m; ifstream in(f); if(!in) throw runtime_error("cannot read "+f); string s((istreambuf_iterator<char>(in)),{});
  size_t at=0; while((at=s.find("\"id\"",at))!=string::npos){ size_t a=s.find('"',s.find(':',at))+1,b=s.find('"',a); string id=s.substr(a,b-a); size_t c=s.find("\"cells\"",b),nx=s.find("\"id\"",b); at=b; if(c==string::npos||c>nx) continue;
    c=s.find('[',c); int dep=0; vector<int> v; size_t i=c; do{ char h=s[i]; if(h=='[') dep++; else if(h==']') dep--; else if(h=='-'||isdigit(h)){ size_t u; v.push_back(stoi(s.substr(i,8),&u)); i+=u-1; } i++; } while(dep&&i<s.size());
    if(v.size()%3) throw runtime_error("bad cells in "+id); Shape z; for(size_t k=0;k<v.size();k+=3) z.push_back({v[k],v[k+1],v[k+2]}); m[id]=z; }
  return m; }
void putFold(const G&g,const vector<signed char>&p){ printf("["); for(size_t i=0;i<p.size();i++) printf("%s[%d,%d,%d]",i?",":"",g.p[p[i]][0],g.p[p[i]][1],g.p[p[i]][2]); printf("]"); }

// Difficulty: folding blind from one end, every step that stays inside the solid, no lookahead.
// partial[i] = placements of the first i+1 cubes, up to symmetry. A dead end is a partial fold with no next step.
struct Grade{ const G&g; const string&t; L nodes=0,dead=0,half=0,late=0,cap;
  int rec(int i,U used,int at,int dir){ if(i==g.n-1) return 1; if(++nodes>cap) return 1; if(i==g.n/2-1) half++; int any=0; for(int d=0;d<6;d++){ if(i){ if((t[i]=='S')!=(d==dir)) continue; if(d==(dir^1)) continue; } int q=g.nb[at][d]; if(q<0||(used>>q&1)) continue; any=1; rec(i+1,used|1ULL<<q,q,d); } if(!any){ dead++; if(i>=g.n/2) late++; } return any; } };

int main(int c,char**v){ try{
  if(c<5){ fprintf(stderr,"usage: search find|count|grade SHAPES.json ids ...\n"); return 2; }
  string mode=v[1]; auto lib=load(v[2]); vector<G> gs; { stringstream ss(v[3]); string x; while(getline(ss,x,',')){ if(!lib.count(x)) throw runtime_error("no solid "+x); gs.push_back(mk(x,lib[x])); } }
  for(auto&g:gs) if(g.n!=gs[0].n) throw runtime_error("solids differ in cell count");
  if(mode!="find"){ string t=v[4]; auto&g=gs[0]; if((int)t.size()!=g.n||t[0]!='E'||t.back()!='E'||t.substr(1,g.n-2).find_first_not_of("SC")!=string::npos) throw runtime_error("bad turn string");
    if(mode=="count"){ L lim=c>5?atoll(v[5]):1LL<<40; Count r=countFolds(g,t,lim,1LL<<60); printf("{\"id\":\"%s\",\"folds\":%lld,\"foldsRot\":%lld,\"exact\":%s,\"nodes\":%lld,\"fold\":",g.id.c_str(),r.folds,r.foldsRot,r.exact?"true":"false",r.nodes); putFold(g,r.first); puts("}"); return r.folds?0:1; }
    string u=t; for(int z=0;z<2;z++){ Grade q{g,u}; q.cap=3000000000LL; double n=0,d=0,h=0,l=0; for(size_t k=0;k<g.rep.size();k++){ L a=q.nodes,b=q.dead,e=q.half,f=q.late; int s=g.rep[k]; q.rec(0,1ULL<<s,s,-1); double w=1.0/g.stab[k]; n+=w*(q.nodes-a); d+=w*(q.dead-b); h+=w*(q.half-e); l+=w*(q.late-f); }
      printf("{\"from\":\"%s\",\"nodes\":%.0f,\"deadEnds\":%.0f,\"halfFolds\":%.0f,\"lateDeadEnds\":%.0f,\"complete\":%s}\n",z?"tail":"head",floor(n+.5),floor(d+.5),floor(h+.5),floor(l+.5),q.nodes<=q.cap?"true":"false"); reverse(u.begin(),u.end()); }
    return 0; }
  rng.seed(atoi(v[4])); double secs=atof(v[5]); double goal=c>6?atof(v[6]):1; L ncap=c>7?atoll(v[7]):100000; double p0=c>8?atof(v[8]):0.2,p1=c>9?atof(v[9]):0.9; vector<const G*> gp; for(auto&g:gs) gp.push_back(&g); int K=gp.size(),n=gs[0].n;
  // Solids with fewer symmetries are counted first: they fail fastest.
  auto T0=chrono::steady_clock::now(); auto el=[&]{ return chrono::duration<double>(chrono::steady_clock::now()-T0).count(); };
  L joints=0,evals=0,cn=0,caps=0,fcap=4000; // fcap grows while no joint chain turns up
  double best=1e300; Joint J(gp,4000);
  // cost = product of the fold counts once they can be counted within ncap steps each;
  // before that, the estimated steps stand in, scaled above every real product.
  const double ROUGH=1e9; L skips=0; double slack=c>11?atof(v[11]):2; string from=c>12?v[12]:""; /* optional: start from a chain already known to fold into all */ int probes=c>10?atoi(v[10]):50;
  auto eval=[&](const string&t,double lim,vector<Count>&r){ evals++; double est=0,all=ROUGH; r.clear(); for(int k=0;k<K;k++){ double e=estimate(gs[k],t,probes); est=max(est,e); all*=e; } if(est>ncap){ skips++; return all; }
    double pr=1; for(int k=0;k<K;k++){ Count q=countFolds(gs[k],t,(L)min(lim/pr,1e6),ncap); cn+=q.nodes; if(!q.exact){ bool cap=q.nodes>=ncap; caps+=cap; r.clear(); return cap?all:1e300; } r.push_back(q); pr*=max<L>(1,q.folds); } return pr; };
  while(el()<secs&&best>goal){ // start from the least tangled of 40 random joint chains
    string t; vector<vector<Head>> tr; double lo=1e299,T1=el()+0.4; if(from.size()){ J.retrace(from); t=J.t; tr=J.tr; } else for(int z=0;z<40&&el()<secs&&(t.empty()||el()<T1);z++){ J.ps=p0+(p1-p0)*(rng()%100)/100; J.cap=fcap; if(!J.fresh(el,secs)){ fcap=min<L>(fcap*4,4000000); break; } joints++; double e=1; for(auto&g:gs) e*=estimate(g,J.t,probes); if(e<lo){ lo=e; t=J.t; tr=J.tr; } }
    if(t.empty()) continue;
    vector<Count> r; double cur=eval(t,1e299,r); int stale=0,grow=rng()&1?200:1000;
    while(el()<secs){ if(r.size()&&cur<best){ best=cur; printf("%.1fs %s",el(),t.c_str()); for(int k=0;k<K;k++) printf(" %s=%lld/%lld",gs[k].id.c_str(),r[k].folds,r[k].foldsRot); puts(""); fflush(stdout); if(best<=goal) break; }
      if(++stale>400) break; if(cur>=ROUGH&&stale%8==0){ double a=ROUGH; for(auto&g:gs) a*=estimate(g,t,probes); cur=(cur+a)/2; } // estimates are noisy: stop a lucky low one from sticking
      J.tr=tr; J.t=t; if(rng()&1) J.flip(); int cut=n-4-rng()%(n-8); J.ps=p0+(p1-p0)*(rng()%100)/100; J.cap=grow; if(!J.regrow(cut)||J.t==t) continue; joints++; vector<Count> q; double x=eval(J.t,cur,q); if(x>(cur>=ROUGH?cur*slack:cur)) continue; r=q;
      if(x<cur) stale=0; cur=x; tr=J.tr; t=J.t; } }
  printf("joint %lld evals %lld countnodes %lld capped %lld skipped %lld secs %.1f best %s\n",joints,evals,cn,caps,skips,el(),best<1e300?to_string((L)best).c_str():"none");
  return 0;
 } catch(exception&e){ fprintf(stderr,"error: %s\n",e.what()); return 2; } }
