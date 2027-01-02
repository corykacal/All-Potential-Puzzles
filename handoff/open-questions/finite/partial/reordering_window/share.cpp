// largest share of a solution that one replacement needs, every rule on n rows.  share n s0
#include "nr.h"
typedef long long ll; int n; ll D[24],a[24],P[24]; vector<int> M[24]; double s0; ll rules=0,looked=0,small_=0,waits=0,capped=0; ll lim; 
ll val(int s){ ll v=0; for(int i=0;s>>i;i++) if(s>>i&1) v+=a[i+1]; return v; }
bool inM(int r,int s){ for(int x:M[r]) if(x==s) return true; return false; }
bool setok(int T){ for(int r=1;T>>(r-1);r++) if(T>>(r-1)&1){ int T1=T&((1<<(r-1))-1); ll v=val(T1); if(v>P[r]||(v==P[r]&&!inM(r,T1))) return false; } return true; }
string mm(){ string r; for(int m=3;m<=n;m++) if(!(M[m].size()==1&&M[m][0]==0)) r+=" "+to_string(m)+":"+sets(M[m]); return r; }
Boards*B; Eval*E; vector<int> mark; int stampv=0;
vector<vector<int>> lay;
void layers(const Rule&r){ E->bfs(r,B->start,B->goal); int L=E->L; lay.assign(1,{B->start}); for(int d=L-1;d>=0;d--){ vector<int> l; ++stampv; for(int v:lay.back()) for(auto&e:B->nb[v]) if(E->dist[e.first]==d&&mark[e.first]!=stampv){ mark[e.first]=stampv; l.push_back(e.first);} lay.push_back(l);} }
// scripts of one block between cuts s<t, without swappable pair (+-1,y)
int via(int v,int s,int d){ for(auto&x:B->nb[v]) if(x.second==s&&E->dist[x.first]==d) return x.first; return -1; }
bool enumr(int v,int t,int t1,int prev,int last,vector<signed char>&w,vector<vector<signed char>>&W,bool red,size_t cap){ if(t==t1){ W.push_back(w); return W.size()<=cap; } int d=E->L-t-1; for(auto&x:B->nb[v]) if(E->dist[x.first]==d){ if(red&&abs(last)==1&&abs(x.second)!=1){ int u=via(prev,x.second,d+1); if(u>=0&&via(u,last,d)==x.first) continue; } w.push_back(x.second); bool ok=enumr(x.first,t+1,t1,v,x.second,w,W,red,cap); w.pop_back(); if(!ok) return false; } return true; }
double look(const Rule&r,const char*tag){ looked++; layers(r); int L=E->L; int need=(int)ceil(s0*L-1e-9); int last=0; int best=0; bool upper=false; for(int t=1;t<=L;t++) if(lay[t].size()==1){ int len=t-last; if(len>=need&&len>1){ vector<vector<signed char>> W; vector<signed char> w; bool ok=enumr(lay[last][0],last,t,-1,0,w,W,true,20000); int f; if(!ok){ capped++; f=len; upper=true; printf("capped block %d %s%s\n",len,tag,mm().c_str()); } else if(W.size()==1) f=2; else { Width F(W,false); if(F.conn(need-1)) f=0; else { f=F.width(); vector<vector<signed char>> W2; bool ok2=enumr(lay[last][0],last,t,-1,0,w,W2,false,20000); if(ok2){ Width F2(W2,false); f=F2.width(); } else upper=true; } } best=max(best,f);} last=t; }
  double s=(double)best/L; if(s>=s0-1e-12&&best>2){ printf("%s replace %d of %d share %.5f %s%s\n",upper?"upper":"exact",best,L,s,tag,mm().c_str()); fflush(stdout); if(!upper) s0=s; } return s; }
void leaf(){ rules++; if(D[n]*s0>lim) return; small_++; bool tie=false; for(int m=1;m<=n;m++) if(M[m].size()>1) tie=true; bool cw=false; for(int m=7;m<=n-2;m++) for(int T:M[m]) if(T>=8&&(T&(T-1))) cw=true; if(!tie&&!cw) return;
  Rule r(n); for(int m=1;m<=n;m++) for(int T:M[m]) r.add(T|1<<(m-1)); look(r,"");
  if(!cw) return; vector<int> opt; for(int m=7;m<=n-2;m++) for(int T:M[m]){ int i=32-__builtin_clz(T|1); if(T==0||i<5||!(T&(T-1))) continue; for(int W=0;W<(1<<(i-2));W++){ int s=W|1<<(i-1)|1<<(m-1); if(r.ok[s]||(W&(W>>1))) continue; if(setok(s)) opt.push_back(s);} }
  if(opt.empty()) return; Rule full=r; for(int s:opt) full.add(s); layers(full); set<int> used; for(auto&l:lay) for(int v:l) if(!r.ok[B->cen[v]]) used.insert(B->cen[v]); if(used.empty()) return; waits++; vector<int> u(used.begin(),used.end());
  if(u.size()>12){ printf("many %zu %s\n",u.size(),mm().c_str()); look(full,"[full]"); return; }
  set<vector<char>> fam; function<void(size_t,Rule)> gen=[&](size_t k,Rule q){ if(k==u.size()){ if(fam.insert(q.ok).second&&q.ok!=r.ok) look(q,"[wait]"); return; } gen(k+1,q); q.add(u[k]); gen(k+1,q); }; gen(0,r); }
void rec(int m){ if(m>n){ leaf(); return; } map<ll,vector<int>> lev; int li=m>=2?1<<(m-2):1; for(int T=0;T<li;T++) if(!(T&(T>>1))&&setok(T)) lev[val(T)].push_back(T);
  for(auto&p:lev){ int k=p.second.size(); P[m]=p.first; D[m]=2*(1+D[m-1]-P[m]); a[m]=D[m]-D[m-1]-1; if(D[m]*s0>lim) continue; for(int x=1;x<(1<<k);x++){ M[m].clear(); for(int i=0;i<k;i++) if(x>>i&1) M[m].push_back(p.second[i]); rec(m+1); } } }
int main(int c,char**v){ n=atoi(v[1]); s0=atof(v[2]); lim=1LL<<(n-3); B=new Boards(n); E=new Eval(*B); mark.assign(B->code.size(),0); rec(1); printf("n %d rules within reach %lld looked %lld waits %lld capped %lld best share %.6f\n",n,small_,looked,waits,capped,s0); }
