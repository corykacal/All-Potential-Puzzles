#include "ub.h"
int main(int c,char**v){ int n=atoi(v[1]); int w0=atoi(v[2]), f0=atoi(v[3]); double s0=atof(v[4]); Boards b(n); Eval e(b); Reduced R(e);
  long long tables=0,rules=0,capped=0,cand=0; map<int,long long> nh; double maxN=0; 
  Tables T(n-2); T.each([&](vector<char>&ok){ tables++; vector<long long>D,a; law(n-2,ok,D,a); map<long long,vector<int>> l1,l2; for(int s=0;s<(1<<(n-2));s++) if(ok[s]){ long long x=0; for(int i=0;i<n-2;i++) if(s>>i&1) x+=a[i+1]; l2[x].push_back(s); if(s<(1<<(n-3))) l1[x].push_back(s);} 
    for(auto&p:l1) for(int x=1;x<(1<<p.second.size());x++) for(auto&q:l2) for(int y=1;y<(1<<q.second.size());y++){ rules++; Rule r(n); for(int s=0;s<(1<<(n-2));s++) if(ok[s]) r.ok[s]=1; for(size_t i=0;i<p.second.size();i++) if(x>>i&1) r.add(p.second[i]|1<<(n-2)); for(size_t i=0;i<q.second.size();i++) if(y>>i&1) r.add(q.second[i]|1<<(n-1));
      double N=e.bfs(r,b.start,b.goal); maxN=max(maxN,N); if(N==1) continue; 
      if(!R.run(20000)){ capped++; printf("capped N=%.0f %s\n",N,sets(maximal(r.ok)).c_str()); continue; }
      nh[(int)log2(R.W.size())]++; if(R.W.size()==1) continue;
      Width F(R.W,false), G(R.W,true); int fb=min(f0,(int)ceil(s0*e.L)); bool cf=F.conn(fb-1), cg=G.conn(w0-1); if(cf&&cg) continue; cand++;
      int f=F.width(), g=G.width(); bool ex=false; if(N<=20000&&N!=R.W.size()){ vector<vector<signed char>> W; e.words(b.start,b.goal,W); Width F2(W,false),G2(W,true); f=F2.width(); g=G2.width(); ex=true;} else if(N==R.W.size()) ex=true;
      printf("%s L=%d replace=%d share=%.4f reorder=%d N=%.0f : %s\n",ex?"exact":"upper",e.L,f,1.0*f/e.L,g,N,sets(maximal(r.ok)).c_str()); }
  });
  printf("tables %lld rules %lld maxN %.0f capped %lld cand %lld\n",tables,rules,maxN,capped,cand); printf("log2 N' hist:"); for(auto&p:nh) printf(" %d:%lld",p.first,p.second); puts(""); }
