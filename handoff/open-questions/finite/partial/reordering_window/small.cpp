#include "nr.h"
int main(int c,char**v){ int n=atoi(v[1]); Boards b(n); Eval e(b); fprintf(stderr,"boards %zu\n",b.code.size());
  long long tables=0,rules=0,tie=0; map<int,long long> hist,histF; map<int,long long> nh; int best=0,bestF=0; double bestS=0; double maxN=0; long long big=0;
  Tables T(n-2); T.each([&](vector<char>&ok){ tables++; vector<long long>D,a; law(n-2,ok,D,a); map<long long,vector<int>> l1,l2; for(int s=0;s<(1<<(n-2));s++) if(ok[s]){ long long x=0; for(int i=0;i<n-2;i++) if(s>>i&1) x+=a[i+1]; l2[x].push_back(s); if(s<(1<<(n-3))) l1[x].push_back(s);} 
    for(auto&p:l1) for(int x=1;x<(1<<p.second.size());x++) for(auto&q:l2) for(int y=1;y<(1<<q.second.size());y++){ rules++; Rule r(n); for(int s=0;s<(1<<(n-2));s++) if(ok[s]) r.ok[s]=1; for(size_t i=0;i<p.second.size();i++) if(x>>i&1) r.add(p.second[i]|1<<(n-2)); for(size_t i=0;i<q.second.size();i++) if(y>>i&1) r.add(q.second[i]|1<<(n-1));
      double N=e.bfs(r,b.start,b.goal); maxN=max(maxN,N); nh[(int)log2(N)]++; if(N==1){hist[0]++;histF[0]++;continue;} if(N>3000){big++;} 
      vector<vector<signed char>> W; e.words(b.start,b.goal,W); Width F(W,false); int f=F.width(); Width R(W,true); int w=R.width(); hist[w]++; histF[f]++; 
      if(w>=best){ printf("reorder %d of %d N=%.0f : %s\n",w,e.L,N,sets(maximal(r.ok)).c_str()); best=w;} if(f>=bestF){ printf("replace %d of %d N=%.0f : %s\n",f,e.L,N,sets(maximal(r.ok)).c_str()); bestF=f;} if(1.0*f/e.L>=bestS-1e-12){ bestS=1.0*f/e.L; printf("share %d of %d N=%.0f : %s\n",f,e.L,N,sets(maximal(r.ok)).c_str()); } }
  });
  printf("tables %lld rules %lld maxN %.0f big %lld\n",tables,rules,maxN,big); printf("reorder hist:"); for(auto&p:hist) printf(" %d:%lld",p.first,p.second); printf("\nreplace hist:"); for(auto&p:histF) printf(" %d:%lld",p.first,p.second); printf("\nlog2N hist:"); for(auto&p:nh) printf(" %d:%lld",p.first,p.second); puts(""); }
