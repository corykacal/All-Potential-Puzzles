#include "tc.hpp"
int main(int c,char**v){ int n=atoi(v[1]); Cube Q(n); int N=n*n,far=N-1; auto tr=trees(n); printf("n=%d trees %zu\n",n,tr.size());
  vector<vector<Maze>> M(3); vector<vector<Tables>> T(3);
  for(auto&m:tr){ for(int a=0;a<3;a++){ int dn=a==2?-1:Cube::loc(a,4); if(dn>=0&&(m[far]>>dn&1))continue; M[a].push_back(m); T[a].push_back(Tables(Q,m,a)); } }
  printf("usable %zu %zu %zu\n",M[0].size(),M[1].size(),M[2].size());
  Solver S(N);
  // stats for kinds: tips only(1), tips+deep(3), all(7)
  for(int kinds:{1,3,7}){
    long cubes=0,goals=0,rest=0,reachT=0; int best=-1; vector<long> hist(64); string rec; double meanmax=0; vector<long> hm(64);
    for(size_t i=0;i<M[0].size();i++)for(size_t j=0;j<M[1].size();j++)for(size_t k=0;k<M[2].size();k++){
      Tables t[3]={T[0][i],T[1][j],T[2][k]};
      S.bfs(t,S.pack(4,far,far,far),kinds); cubes++;
      static vector<int> g; g.assign(N*N*N,-1); int mx=0,mg=0;
      for(int x:S.q){ int r=x/6; if(g[r]<0){g[r]=S.dist[x]; hist[g[r]]++; reachT++; if(g[r]>mx)mx=g[r],mg=r;} }
      hm[mx]++; if(mx>best){best=mx; rec="";for(auto*m:{&M[0][i],&M[1][j],&M[2][k]}){for(auto b:*m){char s[4];sprintf(s,"%x",b);rec+=s;}rec+=" ";} rec+=to_string(mg%N)+","+to_string(mg/N%N)+","+to_string(mg/N/N);}
    }
    printf("kinds %d cubes %ld goal triples reached %ld longest %d  at %s\n  by length:",kinds,cubes,reachT,best,rec.c_str());
    for(int i=0;i<=best;i++)printf(" %ld",hist[i]); printf("\n  cubes by their longest:"); for(int i=0;i<=best;i++)printf(" %ld",hm[i]); puts("");
  }
}
