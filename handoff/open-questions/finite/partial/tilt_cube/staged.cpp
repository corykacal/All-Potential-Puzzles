// How much of the reachable set does the parking theorem explain?
#include "tc.hpp"
int main(int c,char**v){ int n=atoi(v[1]); int stride=c>2?atoi(v[2]):1; Cube Q(n); int N=n*n,far=N-1; auto tr=trees(n);
  vector<vector<Maze>> M(3); vector<vector<Tables>> T(3);
  for(auto&m:tr){ for(int a=0;a<3;a++){ int dn=a==2?-1:Cube::loc(a,4); if(dn>=0&&(m[far]>>dn&1))continue; M[a].push_back(m); T[a].push_back(Tables(Q,m,a)); } }
  // alone[a][i][mode] : bitset over target cells h : can be parked from every settled state using allowed sides
  // one parked: ball b with a parked at P (axis p!=b... ) computed lazily: key (ball, sideset mask) -> for each (end side mask irrelevant) reach-from-all sets
  // For ball x, allowed side mask Z: moves tip d->e both in Z; light lean from d in Z toward e allowed iff the free ball is x and e's axis != x (automatic).
  auto reachAll=[&](const Tables&t,const Maze&m,int x,int Z){ vector<char> ok(6*N,1); bool any=false;
    for(int d=0;d<6;d++)if(Z>>d&1)for(int p=0;p<N;p++){ if(d>>1!=x&&(m[p]>>Cube::loc(x,d)&1))continue;
      vector<char> s(6*N,0); vector<int> q={d+6*p}; s[q[0]]=1;
      for(size_t h=0;h<q.size();h++){int a=q[h]%6,b=q[h]/6; for(int e=0;e<6;e++)if(e>>1!=a>>1){ auto add=[&](int k){if(!s[k]){s[k]=1;q.push_back(k);}}; int y=t(a,e,b); if(Z>>e&1)add(e+6*y); if(a>>1!=x&&e>>1!=x)add(a+6*y);} }
      any=true; for(int k=0;k<6*N;k++)ok[k]&=s[k]; }
    if(!any)fill(ok.begin(),ok.end(),0); return ok; };
  vector<vector<map<int,vector<char>>>> R(3); for(int a=0;a<3;a++)R[a].resize(M[a].size());
  auto get=[&](int a,int i,int Z)->vector<char>&{auto&mp=R[a][i];auto it=mp.find(Z);if(it==mp.end())it=mp.emplace(Z,reachAll(T[a][i],M[a][i],a,Z)).first;return it->second;};
  Solver S(N); long reach=0,staged=0,nodep=0,stagedAmongNodep=0,wrong=0,stat=0; size_t cnt=0;
  for(size_t i=0;i<M[0].size();i++)for(size_t j=0;j<M[1].size();j++)for(size_t k=0;k<M[2].size();k++){ if((cnt++)%stride)continue;
    Tables t[3]={T[0][i],T[1][j],T[2][k]}; const Maze*m[3]={&M[0][i],&M[1][j],&M[2][k]}; int id[3]={(int)i,(int)j,(int)k};
    S.bfs(t,S.pack(4,far,far,far),7); vector<char> can(N*N*N,0); for(int x:S.q)can[x/6]=1;
    for(int h=0;h<N*N*N;h++){ int H[3]={h%N,h/N%N,h/N/N}; if(H[0]==far||H[1]==far||H[2]==far)continue;
      bool st=false; 
      auto closed=[&](int a,int s){return !((*m[a])[H[a]]>>Cube::loc(a,s)&1);};
      for(int s=0;s<6;s++){int x=s>>1; if(closed((x+1)%3,s)&&closed((x+2)%3,s))st=true;} stat+=st;
      bool plan=false; int keep[3]; for(int a=0;a<3;a++){keep[a]=3<<(2*a); for(int s=0;s<6;s++)if(s>>1!=a&&closed(a,s))keep[a]|=1<<s;}
      auto parked=[&](const vector<char>&A,int a){for(int s=0;s<6;s++)if(A[s+6*H[a]])return true;return false;};
      for(int a=0;a<3&&!plan;a++){ if(!parked(get(a,id[a],63),a))continue; for(int b=0;b<3&&!plan;b++)if(b!=a){int z=3-a-b;
         if(!parked(get(b,id[b],keep[a]),b))continue; if(!(keep[a]&keep[b]))continue; plan|=parked(get(z,id[z],keep[a]&keep[b]),z);} }
      reach+=can[h]; staged+=plan; if(plan&&!can[h])wrong++; } }
  printf("n %d static %ld reachable %ld staged plan %ld contradictions %ld\n",n,stat,reach,staged,wrong);
}
