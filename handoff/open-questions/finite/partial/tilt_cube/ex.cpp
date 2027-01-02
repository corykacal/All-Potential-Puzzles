#include "ex_base.hpp"
int main(int c,char**v){ int n=atoi(v[1]),kinds=atoi(v[2]),stride=atoi(v[3]); int N=n*n; auto tr=trees(n); vector<vector<Maze>> M(3); vector<vector<Table>> T(3); vector<vector<vector<char>>> A(3);
  for(auto&m:tr)for(int a=0;a<3;a++)if(starts(n,m,a)){ M[a].push_back(m); T[a].push_back(Table(n,m,a)); A[a].push_back(alone(T[a].back(),a,63,4+6*(N-1),kinds&4)); }
  Graph G(N); size_t cnt=0,bL=1e9,bU=1e9; vector<int> D; vector<vector<int>> B;
  for(size_t i=0;i<M[0].size();i++)for(size_t j=0;j<M[1].size();j++)for(size_t k=0;k<M[2].size();k++){ if(cnt++%stride)continue; Table t[3]={T[0][i],T[1][j],T[2][k]}; G.build(t,kinds);
    const Maze*m[3]={&M[0][i],&M[1][j],&M[2][k]}; vector<char> can(N*N*N,0); vector<int> ds(N*N*N,0); for(size_t x=0;x<G.key.size();x++){int r=G.key[x]/6;if(!can[r])ds[r]=G.dist[x];can[r]=1;}
    if(G.key.size()>=bL && G.key.size()>=bU && 0)continue;
    for(int h=0;h<N*N*N;h++){ int H[3]={h%N,h/N%N,h/N/N}; if(H[0]==N-1||H[1]==N-1||H[2]==N-1)continue;
      auto shut=[&](int a,int s){ return !((*m[a])[H[a]]>>way(a,s)&1); };
      if(can[h]){ // loyal closure
        vector<char> s(G.key.size(),0); vector<int> q={0}; s[0]=1; bool win=false; for(size_t x=0;x<q.size()&&!win;x++){ int hx=G.home(q[x],H); if(hx==7)win=true; for(int y=0;y<G.deg;y++){int z=G.out[q[x]*G.deg+y]; if(!s[z]&&!(hx&~G.home(z,H))){s[z]=1;q.push_back(z);} } if(q.size()>=bL)break; }
        if(!win&&q.size()<bL){ bL=q.size(); printf("forced: loyal closure %zu all %zu shortest %d  %s %s %s  %d %d %d\n",bL,G.key.size(),ds[h],show(*m[0]).c_str(),show(*m[1]).c_str(),show(*m[2]).c_str(),H[0],H[1],H[2]); } }
      else if(G.key.size()<bU){ bool si=false; int se=-1; for(int s=0;s<6;s++){ int x=s>>1,y=(x+1)%3,z=(x+2)%3; if(shut(y,s)&&shut(z,s)&&A[0][i][s+6*H[0]]&&A[1][j][s+6*H[1]]&&A[2][k][s+6*H[2]]){si=true;se=s;} } if(si){ bU=G.key.size(); printf("coupled: closure %zu side %d  %s %s %s  %d %d %d\n",bU,se,show(*m[0]).c_str(),show(*m[1]).c_str(),show(*m[2]).c_str(),H[0],H[1],H[2]); } }
    } } }
