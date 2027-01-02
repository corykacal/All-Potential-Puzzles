#include "ex_base.hpp"
// targets that can rest together, where any two can be home at once but never all three
int main(int c,char**v){ int n=atoi(v[1]),kinds=atoi(v[2]),stride=atoi(v[3]); int N=n*n; auto tr=trees(n); vector<vector<Maze>> M(3); vector<vector<Table>> T(3);
  for(auto&m:tr)for(int a=0;a<3;a++)if(starts(n,m,a)){ M[a].push_back(m); T[a].push_back(Table(n,m,a)); }
  Graph G(N); size_t cnt=0,best=1e9; long found=0;
  for(size_t i=0;i<M[0].size();i++)for(size_t j=0;j<M[1].size();j++)for(size_t k=0;k<M[2].size();k++){ if(cnt++%stride)continue; Table t[3]={T[0][i],T[1][j],T[2][k]}; G.build(t,kinds); const Maze*m[3]={&M[0][i],&M[1][j],&M[2][k]};
    vector<char> can(N*N*N,0),P[3]; for(auto&p:P)p.assign(6*N*N,0); for(int x:G.key){int s=x%6,r=x/6,a=r%N,b=r/N%N,d=r/N/N; can[r]=1; P[0][s+6*(b+N*d)]=P[1][s+6*(a+N*d)]=P[2][s+6*(a+N*b)]=1;}
    for(int h=0;h<N*N*N;h++){ int H[3]={h%N,h/N%N,h/N/N}; if(can[h]||H[0]==N-1||H[1]==N-1||H[2]==N-1)continue; auto shut=[&](int a,int s){ return !((*m[a])[H[a]]>>way(a,s)&1); };
      for(int s=0;s<6;s++){ int x=s>>1; if(shut((x+1)%3,s)&&shut((x+2)%3,s)&&P[0][s+6*(H[1]+N*H[2])]&&P[1][s+6*(H[0]+N*H[2])]&&P[2][s+6*(H[0]+N*H[1])]){ found++; if(G.key.size()<best){best=G.key.size(); printf("size %zu side %d %s %s %s %d %d %d\n",best,s,show(*m[0]).c_str(),show(*m[1]).c_str(),show(*m[2]).c_str(),H[0],H[1],H[2]);} } } } }
  printf("found %ld of %zu cubes\n",found,(cnt+stride-1)/stride); }
