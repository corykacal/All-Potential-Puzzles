// joint reachability against the product of the recurrent single-ball classes
#include "tc.hpp"
int main(int c,char**v){ int n=atoi(v[1]); int stride=c>2?atoi(v[2]):1; Cube Q(n); int N=n*n,far=N-1; auto tr=trees(n);
  vector<vector<Maze>> M(3); vector<vector<Tables>> T(3);
  for(auto&m:tr){ for(int a=0;a<3;a++){ int dn=a==2?-1:Cube::loc(a,4); if(dn>=0&&(m[far]>>dn&1))continue; M[a].push_back(m); T[a].push_back(Tables(Q,m,a)); } }
  Solver S(N);
  for(int kinds:{1,7}){
    vector<vector<vector<char>>> R(3); long multi=0,tot=0; 
    for(int a=0;a<3;a++)for(size_t i=0;i<M[a].size();i++){ 
      auto reach=[&](int st){ vector<char> s(6*N,0); vector<int> q={st}; s[st]=1;
      for(size_t h=0;h<q.size();h++){int d=q[h]%6,p=q[h]/6; for(int e=0;e<6;e++)if(e>>1!=d>>1){ int x=T[a][i](d,e,p); auto add=[&](int k){if(!s[k]){s[k]=1;q.push_back(k);}}; if(kinds&1)add(e+6*x); if(kinds&2)add(d+6*x); if((kinds&4)&&3-(d>>1)-(e>>1)==a)add(d+6*x);} } return make_pair(s,q);};
      auto [s0,q0]=reach(4+6*far); vector<char> s=s0; for(int x:q0){auto r=reach(x).first; for(int k=0;k<6*N;k++)s[k]&=r[k];}
      tot++; if(count(s.begin(),s.end(),1)==0)multi++; R[a].push_back(s); }
    printf("single mazes %ld with no common recurrent class %ld\n",tot,multi);
    long cubes=0,same=0,prod=0,jr=0,outside=0; map<string,long> miss; string ex; size_t cnt=0; map<int,long> sideMiss;
    for(size_t i=0;i<M[0].size();i++)for(size_t j=0;j<M[1].size();j++)for(size_t k=0;k<M[2].size();k++){ if((cnt++)%stride) continue;
      Tables t[3]={T[0][i],T[1][j],T[2][k]}; const Maze*m[3]={&M[0][i],&M[1][j],&M[2][k]}; S.bfs(t,S.pack(4,far,far,far),kinds); cubes++; bool all=true;
      for(int s=0;s<6;s++)for(int a=0;a<N;a++)if(R[0][i][s+6*a])for(int b=0;b<N;b++)if(R[1][j][s+6*b])for(int d=0;d<N;d++)if(R[2][k][s+6*d]){
        prod++; int z=S.pack(s,a,b,d); if(S.dist[z]>=0)jr++; else { all=false; 
          // degree of the level ball's cell
          int p[3]={a,b,d},x=s>>1; int deg=__builtin_popcount((*m[x])[p[x]]); char z2[64];
          int y=(x+1)%3,w=(x+2)%3; 
          // parking: walls of level ball along axis y and w
          auto wall=[&](int q,int axis){int r=0;for(int g=0;g<2;g++)r+=!((*m[q])[p[q]]>>Cube::loc(q,2*axis+g)&1);return r;};
          sprintf(z2,"level walls %d%d | y walls x%d w%d | w walls x%d y%d",wall(x,y),wall(x,w),wall(y,x),wall(y,w),wall(w,x),wall(w,y)); miss[z2]++;
          if(ex.empty()){ for(auto*q:m){for(auto b:*q){char u[4];sprintf(u,"%x",b);ex+=u;}ex+=" ";} ex+="side "+to_string(s)+" cells "+to_string(a)+","+to_string(b)+","+to_string(d);} } }
      same+=all; }
    printf("n %d kinds %d cubes %ld product %ld reached %ld  cubes with all reached %ld ex %s\n",n,kinds,cubes,prod,jr,same,ex.c_str());
    if(kinds==7) for(auto&[q,x]:miss)printf("   %s : %ld\n",q.c_str(),x);
  }
}
