// compares joint reachability with single ball and pair reachability, side by side
#include "tc.hpp"
int main(int c,char**v){ int n=atoi(v[1]); int stride=c>2?atoi(v[2]):1; Cube Q(n); int N=n*n,far=N-1; auto tr=trees(n);
  vector<vector<Maze>> M(3); vector<vector<Tables>> T(3);
  for(auto&m:tr){ for(int a=0;a<3;a++){ int dn=a==2?-1:Cube::loc(a,4); if(dn>=0&&(m[far]>>dn&1))continue; M[a].push_back(m); T[a].push_back(Tables(Q,m,a)); } }
  Solver S(N);
  for(int kinds:{1,7}){
    // single-ball reach: R[a][i] set over 6*N
    vector<vector<vector<char>>> R(3);
    for(int a=0;a<3;a++)for(size_t i=0;i<M[a].size();i++){ vector<char> s(6*N,0); vector<int> q={4+6*far}; s[q[0]]=1;
      for(size_t h=0;h<q.size();h++){int d=q[h]%6,p=q[h]/6; for(int e=0;e<6;e++)if(e>>1!=d>>1){ int x=T[a][i](d,e,p); auto add=[&](int k){if(!s[k]){s[k]=1;q.push_back(k);}}; if(kinds&1)add(e+6*x); if(kinds&2)add(d+6*x); if((kinds&4)&&3-(d>>1)-(e>>1)==a)add(d+6*x);} }
      R[a].push_back(s); }
    long joint=0,single=0,pair=0,pairnot=0,cubesAll=0,cubes=0,resting=0; string ex;
    size_t cnt=0;
    for(size_t i=0;i<M[0].size();i++)for(size_t j=0;j<M[1].size();j++)for(size_t k=0;k<M[2].size();k++){ if((cnt++)%stride) continue;
      Tables t[3]={T[0][i],T[1][j],T[2][k]}; S.bfs(t,S.pack(4,far,far,far),kinds); cubes++;
      static vector<char> P[3]; for(auto&p:P)p.assign(6*N*N,0);
      for(int x:S.q){int s=x%6,r=x/6,a=r%N,b=r/N%N,d=r/N/N; P[0][s+6*(b+N*d)]=P[1][s+6*(a+N*d)]=P[2][s+6*(a+N*b)]=1;}
      long sg=0,pr=0,jt=S.q.size();
      for(int s=0;s<6;s++){ long x[3]={0,0,0}; vector<int> L[3]; for(int a=0;a<3;a++){auto&r=R[a][a==0?i:a==1?j:k]; for(int p=0;p<N;p++)if(r[s+6*p])L[a].push_back(p);} 
        sg+=(long)L[0].size()*L[1].size()*L[2].size();
        for(int a:L[0])for(int b:L[1])if(P[2][s+6*(a+N*b)])for(int d:L[2])if(P[0][s+6*(b+N*d)]&&P[1][s+6*(a+N*d)]){pr++; if(ex.empty()&&S.dist[S.pack(s,a,b,d)]<0){ for(auto*m:{&M[0][i],&M[1][j],&M[2][k]}){for(auto b:*m){char z[4];sprintf(z,"%x",b);ex+=z;}ex+=" ";} ex+="side "+to_string(s)+" cells "+to_string(a)+","+to_string(b)+","+to_string(d);} } }
      joint+=jt;single+=sg;pair+=pr; cubesAll+=jt==sg;
    }
    printf("n %d kinds %d cubes %ld states: joint %ld pairs-projection-consistent %ld single %ld; cubes where joint=single product %ld; ex %s\n",n,kinds,cubes,joint,pair,single,cubesAll,ex.c_str());
  }
}
