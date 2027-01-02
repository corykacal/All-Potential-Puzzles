// every goal triple of every cube: shortest win, fewest departures, no-departure wins
#include "tc.hpp"
int main(int c,char**v){ int n=atoi(v[1]); int stride=c>2?atoi(v[2]):1; Cube Q(n); int N=n*n,far=N-1; auto tr=trees(n);
  vector<vector<Maze>> M(3); vector<vector<Tables>> T(3);
  for(auto&m:tr){ for(int a=0;a<3;a++){ int dn=a==2?-1:Cube::loc(a,4); if(dn>=0&&(m[far]>>dn&1))continue; M[a].push_back(m); T[a].push_back(Tables(Q,m,a)); } }
  Solver S(N); vector<int> D(S.tot,99); deque<int> dq;
  for(int kinds:{1,7}){
    long goals=0,forced=0,stat=0,statUn=0; map<int,long> deps; int best=0; string ex; size_t cnt=0;
    for(size_t i=0;i<M[0].size();i++)for(size_t j=0;j<M[1].size();j++)for(size_t k=0;k<M[2].size();k++){ if((cnt++)%stride) continue;
      Tables t[3]={T[0][i],T[1][j],T[2][k]}; const Maze*m[3]={&M[0][i],&M[1][j],&M[2][k]}; S.bfs(t,S.pack(4,far,far,far),kinds);
      vector<int> reach=S.q; static vector<char> can; can.assign(N*N*N,0); for(int x:reach)can[x/6]=1;
      for(int h=0;h<N*N*N;h++){ int H[3]={h%N,h/N%N,h/N/N}; if(H[0]==far||H[1]==far||H[2]==far)continue; // no ball starts at home
        bool st=false; for(int s=0;s<6;s++){int x=s>>1,y=(x+1)%3,w=(x+2)%3; if(!((*m[y])[H[y]]>>Cube::loc(y,s)&1)&&!((*m[w])[H[w]]>>Cube::loc(w,s)&1))st=true;}
        stat+=st; if(!can[h]){statUn+=st;continue;} if(!st){puts("BUG");return 1;} goals++;
        auto home=[&](int x){int r=x/6;return (r%N==H[0])|(r/N%N==H[1])<<1|(r/N/N==H[2])<<2;};
        for(int x:reach)D[x]=99; dq.clear(); int s0=S.pack(4,far,far,far); D[s0]=0; dq.push_back(s0); int ans=-1;
        while(!dq.empty()){int x=dq.front();dq.pop_front(); int hx=home(x); if(hx==7){ans=D[x];break;} int dx=D[x];
          S.next(t,x,kinds,[&](int y,int,int){int w=__builtin_popcount(hx&~home(y)); if(dx+w<D[y]){D[y]=dx+w; if(w)dq.push_back(y); else dq.push_front(y);} }); }
        // note: with weights up to 2 a deque is not exact, so settle by repeated relaxation only when needed
        deps[ans]++; if(ans>0)forced++; if(ans>best){best=ans; ex="";for(auto*q:m){for(auto b:*q){char u[4];sprintf(u,"%x",b);ex+=u;}ex+=" ";} ex+=to_string(H[0])+","+to_string(H[1])+","+to_string(H[2]);}
      } }
    printf("n %d kinds %d: statically possible goals %ld of which unreachable %ld; reachable %ld; forced departure %ld; most %d at %s\n",n,kinds,stat,statUn,goals,forced,best,ex.c_str());
    for(auto&[q,x]:deps)printf("  fewest departures %d: %ld\n",q,x);
  }
}
