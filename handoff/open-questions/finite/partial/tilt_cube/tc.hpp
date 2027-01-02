// Independent model of the tilt cube. Side = 2*axis + sign. Maze a uses columns along a+1, rows along a+2.
#include <bits/stdc++.h>
using namespace std;
typedef vector<unsigned char> Maze; // mask per cell of OPEN local directions: 0 col-,1 col+,2 row-,3 row+
struct Cube{
  int n,N;
  Cube(int n):n(n),N(n*n){}
  static int ax(int s){return s>>1;}
  static int loc(int a,int s){ return ax(s)==(a+1)%3 ? (s&1) : 2+(s&1);} // local direction of side s in maze a
  int step(int c,int l)const{ return c+(l<2?(l&1?1:-1):(l&1?n:-n)); }
  int slide(const Maze&m,int c,int l)const{ while(m[c]>>l&1) c=step(c,l); return c; }
  int roll(const Maze&m,int a,int c,int d,int e)const{
    if(ax(e)==a) return c;
    if(ax(d)==a) return slide(m,c,loc(a,e));
    int D=loc(a,d),E=loc(a,e);
    for(;;){ if(m[c]>>D&1) c=step(c,D); else if(m[c]>>E&1) c=step(c,E); else return c; }
  }
};
struct Tables{ // T[d][e][c]
  vector<unsigned char> t; int N;
  Tables(){} 
  Tables(const Cube&Q,const Maze&m,int a):t(36*Q.N),N(Q.N){
    for(int d=0;d<6;d++)for(int e=0;e<6;e++)if(d>>1!=e>>1)for(int c=0;c<N;c++) t[(d*6+e)*N+c]=Q.roll(m,a,c,d,e);
  }
  int operator()(int d,int e,int c)const{return t[(d*6+e)*N+c];}
};
inline vector<Maze> trees(int n){ // every spanning tree of the n by n grid
  int N=n*n; vector<array<int,3>> E; for(int c=0;c<N;c++){ if(c%n<n-1)E.push_back({c,c+1,0}); if(c<N-n)E.push_back({c,c+n,1}); }
  vector<Maze> out; vector<int> comp(N); iota(comp.begin(),comp.end(),0); Maze m(N,0);
  function<void(int,int,vector<int>)> go=[&](int i,int k,vector<int> r){
    if(k==N-1){ out.push_back(m); return; }
    if((int)E.size()-i<N-1-k) return;
    auto[u,v,w]=E[i];
    if(r[u]!=r[v]){ auto q=r; for(int&x:q) if(x==r[v]) x=r[u]; 
      m[u]|= w?8:2; m[v]|= w?4:1; go(i+1,k+1,q); m[u]&=~(w?8:2); m[v]&=~(w?4:1); }
    go(i+1,k,r);
  };
  go(0,0,comp); return out;
}
// kinds bit0 tip, bit1 deep lean, bit2 light lean
struct Solver{
  int N,tot; vector<int> dist; vector<int> q;
  Solver(int N):N(N),tot(6*N*N*N),dist(tot,-1){q.reserve(tot);}
  int pack(int s,int a,int b,int c)const{return s+6*(a+N*(b+N*c));}
  template<class F> void next(const Tables*T,int k,int kinds,F f)const{
    int s=k%6,r=k/6,p[3]={r%N,r/N%N,r/N/N};
    for(int e=0;e<6;e++) if(e>>1!=s>>1){
      int x=T[0](s,e,p[0]),y=T[1](s,e,p[1]),z=T[2](s,e,p[2]);
      if(kinds&1) f(pack(e,x,y,z),e,0);
      if(kinds&2) f(pack(s,x,y,z),e,1);
      if(kinds&4){ int fr=3-(s>>1)-(e>>1); int w[3]={p[0],p[1],p[2]}; w[fr]=fr==0?x:fr==1?y:z; f(pack(s,w[0],w[1],w[2]),e,2);}
    }
  }
  void bfs(const Tables*T,int st,int kinds){
    for(int k:q) dist[k]=-1; q.clear(); dist[st]=0; q.push_back(st);
    for(size_t i=0;i<q.size();i++){ int k=q[i],d=dist[k]+1; next(T,k,kinds,[&](int j,int,int){ if(dist[j]<0){dist[j]=d;q.push_back(j);} }); }
  }
};
