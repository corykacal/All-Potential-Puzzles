// Turning and sliding together: does a motion join two poses of loose polyhedral parts?
// See research/universal/certified_turns.md for the method and the proofs, turns.py for the
// file format and for the checker that repeats every step in exact arithmetic.
//
//   turns FILE        FILE is written by turns.py
//
// A cell is a box in (rotation, position) space with a list of chosen separating features.
// Its outer polytope contains every legal pose of the box that is separated in the chosen way.
// Cells are refined only along the cheapest chain from start to goal until the chain is a real
// motion or no chain is left.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
#ifndef LOOSE
#define LOOSE 1
#endif
const int ML=LOOSE, DM=6*ML;
typedef array<double,3> V3;
static inline double dot(const V3&a,const V3&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
static inline V3 cross(const V3&a,const V3&b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
static inline V3 operator-(const V3&a,const V3&b){return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};}
static inline V3 operator+(const V3&a,const V3&b){return {a[0]+b[0],a[1]+b[1],a[2]+b[2]};}
static inline V3 operator*(double s,const V3&b){return {s*b[0],s*b[1],s*b[2]};}
static inline double norm(const V3&a){return sqrt(dot(a,a));}

struct Face{V3 n;double c,raw;};                       // outward unit normal, offset in mm, length of the integer normal
struct Edge{int a,b,f1,f2;V3 d;double len;bool blunt;};  // blunt: the two outward normals are at most a right angle apart
struct Piece{int part;vector<V3> v;vector<Face> f;vector<Edge> e;vector<vector<int>> nb;bool box;V3 mid;double rad;V3 blo,bhi;};
struct Part{string name;int L;double rad;};
struct Pair{int A,B,i,j;};                              // pieces A of part i and B of part j, j is always loose
static vector<Part> parts;static vector<Piece> pieces;static vector<Pair> pairs;
static int NL=0,D=0;

// ---------- cells
struct Feat{int pair;short t,x,y,s;                    // t=0 face x of A, 1 face x of B, 2 edge x of A with edge y of B, sign s
  bool operator==(const Feat&o)const{return pair==o.pair&&t==o.t&&x==o.x&&y==o.y&&s==o.s;}};
struct Cell{array<int,ML> ch;array<double,DM> lo,hi;};
typedef array<double,DM> Vec;
static inline int comp(int c,int r){return r<c?r:r+1;} // quaternion component of rotation coordinate r in chart c
static inline int slotOf(int c,int q){return q<c?q:q-1;}

// Common part of two cells in the coordinates of a. Different charts meet where both chart components are +-1.
static void meet(const Cell&a,const Cell&b,vector<Cell>&out){
  out.clear();Cell c=a;
  function<void(int)> go=[&](int L){
    if(L==NL){out.push_back(c);return;}
    for(int k=3;k<6;k++){int q=6*L+k;c.lo[q]=max(a.lo[q],b.lo[q]);c.hi[q]=min(a.hi[q],b.hi[q]);if(c.lo[q]>c.hi[q])return;}
    int ka=a.ch[L],kb=b.ch[L];
    if(ka==kb){for(int k=0;k<3;k++){int q=6*L+k;c.lo[q]=max(a.lo[q],b.lo[q]);c.hi[q]=min(a.hi[q],b.hi[q]);if(c.lo[q]>c.hi[q])return;}go(L+1);return;}
    for(int s=-1;s<=1;s+=2){
      int qa=6*L+slotOf(ka,kb),qb=6*L+slotOf(kb,ka);
      if(a.lo[qa]>s||a.hi[qa]<s||b.lo[qb]>s||b.hi[qb]<s)continue;
      c.lo[qa]=c.hi[qa]=s;bool ok=true;
      for(int r=0;r<3&&ok;r++){int m=comp(ka,r);if(m==kb)continue;int q=6*L+r,p=6*L+slotOf(kb,m);
        double l=s>0?b.lo[p]:-b.hi[p],h=s>0?b.hi[p]:-b.lo[p];c.lo[q]=max(a.lo[q],l);c.hi[q]=min(a.hi[q],h);if(c.lo[q]>c.hi[q])ok=false;}
      if(ok)go(L+1);
    }
  };
  go(0);
}
static Vec toChart(const Vec&z,const array<int,ML>&from,const array<int,ML>&to){
  Vec r=z;for(int L=0;L<NL;L++)if(from[L]!=to[L]){double q[4];q[from[L]]=1;for(int k=0;k<3;k++)q[comp(from[L],k)]=z[6*L+k];
    double d=q[to[L]];for(int k=0;k<3;k++)r[6*L+k]=q[comp(to[L],k)]/d;}
  return r;
}

// ---------- polynomials on a cell. Every row is quadratic in the rotation coordinates of each part and linear in the shifts.
// Monomials of one rotation: 1, u1,u2,u3, u1^2,u2^2,u3^2, u1u2,u1u3,u2u3 with u in [-1,1].
static const int MV[10][2]={{-1,-1},{0,-1},{1,-1},{2,-1},{0,0},{1,1},{2,2},{0,1},{0,2},{1,2}};
typedef array<double,10> P10;
static P10 mul1(const double*a,const double*b){ // product of two linear forms (1,u1,u2,u3)
  P10 r;r[0]=a[0]*b[0];for(int k=1;k<4;k++){r[k]=a[0]*b[k]+a[k]*b[0];r[k+3]=a[k]*b[k];}
  r[7]=a[1]*b[2]+a[2]*b[1];r[8]=a[1]*b[3]+a[3]*b[1];r[9]=a[2]*b[3]+a[3]*b[2];return r;}
struct Layout{int ni,nj,nt,sz;vector<int> deg;vector<array<int,5>> var;vector<char> even;}; // variable slots 0..5 part i, 6..11 part j
static Layout lay[2];
static void makeLayouts(){
  for(int g=0;g<2;g++){Layout&l=lay[g];l.ni=g?10:1;l.nj=10;l.nt=g?7:4;l.sz=l.ni*l.nj*l.nt;
    for(int a=0;a<l.ni;a++)for(int b=0;b<l.nj;b++)for(int t=0;t<l.nt;t++){
      array<int,5> v;v.fill(-1);int n=0;
      for(int k=0;k<2;k++)if(MV[a][k]>=0)v[n++]=MV[a][k];
      for(int k=0;k<2;k++)if(MV[b][k]>=0)v[n++]=6+MV[b][k];
      bool ev=n>0&&t==0&&(a==0||(a>=4&&a<7))&&(b==0||(b>=4&&b<7));
      if(t){int q=g?(t<4?3+t-1:9+t-4):9+t-1;v[n++]=q;}
      l.deg.push_back(n);l.var.push_back(v);l.even.push_back(ev);}
  }
}
struct Base{bool done=false,xdone=false;const Layout*l;vector<double> R[3][3],U[3],V[3],X[3][3],S;int map[12];};
struct RowId{Feat f;short kind,v;double K;};           // kind 0 main, 1 support of A, 2 support of B, 3..6 cut for near parallel edges
struct Row{double g[DM];double p0,lo,hi,sc;RowId id;double w[DM];};

struct Eval{
  Cell c;double m[DM],h[DM];P10 M[ML][3][3],S[ML];vector<Base> base; // base by pair of parts
  static int key(int i,int j){return i*(int)parts.size()+j;}
  Eval(const Cell&cell):c(cell){
    for(int k=0;k<D;k++){m[k]=(c.lo[k]+c.hi[k])/2;h[k]=max(0.0,max(c.hi[k]-m[k],m[k]-c.lo[k]));}
    for(int L=0;L<NL;L++){double q[4][4];memset(q,0,sizeof q);q[c.ch[L]][0]=1;
      for(int r=0;r<3;r++){int k=comp(c.ch[L],r);q[k][0]=m[6*L+r];q[k][1+r]=h[6*L+r];}
      P10 s[4][4];for(int a=0;a<4;a++)for(int b=a;b<4;b++)s[a][b]=s[b][a]=mul1(q[a],q[b]);
      for(int k=0;k<10;k++){
        double a=s[0][0][k],b=s[1][1][k],d=s[2][2][k],e=s[3][3][k];S[L][k]=a+b+d+e;
        M[L][0][0][k]=a+b-d-e;M[L][1][1][k]=a-b+d-e;M[L][2][2][k]=a-b-d+e;
        M[L][0][1][k]=2*(s[1][2][k]-s[0][3][k]);M[L][1][0][k]=2*(s[1][2][k]+s[0][3][k]);
        M[L][0][2][k]=2*(s[1][3][k]+s[0][2][k]);M[L][2][0][k]=2*(s[1][3][k]-s[0][2][k]);
        M[L][1][2][k]=2*(s[2][3][k]-s[0][1][k]);M[L][2][1][k]=2*(s[2][3][k]+s[0][1][k]);}
    }
    base.resize(parts.size()*parts.size());
  }
  Base&get(int i,int j,bool needX){
    Base&b=base[key(i,j)];int Li=parts[i].L,Lj=parts[j].L;
    const Layout&l=lay[Li>=0];
    static P10 one[3][3],oneS;static bool init=false;
    if(!init){init=true;for(int a=0;a<3;a++)for(int d=0;d<3;d++){one[a][d].fill(0);one[a][d][0]=a==d;}oneS.fill(0);oneS[0]=1;}
    const P10 (*Mi)[3]=Li>=0?M[Li]:one;const P10&Si=Li>=0?S[Li]:oneS;const P10 (*Mj)[3]=M[Lj];const P10&Sj=S[Lj];
    double td[3][7];                                    // t_j - t_i as a linear form
    for(int c0=0;c0<3;c0++){for(int k=0;k<7;k++)td[c0][k]=0;td[c0][0]=m[6*Lj+3+c0]-(Li>=0?m[6*Li+3+c0]:0);
      if(Li>=0){td[c0][1+c0]=-h[6*Li+3+c0];td[c0][4+c0]=h[6*Lj+3+c0];}else td[c0][1+c0]=h[6*Lj+3+c0];}
    if(!b.done){b.done=true;b.l=&l;for(int k=0;k<6;k++){b.map[k]=Li>=0?6*Li+k:-1;b.map[6+k]=6*Lj+k;}
      for(int a=0;a<3;a++)for(int d=0;d<3;d++){auto&r=b.R[a][d];r.assign(l.sz,0);
        for(int x=0;x<l.ni;x++)for(int y=0;y<10;y++){double v=0;for(int k=0;k<3;k++)v+=Mi[k][a][x]*Mj[k][d][y];r[(x*10+y)*l.nt]=v;}}
      b.S.assign(l.sz,0);for(int x=0;x<l.ni;x++)for(int y=0;y<10;y++)b.S[(x*10+y)*l.nt]=Si[x]*Sj[y];
      for(int a=0;a<3;a++){b.U[a].assign(l.sz,0);b.V[a].assign(l.sz,0);
        for(int k=0;k<3;k++)for(int x=0;x<l.ni;x++)for(int y=0;y<10;y++){double u=Mi[k][a][x]*Sj[y],v=Si[x]*Mj[k][a][y];
          for(int t=0;t<l.nt;t++){b.U[a][(x*10+y)*l.nt+t]+=u*td[k][t];b.V[a][(x*10+y)*l.nt+t]+=v*td[k][t];}}}
    }
    if(needX&&!b.xdone){b.xdone=true;static const int E[6][4]={{0,1,2,1},{1,2,0,1},{2,0,1,1},{0,2,1,-1},{2,1,0,-1},{1,0,2,-1}};
      for(int a=0;a<3;a++)for(int d=0;d<3;d++){auto&r=b.X[a][d];r.assign(l.sz,0);
        for(auto&e:E)for(int x=0;x<l.ni;x++)for(int y=0;y<10;y++){double u=e[3]*Mi[e[0]][a][x]*Mj[e[1]][d][y];if(u!=0)for(int t=0;t<l.nt;t++)r[(x*10+y)*l.nt+t]+=u*td[e[2]][t];}}
    }
    return b;
  }
  static void ax(vector<double>&r,double s,const vector<double>&p){if(s!=0){double*a=r.data();const double*b=p.data();int n=(int)r.size();for(int k=0;k<n;k++)a[k]+=s*b[k];}}
  // linear part and range of the rest
  void reduce(const Base&b,const vector<double>&p,double sc,Row&r){
    const Layout&l=*b.l;for(int k=0;k<D;k++)r.g[k]=r.w[k]=0;r.p0=p[0]*sc;double lo=0,hi=0;
    for(int k=1;k<l.sz;k++){double v=p[k];if(v==0)continue;v*=sc;int d=l.deg[k];
      if(d==1)r.g[b.map[l.var[k][0]]]+=v;
      else{if(l.even[k]){if(v>0)hi+=v;else lo+=v;}else{hi+=fabs(v);lo-=fabs(v);}
        for(int q=0;q<d;q++)r.w[b.map[l.var[k][q]]]+=fabs(v)/d;}}
    double pad=1e-12*(1+fabs(r.p0));r.lo=lo-pad;r.hi=hi+pad;r.sc=sc;
  }
  void range(const Base&b,const vector<double>&p,double&lo,double&hi){Row r;reduce(b,p,1,r);double s=0;for(int k=0;k<D;k++)s+=fabs(r.g[k]);lo=r.p0-s+r.lo;hi=r.p0+s+r.hi;}
  // n.(pose of B's point v in A's frame) - c, times |q|^2
  Row faceA(const Pair&p,const V3&n,double c0,const V3&v){
    Base&b=get(p.i,p.j,false);vector<double> q(b.l->sz,0);
    for(int a=0;a<3;a++)if(n[a]!=0){for(int d=0;d<3;d++)ax(q,n[a]*v[d],b.R[a][d]);ax(q,n[a],b.U[a]);}ax(q,-c0,b.S);
    Row r;reduce(b,q,1/b.S[0],r);return r;}
  Row faceB(const Pair&p,const V3&n,double c0,const V3&v){
    Base&b=get(p.i,p.j,false);vector<double> q(b.l->sz,0);
    for(int d=0;d<3;d++)if(n[d]!=0){for(int a=0;a<3;a++)ax(q,v[a]*n[d],b.R[a][d]);ax(q,-n[d],b.V[d]);}ax(q,-c0,b.S);
    Row r;reduce(b,q,1/b.S[0],r);return r;}
  double cutSize(const Pair&p,const Edge&e,const Edge&f){ // bound K: the two edges are within K of each other if only they separate
    const Piece&A=pieces[p.A],&B=pieces[p.B];Base&b=get(p.i,p.j,false);
    if(!e.blunt&&!f.blunt)return 1e9;
    V3 x=(1/e.len)*e.d,y=(1/f.len)*f.d;vector<double> q(b.l->sz,0);for(int a=0;a<3;a++)for(int d=0;d<3;d++)ax(q,x[a]*y[d],b.R[a][d]);
    double l1,h1,l2,h2;range(b,q,l1,h1);if(l1<=0&&h1>=0)return 1e9;
    vector<double> w=b.S;ax(w,l1>0?-1:1,q);range(b,w,l1,h1);range(b,b.S,l2,h2);double chord=sqrt(max(0.0,2*h1/max(l2,1e-9)));
    V3 bm=0.5*(B.v[f.a]+B.v[f.b]);double rb=0;for(auto&v:B.v)rb=max(rb,norm(v-bm));
    double s=0;for(int a=0;a<3;a++){vector<double> u=b.U[a];for(int d=0;d<3;d++)ax(u,bm[d],b.R[a][d]);range(b,u,l1,h1);
      double lo=min(l1/l2,l1/h2),hi=max(h1/l2,h1/h2),t=max(hi-A.blo[a],A.bhi[a]-lo);if(A.box)t=min(t,rb+A.bhi[a]-A.blo[a]);s+=t*t;}
    return 1.4142135624*chord*max(rb,sqrt(s))*(1+1e-9)+1e-9;
  }
  void rows(const Feat&f,vector<Row>&out,bool cuts=true){
    const Pair&p=pairs[f.pair];const Piece&A=pieces[p.A],&B=pieces[p.B];
    auto put=[&](Row r,int kind,int v,double K=0){r.id={f,(short)kind,(short)v,K};out.push_back(r);};
    if(f.t==0){const Face&F=A.f[f.x];for(size_t k=0;k<B.v.size();k++)put(faceA(p,F.n,F.c,B.v[k]),0,k);return;}
    if(f.t==1){const Face&F=B.f[f.x];for(size_t k=0;k<A.v.size();k++)put(faceB(p,F.n,F.c,A.v[k]),0,k);return;}
    Base&b=get(p.i,p.j,true);const Edge&e=A.e[f.x],&g=B.e[f.y];V3 x=(1/e.len)*e.d,y=(1/g.len)*g.d;double s=f.s;
    // size of the cross product at the middle and over the cell
    double N0=0,cs=0;for(int a=0;a<3;a++)for(int d=0;d<3;d++)cs+=x[a]*y[d]*b.R[a][d][0];cs/=b.S[0];N0=sqrt(max(0.0,1-cs*cs));
    double w=0;for(int L=0;L<NL;L++)if(L==parts[p.i].L||L==parts[p.j].L)for(int k=0;k<3;k++)w+=2*h[6*L+k];
    double sc=1/b.S[0]/max(N0,min(1.0,w)+1e-6);int sz=b.l->sz;
    {vector<double> q(sz,0);V3 u=cross(y,B.v[g.a]),t=cross(x,A.v[e.a]);
      for(int a=0;a<3;a++)for(int d=0;d<3;d++){ax(q,s*(x[a]*u[d]+t[a]*y[d]),b.R[a][d]);ax(q,s*x[a]*y[d],b.X[a][d]);}
      Row r;reduce(b,q,sc,r);put(r,0,0);}
    for(int v:A.nb[e.a])if(v!=e.b){vector<double> q(sz,0);V3 t=cross(A.v[e.a]-A.v[v],x);for(int a=0;a<3;a++)for(int d=0;d<3;d++)ax(q,s*t[a]*y[d],b.R[a][d]);Row r;reduce(b,q,sc,r);put(r,1,v);}
    for(int v:B.nb[g.a])if(v!=g.b){vector<double> q(sz,0);V3 t=cross(y,B.v[v]-B.v[g.a]);for(int a=0;a<3;a++)for(int d=0;d<3;d++)ax(q,s*x[a]*t[d],b.R[a][d]);Row r;reduce(b,q,sc,r);put(r,2,v);}
    if(cuts){double K=cutSize(p,e,g);if(K<1e8){V3 bm=0.5*(B.v[g.a]+B.v[g.b]);
      for(int k=0;k<2;k++){const Face&F=A.f[k?e.f2:e.f1];Row r=faceA(p,F.n,F.c,bm),q=r; // |n.(b_m-a_e)| <= K
        double l,hh;range(b,b.S,l,hh);double Kn=K*hh/b.S[0];
        r.p0+=Kn;put(r,3+k,0,K);for(int j=0;j<D;j++)q.g[j]=-q.g[j];q.p0=-q.p0+Kn;swap(q.lo,q.hi);q.lo=-q.lo;q.hi=-q.hi;put(q,5+k,0,K);}}}
  }
};

// ---------- linear programs, solved on the dual side: min cost.x, Ax=b, x>=0 by the revised simplex method
struct LP{
  int n,m;vector<double> A,c;vector<double> Bi;vector<int> bas;vector<double> xb;double obj;vector<double> pi;int iters=0;
  void init(int n_){n=n_;m=0;A.clear();c.clear();}
  int add(const double*col,double cost){A.insert(A.end(),col,col+n);c.push_back(cost);return m++;}
  // returns 0 optimal, 1 stopped because the objective fell below stop, 2 unbounded, 3 gave up
  int solve(double stop){
    pi.resize(n);vector<double> d(n);int bland=0;
    for(int it=0;it<2000;it++){iters++;
      for(int k=0;k<n;k++){double s=0;for(int r=0;r<n;r++)s+=c[bas[r]]*Bi[r*n+k];pi[k]=s;}
      obj=0;for(int r=0;r<n;r++)obj+=c[bas[r]]*xb[r];if(obj<stop)return 1;
      int q=-1;double best=-1e-9;
      for(int j=0;j<m;j++){double s=c[j];const double*a=&A[j*n];for(int k=0;k<n;k++)s-=pi[k]*a[k];if(s<best){best=s;q=j;if(bland>60)break;}}
      if(q<0)return 0;
      const double*a=&A[q*n];for(int r=0;r<n;r++){double s=0;for(int k=0;k<n;k++)s+=Bi[r*n+k]*a[k];d[r]=s;}
      int o=-1;double t=1e300;for(int r=0;r<n;r++)if(d[r]>1e-10){double v=max(0.0,xb[r])/d[r];if(v<t-1e-13||(v<t+1e-13&&o>=0&&(bland>60?bas[r]<bas[o]:d[r]>d[o]))){t=v;o=r;}}
      if(o<0)return 2;
      if(t<1e-13)bland++;else bland=0;
      double f=1/d[o];for(int k=0;k<n;k++)Bi[o*n+k]*=f;for(int r=0;r<n;r++)if(r!=o&&d[r]!=0){double g=d[r];for(int k=0;k<n;k++)Bi[r*n+k]-=g*Bi[o*n+k];xb[r]-=t*g;}
      xb[o]=t;bas[o]=q;}
    return 3;
  }
};
static long nLP=0,nEval=0;
const double TOL=1e-7;
// Largest common slack of the rows over the unit box. below -TOL means empty. u is the maximiser, y the multipliers.
static double slack(const vector<Row>&R,bool inner,double*u,vector<double>*y,double stop=-TOL){
  nLP++;if(R.empty()){for(int k=0;k<D;k++)u[k]=0;return 1e9;}
  static thread_local LP lp;int n=D+1;lp.init(n);double col[DM+1];
  for(auto&r:R){for(int k=0;k<D;k++)col[k]=r.g[k];col[D]=1;lp.add(col,r.p0+(inner?r.lo:r.hi));}
  for(int k=0;k<D;k++)for(int s=-1;s<=1;s+=2){for(int j=0;j<n;j++)col[j]=0;col[k]=s;lp.add(col,1);}
  // start: the row with the least value at the middle, box columns take up its gradient
  int b0=0;for(size_t j=1;j<R.size();j++)if(lp.c[j]<lp.c[b0])b0=j;int m=R.size();
  lp.bas.assign(n,0);lp.xb.assign(n,0);lp.Bi.assign(n*n,0);
  for(int k=0;k<D;k++){double g=R[b0].g[k];int s=g>0?-1:1;lp.bas[k]=m+2*k+(s>0);lp.xb[k]=fabs(g);lp.Bi[k*n+k]=s;lp.Bi[k*n+D]=-s*g;}
  lp.bas[D]=b0;lp.xb[D]=1;lp.Bi[D*n+D]=1;
  int st=lp.solve(stop);if(st==3){fprintf(stderr,"lp gave up\n");for(int k=0;k<D;k++)u[k]=0;return 0;}
  for(int k=0;k<D;k++)u[k]=max(-1.0,min(1.0,-lp.pi[k]));
  if(y){y->assign(m,0);for(int r=0;r<n;r++)if(lp.bas[r]<m)(*y)[lp.bas[r]]+=max(0.0,lp.xb[r]);}
  return lp.obj;
}
// Largest value of obj.u + c0 over the polytope (rows assumed consistent); stops early below stop.
static double maxi(const vector<Row>&R,const double*o,double c0,double*u,double stop=-1e300){
  nLP++;static thread_local LP lp;int n=D;lp.init(n);double col[DM];
  for(auto&r:R){for(int k=0;k<D;k++)col[k]=-r.g[k];lp.add(col,r.p0+r.hi);}
  for(int k=0;k<D;k++)for(int s=-1;s<=1;s+=2){for(int j=0;j<n;j++)col[j]=0;col[k]=s;lp.add(col,1);}
  int m=R.size();lp.bas.assign(n,0);lp.xb.assign(n,0);lp.Bi.assign(n*n,0);
  for(int k=0;k<D;k++){int s=o[k]>=0?1:-1;lp.bas[k]=m+2*k+(s>0);lp.xb[k]=fabs(o[k]);lp.Bi[k*n+k]=s;}
  int st=lp.solve(stop-c0);if(u)for(int k=0;k<D;k++)u[k]=max(-1.0,min(1.0,lp.pi[k]));
  if(st==2)return -1e300;if(st==3)return 1e300;return lp.obj+c0;
}

// ---------- exact-enough separation at one pose, for guiding the search
struct Pose{double R[3][3];V3 t;};
static Pose poseOf(const array<int,ML>&ch,const Vec&z,int L){
  double q[4];q[ch[L]]=1;for(int r=0;r<3;r++)q[comp(ch[L],r)]=z[6*L+r];double s=0;for(double v:q)s+=v*v;double a=q[0],b=q[1],c=q[2],d=q[3];
  Pose p={{{(a*a+b*b-c*c-d*d)/s,2*(b*c-a*d)/s,2*(b*d+a*c)/s},{2*(b*c+a*d)/s,(a*a-b*b+c*c-d*d)/s,2*(c*d-a*b)/s},{2*(b*d-a*c)/s,2*(c*d+a*b)/s,(a*a-b*b-c*c+d*d)/s}},{z[6*L+3],z[6*L+4],z[6*L+5]}};return p;}
static Pose still(){return {{{1,0,0},{0,1,0},{0,0,1}},{0,0,0}};}
static inline V3 app(const Pose&p,const V3&v){V3 r;for(int i=0;i<3;i++)r[i]=p.R[i][0]*v[0]+p.R[i][1]*v[1]+p.R[i][2]*v[2]+p.t[i];return r;}
static inline V3 rot(const Pose&p,const V3&v){V3 r;for(int i=0;i<3;i++)r[i]=p.R[i][0]*v[0]+p.R[i][1]*v[1]+p.R[i][2]*v[2];return r;}
// separation of pieces A and B, positive when apart, a lower bound when far away; *val gets the separation along each face
static double separation(const Pair&p,const Pose*ps,double far=0,vector<double>*val=nullptr){
  nEval++;const Piece&A=pieces[p.A],&B=pieces[p.B];const Pose&a=ps[p.i],&b=ps[p.j];
  double d=norm(app(a,A.mid)-app(b,B.mid))-A.rad-B.rad;if(d>far&&!val)return d;
  V3 va[64],vb[64];int na=A.v.size(),nb=B.v.size();for(int k=0;k<na;k++)va[k]=app(a,A.v[k]);for(int k=0;k<nb;k++)vb[k]=app(b,B.v[k]);
  double best=-1e300;if(val)val->clear();
  for(auto&f:A.f){V3 n=rot(a,f.n);double c=f.c+dot(n,a.t),m=1e300;for(int k=0;k<nb;k++)m=min(m,dot(n,vb[k]));best=max(best,m-c);if(val)val->push_back(m-c);}
  for(auto&f:B.f){V3 n=rot(b,f.n);double c=f.c+dot(n,b.t),m=1e300;for(int k=0;k<na;k++)m=min(m,dot(n,va[k]));best=max(best,m-c);if(val)val->push_back(m-c);}
  if(best>far&&!val)return best;
  static thread_local vector<V3> ea,eb;ea.clear();eb.clear();
  auto dirs=[](const Piece&P,const Pose&q,vector<V3>&o){for(auto&e:P.e){V3 d=(1/e.len)*rot(q,e.d);bool dup=false;for(auto&x:o)if(norm(cross(x,d))<1e-9){dup=true;break;}if(!dup)o.push_back(d);}};
  dirs(A,a,ea);dirs(B,b,eb);
  for(auto&x:ea)for(auto&y:eb){V3 n=cross(x,y);double l=norm(n);if(l<1e-7)continue;n=(1/l)*n;double a0=1e300,a1=-1e300,b0=1e300,b1=-1e300;
    for(int k=0;k<na;k++){double v=dot(n,va[k]);a0=min(a0,v);a1=max(a1,v);}for(int k=0;k<nb;k++){double v=dot(n,vb[k]);b0=min(b0,v);b1=max(b1,v);}
    best=max(best,max(b0-a1,a0-b1));}
  return best;
}

// ---------- the map
struct Link{int to;Vec z;double cost;};
struct Node{Cell c,c0;vector<Feat> lab;vector<Link> links;bool alive=true;int op=0;vector<int> kids;int axis=-1;double at=0;int pair=-1;vector<Feat> opts;vector<int> J;bool fix=false;vector<int> todo;};
static vector<Node> nodes;static Cell startCell;static vector<Cell> goals;static int startId;static vector<int> goalIds;
static double maxTime=60;static long maxNodes=200000;static bool wantCert=false,verbose=false;static double MINERR=0.01;static double NEED=-1e-7; // room a motion must keep while it is searched for
static chrono::steady_clock::time_point T0;static double now(){return chrono::duration<double>(chrono::steady_clock::now()-T0).count();}

static void allRows(Eval&e,const vector<Feat>&l,vector<Row>&R){R.clear();for(auto&f:l)e.rows(f,R);}
static void poses(const array<int,ML>&ch,const Vec&z,vector<Pose>&ps){ps.assign(parts.size(),still());for(size_t k=0;k<parts.size();k++)if(parts[k].L>=0)ps[k]=poseOf(ch,z,parts[k].L);}
static double worstAt(const array<int,ML>&ch,const Vec&z,int*who=nullptr){
  static vector<Pose> ps;poses(ch,z,ps);double w=1e300;for(size_t k=0;k<pairs.size();k++){double s=separation(pairs[k],ps.data());if(s<w){w=s;if(who)*who=k;}}return w;}
static Vec global(const Eval&e,const double*u){Vec z;for(int k=0;k<D;k++){z[k]=e.m[k]+e.h[k]*u[k];z[k]=max(e.c.lo[k],min(e.c.hi[k],z[k]));}return z;}
static double snap(double v,int k,bool up){double g=(k%6<3)?1073741824.0:1048576.0;return (up?ceil(v*g):floor(v*g))/g;} // short numbers keep the exact check fast

// Shrinks the box of a cell to its outer polytope. false when nothing is left.
static bool tighten(Node&X){
  if(X.lab.empty())return true;
  for(int pass=0;pass<4;pass++){
    Eval e(X.c);vector<Row> R;allRows(e,X.lab,R);double u[DM];if(slack(R,false,u,nullptr)<-TOL)return false;
    double lo[DM],hi[DM];bool big=false;double o[DM],w[DM];for(int k=0;k<D;k++)lo[k]=hi[k]=u[k];
    Cell c=X.c;
    for(int k=0;k<D;k++)for(int s=-1;s<=1;s+=2){if(e.h[k]==0||(s>0?hi[k]>0.97:lo[k]<-0.97))continue;
      for(int j=0;j<D;j++)o[j]=0;o[k]=s;double v=maxi(R,o,0,w);if(v<-1e200)return false;for(int j=0;j<D;j++){lo[j]=min(lo[j],w[j]);hi[j]=max(hi[j],w[j]);}
      if(v<0.97){double b=e.m[k]+e.h[k]*s*(v+1e-4)+s*1e-7;if(s>0)c.hi[k]=min(c.hi[k],snap(b,k,true));else c.lo[k]=max(c.lo[k],snap(b,k,false));if(v<0.6)big=true;}}
    for(int k=0;k<D;k++)if(c.lo[k]>c.hi[k])return false;
    X.c=c;if(!big)break;
  }
  return true;
}
static bool boxKills(const vector<Row>&R,size_t from){for(size_t k=from;k<R.size();k++){double s=R[k].p0+R[k].hi;for(int j=0;j<D;j++)s+=fabs(R[k].g[j]);if(s<-TOL)return true;}return false;}
static long nMeet=0,nQuick=0;static int POLICY=0;
static bool connect(int a,int b){
  static vector<Cell> cs;meet(nodes[a].c,nodes[b].c,cs);bool any=false;
  for(auto&c:cs){Eval e(c);vector<Feat> l=nodes[a].lab;for(auto&f:nodes[b].lab){bool dup=false;for(auto&g:l)if(g==f)dup=true;if(!dup)l.push_back(f);}
    vector<Row> R;allRows(e,l,R);nMeet++;if(boxKills(R,0)){nQuick++;continue;}double u[DM];if(slack(R,false,u,nullptr)<-TOL)continue;
    Vec z=global(e,u);double s=worstAt(c.ch,z),cost=0.05+(s<0?min(5.0,0.2-5*s):0);
    nodes[a].links.push_back({b,z,cost});nodes[b].links.push_back({a,toChart(z,c.ch,nodes[b].c.ch),cost});any=true;}
  return any;
}
static void unlink(int a){for(auto&l:nodes[a].links){auto&v=nodes[l.to].links;v.erase(remove_if(v.begin(),v.end(),[&](const Link&q){return q.to==a;}),v.end());}}
static void replace(int x,vector<int>&kids){
  vector<int> nb;for(auto&l:nodes[x].links)nb.push_back(l.to);sort(nb.begin(),nb.end());nb.erase(unique(nb.begin(),nb.end()),nb.end());
  unlink(x);nodes[x].links.clear();nodes[x].links.shrink_to_fit();nodes[x].alive=false;nodes[x].kids=kids;
  for(size_t i=0;i<kids.size();i++){if(!nodes[kids[i]].alive)continue;for(int y:nb)connect(kids[i],y);for(size_t j=0;j<i;j++)if(nodes[kids[j]].alive)connect(kids[i],kids[j]);}
}
// Faces of A that some corner of B may cross in this cell (or with the roles swapped).
static void crossed(Eval&e,const vector<Row>&R,const Pair&p,bool swap,const Vec&z,vector<int>&J){
  const Piece&A=pieces[swap?p.B:p.A],&B=pieces[swap?p.A:p.B];J.clear();static vector<Pose> ps;poses(e.c.ch,z,ps);
  const Pose&a=ps[swap?p.j:p.i],&b=ps[swap?p.i:p.j];
  for(size_t f=0;f<A.f.size();f++){V3 n=rot(a,A.f[f].n);double c=A.f[f].c+dot(n,a.t);bool out=false;
    for(auto&v:B.v)if(dot(n,app(b,v))-c>-1e-6){out=true;break;}
    for(size_t k=0;k<B.v.size()&&!out;k++){Row r=swap?e.faceB(p,A.f[f].n,A.f[f].c,B.v[k]):e.faceA(p,A.f[f].n,A.f[f].c,B.v[k]);
      double s=r.p0+r.hi;for(int q=0;q<D;q++)s+=fabs(r.g[q]);if(s<-TOL)continue;
      if(R.empty()||maxi(R,r.g,r.p0+r.hi,nullptr,-TOL)>=-TOL)out=true;}
    if(out)J.push_back(f);}
}
// The features that can separate a pair in this cell. J records the reduction: {side, faces...} or empty.
static vector<Feat> candidates(Eval&e,const vector<Row>&R,int pr,const Vec&z,vector<int>&J){
  const Pair&p=pairs[pr];const Piece&A=pieces[p.A],&B=pieces[p.B];vector<Feat> out;J.clear();
  auto mk=[&](int t,int x,int y,int s){Feat f;f.pair=pr;f.t=t;f.x=x;f.y=y;f.s=s;return f;};
  for(int side=0;side<2;side++){const Piece&Q=side?B:A,&O=side?A:B;vector<int> j;crossed(e,R,p,side,z,j);
    bool ok=j.size()<=1;int ed=-1;if(j.size()==2){V3 n=Q.f[j[0]].n,m=Q.f[j[1]].n;if(norm(n+m)<1e-12)ok=true;
      for(size_t k=0;k<Q.e.size();k++)if((Q.e[k].f1==j[0]&&Q.e[k].f2==j[1])||(Q.e[k].f1==j[1]&&Q.e[k].f2==j[0])){ok=true;ed=k;}}
    if(!ok)continue;
    for(int f:j)out.push_back(mk(side,f,0,0));
    if(ed>=0)for(size_t k=0;k<O.e.size();k++)for(int s=-1;s<=1;s+=2)out.push_back(side?mk(2,k,ed,s):mk(2,ed,k,s));
    J=j;J.insert(J.begin(),side);return out;}
  for(size_t k=0;k<A.f.size();k++)out.push_back(mk(0,k,0,0));
  for(size_t k=0;k<B.f.size();k++)out.push_back(mk(1,k,0,0));
  for(size_t a=0;a<A.e.size();a++)for(size_t b=0;b<B.e.size();b++)for(int s=-1;s<=1;s+=2)out.push_back(mk(2,a,b,s));
  return out;
}
// Gives every open pair that can only be apart in one way that feature, and drops pairs that are apart all over the
// cell. Returns the cell at the end of the chain, or a dead one.
static long nSettle=0;
static int settle(int x){
  bool again=true;
  while(again){again=false;
    Eval e(nodes[x].c);vector<Row> R;allRows(e,nodes[x].lab,R);size_t n0=R.size();vector<int> rest;vector<int> todo=nodes[x].todo;double v[DM];bool have=false;
    for(size_t i=0;i<todo.size();i++){int pr=todo[i];const Pair&p=pairs[pr];const Piece&A=pieces[p.A],&B=pieces[p.B];
      if(again){rest.push_back(pr);continue;}
      bool lab=false;for(auto&f:nodes[x].lab)if(f.pair==pr)lab=true;if(lab)continue;
      int open=0;bool free=false;vector<Row> Q;
      for(size_t t=0;t<A.f.size()+B.f.size()&&!free;t++){Q.clear();Feat f;f.pair=pr;f.t=t>=A.f.size();f.x=f.t?t-A.f.size():t;f.y=f.s=0;e.rows(f,Q);
        bool dead=false,all=true;for(auto&r:Q){double s=0;for(int k=0;k<D;k++)s+=fabs(r.g[k]);if(r.p0+r.hi+s<-TOL)dead=true;if(r.p0+r.lo-s<0)all=false;}
        if(all)free=true;if(!dead)open++;}
      if(free)continue;
      if(open>4){rest.push_back(pr);continue;}
      nSettle++;if(!have){have=true;if(slack(R,false,v,nullptr)<-TOL){nodes[x].alive=false;return x;}}
      Vec z=global(e,v);vector<int> J;vector<Feat> F=candidates(e,R,pr,z,J),live;
      if(J.empty()||F.size()>60){rest.push_back(pr);continue;}
      for(auto&f:F){R.resize(n0);e.rows(f,R);double u[DM];if(boxKills(R,n0)||slack(R,false,u,nullptr)<-TOL)continue;live.push_back(f);if(live.size()>1)break;}
      R.resize(n0);if(live.size()>1){rest.push_back(pr);continue;}
      Node n;nodes[x].op=2;nodes[x].pair=pr;nodes[x].J=J;nodes[x].opts=F;nodes[x].alive=false;nodes[x].kids.assign(F.size(),-1);
      if(live.empty())return x;
      n.c0=n.c=nodes[x].c;n.lab=nodes[x].lab;n.lab.push_back(live[0]);n.alive=tighten(n);int id=nodes.size();
      for(size_t k=0;k<F.size();k++)if(F[k]==live[0])nodes[x].kids[k]=id;
      again=true;x=id;nodes.push_back(n);if(!n.alive)return x;
    }
    nodes[x].todo=rest;
  }
  return x;
}
static int depthLimitHits=0;
static void split(int x,int axis){
  nodes[x].op=1;nodes[x].axis=axis;Cell c=nodes[x].c;double v=(c.lo[axis]+c.hi[axis])/2;v=snap(v,axis,false);if(v<=c.lo[axis]||v>=c.hi[axis])v=(c.lo[axis]+c.hi[axis])/2;nodes[x].at=v;
  vector<int> kids,top;for(int s=0;s<2;s++){Node n;n.c0=c;(s?n.c0.lo:n.c0.hi)[axis]=v;n.c=n.c0;n.lab=nodes[x].lab;n.todo=nodes[x].todo;n.alive=tighten(n);int id=nodes.size();nodes.push_back(n);top.push_back(id);kids.push_back(n.alive?settle(id):id);}
  replace(x,kids);nodes[x].kids=top;
}
// Refines cell x so that pose z, where pair pr overlaps, is removed or its neighbourhood gets smaller.
static void refine(int x,int pr,const Vec&z,double viol){
  Eval e(nodes[x].c);double u[DM];for(int k=0;k<D;k++)u[k]=e.h[k]>0?(z[k]-e.m[k])/e.h[k]:0;
  double w[DM]={0};
  auto blame=[&](const vector<Row>&R,size_t a,size_t b){ // errors of the rows that fail at z without the error allowance
    for(size_t k=a;k<b;k++){double v=R[k].p0;for(int j=0;j<D;j++)v+=R[k].g[j]*u[j];if(v<MINERR)for(int j=0;j<D;j++)w[j]+=R[k].w[j];}};
  const Feat*have=nullptr;for(auto&f:nodes[x].lab)if(f.pair==pr)have=&f;
  if(have){vector<Row> R;e.rows(*have,R);blame(R,0,R.size());}
  else{
    vector<Row> R;allRows(e,nodes[x].lab,R);size_t n0=R.size();vector<int> J;vector<Feat> F=candidates(e,R,pr,z,J),keep;bool kill=true;double err=0;
    vector<Row> Q;
    for(auto&f:F){Q.clear();e.rows(f,Q);if(boxKills(Q,0))continue;keep.push_back(f);bool cut=false;for(auto&r:Q){double v=r.p0+r.hi;for(int j=0;j<D;j++)v+=r.g[j]*u[j];if(v<-1e-9){cut=true;break;}}
      if(!cut){kill=false;blame(Q,0,Q.size());for(auto&r:Q)err=max(err,r.hi);}}
    if(kill||err<MINERR){
      nodes[x].op=2;nodes[x].pair=pr;nodes[x].J=J;nodes[x].opts=F;vector<int> kids,real;
      for(auto&f:F){bool k=false;for(auto&g:keep)if(g==f)k=true;if(!k){kids.push_back(-1);continue;}
        R.resize(n0);e.rows(f,R);double v[DM];if(slack(R,false,v,nullptr)<-TOL){kids.push_back(-1);continue;}
        Node n;n.c0=n.c=nodes[x].c;n.lab=nodes[x].lab;n.lab.push_back(f);n.todo=nodes[x].todo;n.alive=tighten(n);int id=nodes.size();nodes.push_back(n);kids.push_back(id);real.push_back(n.alive?settle(id):id);}
      replace(x,real);nodes[x].kids=kids;return;}
  }
  int axis=-1;double best=0;for(int k=0;k<D;k++)if(w[k]>best&&e.h[k]>1e-9){best=w[k];axis=k;}
  if(axis<0){for(int k=0;k<D;k++)if(e.h[k]>1e-9){double s=e.h[k]*(k%6<3?parts[0].rad+30:1);if(s>best){best=s;axis=k;}}depthLimitHits++;}
  if(axis<0)return;
  split(x,axis);
}
// Worst overlap on a straight segment inside one chart.
struct Bad{double v=0;int pair=-1;Vec z;double s=0;};
static Bad checkSegment(const array<int,ML>&ch,const Vec&a,const Vec&b,double res){
  Bad w;w.v=NEED;static vector<Pose> ps;auto at=[&](double s){Vec z;for(int k=0;k<D;k++)z[k]=a[k]+s*(b[k]-a[k]);return z;};
  double rate[ML];for(int L=0;L<NL;L++){double r=0,t=0;for(int k=0;k<3;k++){r+=pow(b[6*L+k]-a[6*L+k],2);t+=pow(b[6*L+3+k]-a[6*L+3+k],2);}double R=0;for(auto&p:parts)if(p.L==L)R=p.rad;rate[L]=2*sqrt(r)*R+sqrt(t);}
  vector<int> all(pairs.size());for(size_t k=0;k<all.size();k++)all[k]=k;
  function<void(double,double,const vector<int>&)> go=[&](double s0,double s1,const vector<int>&l){
    double s=(s0+s1)/2,half=(s1-s0)/2;Vec z=at(s);poses(ch,z,ps);vector<int> near;
    for(int k:l){const Pair&p=pairs[k];double r=rate[parts[p.j].L]+(parts[p.i].L>=0?rate[parts[p.i].L]:0),v=separation(p,ps.data(),r*half);
      if(v<w.v){w.v=v;w.pair=k;w.z=z;w.s=s;}
      if(v<=r*half&&r*half*2>res)near.push_back(k);}
    if(near.empty())return;if(w.v<-0.05&&half<0.3)return;
    go(s0,s,near);go(s,s1,near);};
  for(double s:{0.0,1.0}){Vec z=at(s);poses(ch,z,ps);for(int k:all){double v=separation(pairs[k],ps.data());if(v<w.v){w.v=v;w.pair=k;w.z=z;w.s=s;}}}
  go(0,1,all);return w;
}

// ---------- output
static string num(double v){char b[40];snprintf(b,40,"%.17g",v);return b;}
static string vec(const Vec&z){string s="[";for(int k=0;k<D;k++)s+=(k?",":"")+num(z[k]);return s+"]";}
static string cell(const Cell&c){string s="[[";for(int L=0;L<NL;L++)s+=(L?",":"")+to_string(c.ch[L]);s+="],[";for(int k=0;k<D;k++)s+=(k?",":"")+num(c.lo[k]);s+="],[";for(int k=0;k<D;k++)s+=(k?",":"")+num(c.hi[k]);return s+"]]";}
static string feat(const Feat&f){return "["+to_string(f.pair)+","+to_string(f.t)+","+to_string(f.x)+","+to_string(f.y)+","+to_string(f.s)+"]";}
static vector<char> inside; // leaf reached from the start
// multipliers that prove a cell empty: [[feature number in label, kind, vertex, K, multiplier of the unscaled row], ...] or "" on failure
static string proof(const Cell&c,const vector<Feat>&lab,const Row*extra=nullptr){
  Eval e(c);vector<Row> R;allRows(e,lab,R);if(extra)R.push_back(*extra);double u[DM];vector<double> y;if(R.empty()||slack(R,false,u,&y,-1e-6)>=-TOL)return "";
  string s="[";bool first=true;for(size_t k=0;k<R.size();k++)if(y[k]>1e-12){const Row&r=R[k];int at=-1;for(size_t j=0;j<lab.size();j++)if(lab[j]==r.id.f)at=j;
    double scale=y[k]*r.sc;const Feat&f=r.id.f;const Pair&p=pairs[f.pair];
    if(f.t==0)scale/=pieces[p.A].f[f.x].raw;else if(f.t==1)scale/=pieces[p.B].f[f.x].raw;
    else if(r.id.kind>=3)scale/=pieces[p.A].f[(r.id.kind-3)%2?pieces[p.A].e[f.x].f2:pieces[p.A].e[f.x].f1].raw;
    else scale/=pieces[p.A].e[f.x].len*pieces[p.B].e[f.y].len;
    s+=(first?"":",")+string("[")+to_string(at)+","+to_string(r.id.kind)+","+to_string(r.id.v)+","+num(r.id.K)+","+num(scale)+"]";first=false;}
  return s+"]";
}
static long failed=0;
static string emptyProof(const Cell&c,const vector<Feat>&lab,int depth=0){ // a proof or a split into two proofs
  string s=proof(c,lab);if(s!="")return s;
  if(depth>14){failed++;return "null";}
  int ax=-1;double b=0;Eval e(c);vector<Row> R;allRows(e,lab,R);for(int k=0;k<D;k++){double w=0;for(auto&r:R)w+=r.w[k];if(w>b&&e.h[k]>1e-9){b=w;ax=k;}}
  if(ax<0){failed++;return "null";}
  double v=snap(e.m[ax],ax,false);Cell l=c,h=c;l.hi[ax]=v;h.lo[ax]=v;return "{\"axis\":"+to_string(ax)+",\"at\":"+num(v)+",\"lo\":"+emptyProof(l,lab,depth+1)+",\"hi\":"+emptyProof(h,lab,depth+1)+"}";
}
static void writeTree(FILE*o,int x){
  Node&n=nodes[x];fprintf(o,"{\"id\":%d",x);
  // slices cut off by tightening, in order
  bool cut=false;for(int k=0;k<D;k++)if(n.c.lo[k]!=n.c0.lo[k]||n.c.hi[k]!=n.c0.hi[k])cut=true;
  bool dead=!n.alive&&n.op==0;
  if(dead){fprintf(o,",\"empty\":%s}",emptyProof(n.c0,n.lab).c_str());return;}
  if(cut){fprintf(o,",\"cut\":[");Cell c=n.c0;bool first=true;
    for(int k=0;k<D;k++)for(int s=0;s<2;s++){double v=s?n.c.hi[k]:n.c.lo[k];if(v==(s?c.hi[k]:c.lo[k]))continue;Cell q=c;(s?q.lo:q.hi)[k]=v;
      fprintf(o,"%s[%d,%d,%s,%s]",first?"":",",k,s,num(v).c_str(),emptyProof(q,n.lab).c_str());first=false;(s?c.hi:c.lo)[k]=v;}
    fprintf(o,"]");}
  if(n.op==1){fprintf(o,",\"axis\":%d,\"at\":%s,\"kids\":[",n.axis,num(n.at).c_str());writeTree(o,n.kids[0]);fprintf(o,",");writeTree(o,n.kids[1]);fprintf(o,"]}");return;}
  if(n.op==2){fprintf(o,",\"pair\":%d",n.pair);
    if(!n.J.empty()){int side=n.J[0];const Pair&p=pairs[n.pair];const Piece&A=pieces[side?p.B:p.A],&B=pieces[side?p.A:p.B];
      fprintf(o,",\"side\":%d,\"faces\":[",side);for(size_t k=1;k<n.J.size();k++)fprintf(o,"%s%d",k>1?",":"",n.J[k]);fprintf(o,"],\"within\":[");
      bool first=true;Eval e(n.c);for(size_t f=0;f<A.f.size();f++)if(find(n.J.begin()+1,n.J.end(),(int)f)==n.J.end())for(size_t k=0;k<B.v.size();k++){
        Row r=side?e.faceB(p,A.f[f].n,A.f[f].c,B.v[k]):e.faceA(p,A.f[f].n,A.f[f].c,B.v[k]);r.id={{n.pair,(short)side,(short)f,0,0},0,(short)k,0};
        string s=proof(n.c,n.lab,&r);if(s=="")failed++;fprintf(o,"%s[%d,%d,%s]",first?"":",",(int)f,(int)k,s==""?"null":s.c_str());first=false;}
      fprintf(o,"]");}
    fprintf(o,",\"kids\":[");bool first=true;for(size_t k=0;k<n.opts.size();k++){fprintf(o,"%s[%s,",first?"":",",feat(n.opts[k]).c_str());first=false;
      if(n.kids[k]>=0)writeTree(o,n.kids[k]);else{vector<Feat> l=n.lab;l.push_back(n.opts[k]);fprintf(o,"{\"empty\":%s}",emptyProof(n.c,l).c_str());}fprintf(o,"]");}
    fprintf(o,"]}");return;}
  fprintf(o,",\"in\":%d}",(int)inside[x]);
}

int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"turns INPUT OUTPUT\n");return 2;}
  if(getenv("POLICY"))POLICY=atoi(getenv("POLICY"));
  ifstream in(argv[1]);string w;makeLayouts();vector<vector<int>> chartsOf;Cell dom;dom.ch.fill(0);vector<int> exits;
  while(in>>w){
    if(w=="part"){Part p;int loose;in>>p.name>>loose>>p.rad;p.L=loose?NL++:-1;parts.push_back(p);if(NL>ML){fprintf(stderr,"compile with -DLOOSE=%d\n",NL);return 2;}D=6*NL;}
    else if(w=="piece"){Piece p;int nv,nf,ne,bx;in>>p.part>>nv>>nf>>ne>>bx;p.box=bx;p.v.resize(nv);for(auto&v:p.v)in>>v[0]>>v[1]>>v[2];
      p.f.resize(nf);for(auto&f:p.f)in>>f.n[0]>>f.n[1]>>f.n[2]>>f.c>>f.raw;
      p.nb.resize(nv);p.e.resize(ne);for(auto&e:p.e){int bl;in>>e.a>>e.b>>e.f1>>e.f2>>bl;e.blunt=bl;e.d=p.v[e.b]-p.v[e.a];e.len=norm(e.d);p.nb[e.a].push_back(e.b);p.nb[e.b].push_back(e.a);}
      p.blo=p.bhi=p.v[0];for(auto&v:p.v)for(int k=0;k<3;k++){p.blo[k]=min(p.blo[k],v[k]);p.bhi[k]=max(p.bhi[k],v[k]);}p.mid=0.5*(p.blo+p.bhi);p.rad=0;for(auto&v:p.v)p.rad=max(p.rad,norm(v-p.mid));pieces.push_back(p);}
    else if(w=="pair"){Pair p;in>>p.A>>p.B;p.i=pieces[p.A].part;p.j=pieces[p.B].part;pairs.push_back(p);}
    else if(w=="start"){for(int L=0;L<NL;L++)in>>startCell.ch[L];for(int k=0;k<D;k++){in>>startCell.lo[k];startCell.hi[k]=startCell.lo[k];}}
    else if(w=="charts"){for(int L=0;L<NL;L++){int n;in>>n;vector<int> c(n);for(int&x:c)in>>x;chartsOf.push_back(c);}}
    else if(w=="domain"){for(int k=0;k<D;k++)in>>dom.lo[k]>>dom.hi[k];}
    else if(w=="goal"){Cell g;for(int L=0;L<NL;L++)in>>g.ch[L];for(int k=0;k<D;k++)in>>g.lo[k]>>g.hi[k];goals.push_back(g);}
    else if(w=="exit"){int k,s;in>>k>>s;exits.push_back(2*k+s);}
    else if(w=="time")in>>maxTime;else if(w=="nodes")in>>maxNodes;else if(w=="certificate"){int v;in>>v;wantCert=v;}else if(w=="verbose"){int v;in>>v;verbose=v;}
    else if(w=="minerr")in>>MINERR;
    else{fprintf(stderr,"what is %s\n",w.c_str());return 2;}
  }
  T0=chrono::steady_clock::now();
  auto special=[&](const Cell&c){Node n;n.c=n.c0=c;n.fix=true;nodes.push_back(n);return (int)nodes.size()-1;};
  startId=special(startCell);
  // one root for every choice of charts
  vector<int> roots;vector<Cell> rootCells;{Cell c=dom;function<void(int)> go=[&](int L){if(L==NL){rootCells.push_back(c);return;}for(int k:chartsOf[L]){c.ch[L]=k;go(L+1);}};go(0);}
  for(int k:exits)for(auto&c:rootCells){Cell g=c;if(k%2)g.lo[k/2]=g.hi[k/2];else g.hi[k/2]=g.lo[k/2];goals.push_back(g);}
  for(auto&g:goals)goalIds.push_back(special(g));
  vector<int> first;for(auto&c:rootCells){Node n;n.c=n.c0=c;for(size_t k=0;k<pairs.size();k++)n.todo.push_back(k);roots.push_back(nodes.size());nodes.push_back(n);first.push_back(settle(roots.back()));}
  for(size_t i=0;i<first.size();i++)if(nodes[first[i]].alive){connect(startId,first[i]);for(int g:goalIds)connect(first[i],g);for(size_t j=0;j<i;j++)if(nodes[first[j]].alive)connect(first[i],first[j]);}
  double s0=worstAt(startCell.ch,startCell.lo);string status="undecided",reason;vector<pair<array<int,ML>,Vec>> path;long rounds=0;Bad last;
  if(s0>0)NEED=min(1e-5,s0/2);
  if(s0<-1e-7){status="bad start";reason="parts overlap at the start by "+num(-s0);}
  else for(;;rounds++){
    int N=nodes.size();vector<double> dist(N,1e300);vector<int> from(N,-1),link(N,-1);typedef pair<double,int> PQ;priority_queue<PQ,vector<PQ>,greater<PQ>> q;dist[startId]=0;q.push({0,startId});int hit=-1;
    while(!q.empty()){auto [d,x]=q.top();q.pop();if(d>dist[x])continue;if(nodes[x].fix&&x!=startId){hit=x;break;}
      for(size_t k=0;k<nodes[x].links.size();k++){auto&l=nodes[x].links[k];if(dist[l.to]>d+l.cost){dist[l.to]=d+l.cost;from[l.to]=x;link[l.to]=k;q.push({d+l.cost,l.to});}}}
    if(hit<0){status="blocked";break;}
    if(now()>maxTime||N>maxNodes){reason=now()>maxTime?"time":"cells";break;}
    vector<int> chain;for(int x=hit;x!=startId;x=from[x])chain.push_back(x);chain.push_back(startId);reverse(chain.begin(),chain.end());
    // points where consecutive cells meet, each in the chart of the earlier cell
    vector<Vec> meetAt;for(size_t k=1;k<chain.size();k++)meetAt.push_back(nodes[chain[k-1]].links[link[chain[k]]].z);
    path.clear();path.push_back({startCell.ch,startCell.lo});bool good=true;struct Job{int x;Bad b;};vector<Job> jobs;last=Bad();
    for(size_t k=1;k+1<chain.size();k++){int x=chain[k];Vec a=toChart(meetAt[k-1],nodes[chain[k-1]].c.ch,nodes[x].c.ch),b=meetAt[k];
      Bad bad=checkSegment(nodes[x].c.ch,a,b,0.02);if(bad.pair>=0){good=false;jobs.push_back({x,bad});if(bad.v<last.v)last=bad;}
      path.push_back({nodes[x].c.ch,a});path.push_back({nodes[x].c.ch,b});}
    if(good){status="solved";break;}
    
    if(POLICY==1){Job b=jobs[0];for(auto&j:jobs)if(j.b.v<b.b.v)b=j;jobs={b};}
    if(POLICY==2){Job b=jobs[0];double w=-1;for(auto&j:jobs){const Cell&c=nodes[j.x].c;double v=0;for(int k=0;k<D;k++)if(k%6<3)v+=c.hi[k]-c.lo[k];if(v>w){w=v;b=j;}}jobs={b};}
    if(getenv("DUMP")&&rounds%500==499){for(size_t k=1;k+1<chain.size();k++){auto&n=nodes[chain[k]];fprintf(stderr,"  cell %d ch %d links %zu lab",chain[k],n.c.ch[0],n.links.size());for(auto&f:n.lab)fprintf(stderr," %d:%d.%d.%d",f.pair,f.t,f.x,f.y);fprintf(stderr,"\n    ");for(int q=0;q<D;q++)fprintf(stderr,"[%.3f %.3f] ",n.c.lo[q],n.c.hi[q]);fprintf(stderr,"\n    at ");for(int q=0;q<D;q++)fprintf(stderr,"%.3f ",meetAt[k][q]);fprintf(stderr,"cost %.2f\n",nodes[chain[k]].links[link[chain[k+1]]].cost);}for(auto&j:jobs)fprintf(stderr,"  job %d pair %d viol %.4f\n",j.x,j.b.pair,j.b.v);}
    for(auto&j:jobs)refine(j.x,j.b.pair,j.b.z,-j.b.v);
    if(verbose&&rounds%2000==0){int al=0;for(auto&n:nodes)al+=n.alive;fprintf(stderr,"round %ld nodes %zu alive %d chain %zu worst %.4f pair %d lps %ld t %.1f\n",rounds,nodes.size(),al,chain.size(),last.v,last.pair,nLP,now());}
  }
  double searched=now();
  // cells joined to the start
  inside.assign(nodes.size(),0);{vector<int> st={startId};inside[startId]=1;while(!st.empty()){int x=st.back();st.pop_back();if(nodes[x].fix&&x!=startId)continue;for(auto&l:nodes[x].links)if(!inside[l.to]){inside[l.to]=1;st.push_back(l.to);}}}
  // hull of the cells joined to the start, chart 0 only
  Vec lo,hi;lo.fill(1e300);hi.fill(-1e300);int nin=0,alive=0;bool other=false;for(auto&n:nodes)if(n.alive&&!n.fix)alive++;
  for(size_t x=0;x<nodes.size();x++)if(inside[x]&&nodes[x].alive&&!nodes[x].fix){nin++;for(int L=0;L<NL;L++)if(nodes[x].c.ch[L])other=true;for(int k=0;k<D;k++){lo[k]=min(lo[k],nodes[x].c.lo[k]);hi[k]=max(hi[k],nodes[x].c.hi[k]);}}
  FILE*o=fopen(argv[2],"w");
  fprintf(o,"{\"status\":\"%s\",\"reason\":\"%s\",\"seconds\":%.3f,\"rounds\":%ld,\"cells\":%zu,\"leaves\":%d,\"reached\":%d,\"lps\":%ld",status.c_str(),reason.c_str(),searched,rounds,nodes.size(),alive,nin,nLP);
  if(nin&&!other)fprintf(o,",\"hull\":[%s,%s]",vec(lo).c_str(),vec(hi).c_str());
  if(status=="undecided"&&last.pair>=0)fprintf(o,",\"passage\":{\"overlap\":%s,\"pair\":%d,\"at\":%s}",num(-last.v).c_str(),last.pair,vec(last.z).c_str());
  if(status=="solved"){fprintf(o,",\"path\":[");for(size_t k=0;k<path.size();k++){fprintf(o,"%s[[",k?",":"");for(int L=0;L<NL;L++)fprintf(o,"%s%d",L?",":"",path[k].first[L]);fprintf(o,"],%s]",vec(path[k].second).c_str());}fprintf(o,"]");}
  if(status=="blocked"&&wantCert){
    fprintf(o,",\"certificate\":{\"trees\":[");for(size_t k=0;k<roots.size();k++){fprintf(o,"%s[%s,",k?",":"",cell(nodes[roots[k]].c0).c_str());writeTree(o,roots[k]);fprintf(o,"]");}
    fprintf(o,"],\"apart\":[");bool first=true;vector<int> in1,out1;for(size_t x=0;x<nodes.size();x++)if(nodes[x].alive&&(int)x!=startId){if(inside[x]&&!nodes[x].fix)in1.push_back(x);else if(!inside[x])out1.push_back(x);}
    vector<Cell> cs;for(int a:in1)for(int b:out1){meet(nodes[a].c,nodes[b].c,cs);if(cs.empty())continue;vector<Feat> l=nodes[a].lab;for(auto&f:nodes[b].lab)l.push_back(f);
      for(auto&c:cs){fprintf(o,"%s[%d,%d,%s,%s]",first?"":",",a,nodes[b].fix?-1-(int)(find(goalIds.begin(),goalIds.end(),b)-goalIds.begin()):b,cell(c).c_str(),emptyProof(c,l).c_str());first=false;}}
    fprintf(o,"],\"goals\":[");for(size_t k=0;k<goals.size();k++)fprintf(o,"%s%s",k?",":"",cell(goals[k]).c_str());
    fprintf(o,"],\"start\":%s,\"failed\":%ld}",cell(startCell).c_str(),failed);}
  fprintf(o,"}\n");fclose(o);
  if(verbose)fprintf(stderr,"%s %.2fs rounds %ld nodes %zu lps %ld evals %ld fallback %d meets %ld quick %ld\n",status.c_str(),searched,rounds,nodes.size(),nLP,nEval,depthLimitHits,nMeet,nQuick);
}
