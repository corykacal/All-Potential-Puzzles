// The puzzle map of flat parts that slide and turn all the way round.
// Theorem, proof and limits: research/universal/flat_turns_map.md. Python front end: flat_turns.py.
//
//   g++ -O2 -std=c++17 -o flat_turns flat_turns.cpp        flat_turns < model.txt > map.json
//
// A position is a list of freedoms: shifts in mm and angles in radians. Angles are cut into arcs.
// In one box of arcs every way to be apart (one edge of one convex piece has the whole other piece
// on its far side) is squeezed between two planes in (shift, angle). The upper plane gives the OUTER
// rooms, which together hold every real position. The lower plane gives the INNER rooms, in which
// every position is real. Rooms are convex, so touching rooms are joined by straight motions.
// Every claim "empty" or "always apart" rests on multipliers of a linear program that are checked
// again with an allowance for rounding. When the check fails the program assumes the unfavourable
// case, so a wrong linear program can cost time and sharpness but not truth.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <string>
#include <array>
#include <map>
#include <set>
#include <queue>
#include <algorithm>
#include <functional>
#include <iostream>
#include <chrono>
using namespace std;
typedef double D;
const int MX=13;                 // freedoms plus one slack variable
const D PI=3.14159265358979323846, INF=1e300;
// Rounding. Coordinates stay below 1e4 and each plane is made of fewer than 100 operations, so one
// evaluation is wrong by less than 1e4*100*2^-52 < 3e-10. ROUND is over ten times that.
const D ROUND=4e-9;

// Rooms that come from one split overlap by this much (mm), so that a motion can cross from one to the next.
const D LAP=.02;

struct Row { D a[MX]; D b; };    // a.x <= b
static long lpCount=0, lpFail=0;

// ---- Linear program: largest c.x with rows and bounds. Dual simplex on a full active set. ----
struct LP {
  int n; vector<Row> r; D lo[MX],hi[MX];
  D x[MX]; D bound;              // bound: proved upper bound of c.x (INF when nothing is proved)
  vector<pair<int,D>> y;         // multipliers of rows that prove it
  // 1 optimal, 0 proved empty, -1 gave up
  int solve(const D*c0) {
    lpCount++;
    D c[MX],Bi[MX][MX],yy[MX]; int act[MX];        // act: row index, or -1-2j (x_j<=hi), -2-2j (x_j>=lo)
    D cs=0; for (int j=0;j<n;j++) cs=max(cs,fabs(c0[j])); if (cs==0) cs=1;
    for (int j=0;j<n;j++) {
      unsigned h=(j*2654435761u)^0x9e3779b9u; h^=h>>13; h*=0x5bd1e995u; h^=h>>15;
      c[j]=c0[j]+cs*1e-10*((h%1000)/1000.-.4987);
    }
    for (int i=0;i<n;i++) for (int j=0;j<n;j++) Bi[i][j]=0;
    for (int j=0;j<n;j++) { bool up=c[j]>=0; act[j]=up?-1-2*j:-2-2*j; Bi[j][j]=up?1:-1; yy[j]=fabs(c[j]); x[j]=up?hi[j]:lo[j]; }
    int m=r.size(); y.clear(); bound=INF;
    for (int it=0;it<400;it++) {
      int e=0; bool found=false; D worst=1e-9;
      for (int i=0;i<m;i++) { D s=-r[i].b; for (int j=0;j<n;j++) s+=r[i].a[j]*x[j]; if (s>worst) { worst=s; e=i; found=true; } }
      if (!found) for (int j=0;j<n;j++) {
        if (x[j]-hi[j]>worst) { worst=x[j]-hi[j]; e=-1-2*j; found=true; }
        if (lo[j]-x[j]>worst) { worst=lo[j]-x[j]; e=-2-2*j; found=true; }
      }
      if (!found) {
        for (int k=0;k<n;k++) if (act[k]>=0 && yy[k]>0) y.push_back({act[k],yy[k]});
        bound=safe(c0); return 1;
      }
      D a[MX]; for (int j=0;j<n;j++) a[j]=0;
      if (e>=0) for (int j=0;j<n;j++) a[j]=r[e].a[j];
      else if (e&1) a[(-1-e)/2]=1; else a[(-2-e)/2]=-1;
      D l[MX]; int k=-1; D best=INF;
      for (int i=0;i<n;i++) { l[i]=0; for (int j=0;j<n;j++) l[i]+=a[j]*Bi[j][i]; }
      for (int i=0;i<n;i++) if (l[i]>1e-9) { D q=yy[i]/l[i]; if (q<best-1e-15 || (q<best+1e-15 && k>=0 && l[i]>l[k])) { best=q; k=i; } }
      if (k<0) {
        y.clear(); if (e>=0) y.push_back({e,1.}); for (int i=0;i<n;i++) if (act[i]>=0 && l[i]<0) y.push_back({act[i],-l[i]});
        D z[MX]; for (int j=0;j<n;j++) z[j]=0;
        if (e<0) { // a bound is violated: the rows alone push x_j out, so prove it as an optimum
          for (int j=0;j<n;j++) z[j]=-a[j]; D v=safe(z); D lim=(e&1)?-hi[(-1-e)/2]:lo[(-2-e)/2];
          if (v<lim) return 0;
        } else if (safe(z)<0) return 0;
        lpFail++; return -1;
      }
      D t=yy[k]/l[k];
      for (int i=0;i<n;i++) if (i!=k) { yy[i]-=t*l[i]; if (yy[i]<0) yy[i]=0; } yy[k]=t;
      // replace row k of the basis
      D p=1/l[k]; for (int j=0;j<n;j++) Bi[j][k]*=p;
      for (int i=0;i<n;i++) if (i!=k) { D f=l[i]; if (f!=0) for (int j=0;j<n;j++) Bi[j][i]-=f*Bi[j][k]; }
      act[k]=e;
      D bb[MX]; for (int i=0;i<n;i++) bb[i]=act[i]>=0?r[act[i]].b:(act[i]&1)?hi[(-1-act[i])/2]:-lo[(-2-act[i])/2];
      for (int j=0;j<n;j++) { x[j]=0; for (int i=0;i<n;i++) x[j]+=Bi[j][i]*bb[i]; }
    }
    lpFail++; return -1;
  }
  // For any y>=0: c.x <= sum y b + sum_j |c_j - (sum y a)_j| * (largest |x_j| of that sign).
  D safe(const D*c) const {
    D s=0,res[MX],w=1; for (int j=0;j<n;j++) res[j]=c[j];
    for (auto&p:y) { s+=p.second*r[p.first].b; w+=p.second; for (int j=0;j<n;j++) res[j]-=p.second*r[p.first].a[j]; }
    for (int j=0;j<n;j++) s+=res[j]>0?res[j]*hi[j]:res[j]*lo[j];
    return s+ROUND*w;
  }
};

// ---- Model ----
struct Dof { bool turn,cyclic; D lo,hi; int cells; D reach; };
struct Piece { int layer; D eps; vector<array<D,2>> v,nrm; vector<D> h,ang; D cx,cy,rad; int part; };
struct Part { string name; int sx,sy; D tx,ty,a0; vector<pair<int,D>> turn; };
struct Goal { string name; D lo[MX],hi[MX]; };
int nd; vector<Dof> dof; vector<Part> parts; vector<Piece> pc; vector<pair<int,int>> prs; vector<Goal> goals;
D startX[MX]; D minArc=1e-4, maxSec=600; long maxCells=200000; int mode=0, verbose=0, crowd=4; D side=0; D grow=0;

struct Cell { D lo[MX],hi[MX]; int kid[2]; int dim; bool open; vector<int> rooms; };
vector<Cell> cells;
struct Item { int pair; short edge; bool flip,cut; D s0,s1,a0,a1; };   // flip: edge belongs to the second piece
struct Room { int cell; vector<Row> out,in; D lo[MX],hi[MX]; bool inner,dead; D x[MX]; D slack; vector<Item> items; vector<array<int,3>> nb; bool near; };
vector<Room> rooms;      // nb: neighbour, seam code, bit 1 outer, bit 2 inner

inline void zero(D*a){ for (int j=0;j<MX;j++) a[j]=0; }
struct Form { D a[MX]; D c; D at(const D*x) const { D s=c; for (int j=0;j<nd;j++) s+=a[j]*x[j]; return s; } };

struct Box { D lo[MX],hi[MX]; };
inline void range(const Form&f,const Box&b,D&l,D&h){ l=h=f.c; for (int j=0;j<nd;j++) if (f.a[j]!=0) { D p=f.a[j]*b.lo[j],q=f.a[j]*b.hi[j]; l+=min(p,q); h+=max(p,q); } }

// Angle of a part in the middle of a cell, its half width, and its offset as a form in the freedoms.
struct Ang { D mid,w; Form f; };
Ang angleOf(int p,const Cell&c) {
  Ang r; r.mid=parts[p].a0; r.w=0; zero(r.f.a); r.f.c=0;
  for (auto&t:parts[p].turn) { D m=(c.lo[t.first]+c.hi[t.first])/2,h=(c.hi[t.first]-c.lo[t.first])/2; r.mid+=t.second*m; r.w+=fabs(t.second)*h; r.f.a[t.first]+=t.second; r.f.c-=t.second*m; }
  if (r.w>0) r.w*=1+1e-12; return r;
}

// The signed distance g of vertex q of piece B from edge e of piece A, over one cell, between planes.
struct Plane { Form up[2],low[2],mid; int nu,nl; D err; };   // err: most that mid can lie under up
struct Ctx { const Cell*c; vector<Ang> an; };
// s: range of the coordinate along the edge, a: range across it, both used for the error terms.
void planes(const Ctx&C,const Piece&A,int e,const Piece&B,int vi,const Box&box,const Item*it,Plane&P,Form*side=nullptr,Form*across=nullptr) {
  const Ang&i=C.an[A.part],&j=C.an[B.part]; const Part&pi=parts[A.part],&pj=parts[B.part];
  D nx=A.nrm[e][0],ny=A.nrm[e][1],h=A.h[e],qx=B.v[vi][0],qy=B.v[vi][1];
  D ci=cos(i.mid),si=sin(i.mid),n0x=ci*nx-si*ny,n0y=si*nx+ci*ny,m0x=-n0y,m0y=n0x;
  Form u[2]; for (int k=0;k<2;k++) { zero(u[k].a); u[k].c=0; }
  auto add=[&](const Part&p,D s){ if (p.sx>=0) u[0].a[p.sx]+=s; else u[0].c+=s*p.tx; if (p.sy>=0) u[1].a[p.sy]+=s; else u[1].c+=s*p.ty; };
  add(pj,1); add(pi,-1);
  Form base; zero(base.a); base.c=-h; D eup=0,elow=0;
  if (j.w==0) { D cj=cos(j.mid),sj=sin(j.mid); u[0].c+=cj*qx-sj*qy; u[1].c+=sj*qx+cj*qy; }
  else {
    // n . R(delta) q with delta the angle between the two parts
    D d0=j.mid-i.mid,W=0; Form df; for (int k=0;k<MX;k++) df.a[k]=j.f.a[k]-i.f.a[k]; df.c=j.f.c-i.f.c;
    for (int k=0;k<nd;k++) if (df.a[k]!=0) W+=fabs(df.a[k])*(C.c->hi[k]-C.c->lo[k])/2; W*=1+1e-12;
    D cd=cos(d0),sd=sin(d0),a=nx*(cd*qx-sd*qy)+ny*(sd*qx+cd*qy),b=nx*(-sd*qx-cd*qy)+ny*(cd*qx-sd*qy);
    D k=1-W*W/8,er=W*W*W/24+W*W*W*W*W/120; base.c+=a; for (int q=0;q<nd;q++) base.a[q]+=b*k*df.a[q]; base.c+=b*k*df.c;
    eup+=max(0.,-a)*W*W/2+fabs(b)*er; elow+=max(0.,a)*W*W/2+fabs(b)*er;
  }
  Form A0,S0; for (int k=0;k<nd;k++) { A0.a[k]=n0x*u[0].a[k]+n0y*u[1].a[k]; S0.a[k]=m0x*u[0].a[k]+m0y*u[1].a[k]; } A0.c=n0x*u[0].c+n0y*u[1].c; S0.c=m0x*u[0].c+m0y*u[1].c;
  for (int k=nd;k<MX;k++) A0.a[k]=S0.a[k]=0;
  if (side) *side=S0; if (across) *across=A0;
  for (int k=0;k<nd;k++) base.a[k]+=A0.a[k]; base.c+=A0.c;
  D W=i.w;
  if (W==0) { P.nu=P.nl=1; P.err=eup+elow; P.up[0]=P.low[0]=P.mid=base; P.up[0].c+=eup; P.low[0].c-=elow; P.mid.c-=elow; return; }
  D al,ah,sl,sh; range(A0,box,al,ah); range(S0,box,sl,sh);
  if (it) { al=max(al,it->a0); ah=min(ah,it->a1); sl=max(sl,it->s0); sh=min(sh,it->s1); if (sl>sh) sl=sh=(sl+sh)/2; }
  D k=1-W*W/8,er=(W*W*W/24+W*W*W*W*W/120)*max(fabs(sl),fabs(sh));
  eup+=max(0.,-al)*W*W/2+er; elow+=max(0.,ah)*W*W/2+er;
  auto mk=[&](D cs,D cw,D c0)->Form { Form f=base; for (int q=0;q<nd;q++) f.a[q]+=k*(cs*S0.a[q]+cw*i.f.a[q]); f.c+=k*(cs*S0.c+cw*i.f.c+c0); return f; };
  D sm=(sl+sh)/2,ds=(sh-sl)/2;
  P.mid=mk(0,sm,-ds*W); P.mid.c-=elow; P.err=eup+elow+2*ds*W;
  if (ds*W<1e-7) { P.nu=P.nl=1; P.up[0]=mk(0,sm,ds*W); P.up[0].c+=eup; P.low[0]=P.mid; return; }
  P.nu=P.nl=2;
  P.up[0]=mk(W,sl,-W*sl); P.up[1]=mk(-W,sh,W*sh); P.low[0]=mk(-W,sl,W*sl); P.low[1]=mk(W,sh,-W*sh);
  for (int q=0;q<2;q++) { P.up[q].c+=eup; P.low[q].c-=elow; }
}
// Vertices of B that can be nearest to edge e of A somewhere in the cell.
void nearest(const Ctx&C,const Piece&A,int e,const Piece&B,vector<int>&out) {
  const Ang&i=C.an[A.part],&j=C.an[B.part]; D W=0;
  for (int k=0;k<nd;k++) { D q=j.f.a[k]-i.f.a[k]; if (q!=0) W+=fabs(q)*(C.c->hi[k]-C.c->lo[k])/2; }
  W+=1e-9; out.clear(); int n=B.v.size();
  D dir=A.ang[e]+PI-(j.mid-i.mid);          // outward direction of B that must point at the edge
  for (int k=0;k<n;k++) {
    D a=B.ang[(k+n-1)%n],b=B.ang[k],len=b-a; while (len<0) len+=2*PI; while (len>=2*PI) len-=2*PI;
    D t=dir-a; t-=2*PI*floor(t/(2*PI));     // vertex k owns directions a .. a+len
    if (t<=len+W || t>=2*PI-W) out.push_back(k);
  }
}
D gAt(const Piece&A,int e,const Piece&B,const D*x) { // exact g at a point, least over all vertices
  const Part&pi=parts[A.part],&pj=parts[B.part]; D ai=pi.a0,aj=pj.a0; for (auto&t:pi.turn) ai+=t.second*x[t.first]; for (auto&t:pj.turn) aj+=t.second*x[t.first];
  D ux=(pj.sx>=0?x[pj.sx]:pj.tx)-(pi.sx>=0?x[pi.sx]:pi.tx),uy=(pj.sy>=0?x[pj.sy]:pj.ty)-(pi.sy>=0?x[pi.sy]:pi.ty);
  D c=cos(ai),s=sin(ai),nx=c*A.nrm[e][0]-s*A.nrm[e][1],ny=s*A.nrm[e][0]+c*A.nrm[e][1],cj=cos(aj),sj=sin(aj),best=INF;
  for (auto&q:B.v) best=min(best,nx*(ux+cj*q[0]-sj*q[1])+ny*(uy+sj*q[0]+cj*q[1]));
  return best-A.h[e];
}

struct Node { vector<Item> items; vector<char> done; Box box; };
struct Work {
  Ctx C; int ci; vector<Node> stack; vector<int> vs; LP lp;
  const Piece&A(const Item&t){ return pc[t.flip?prs[t.pair].second:prs[t.pair].first]; }
  const Piece&B(const Item&t){ return pc[t.flip?prs[t.pair].first:prs[t.pair].second]; }
  void norm(Row&r){ D s=0; for (int j=0;j<nd;j++) if (!dof[j].turn) s=max(s,fabs(r.a[j])); if (s==0) for (int j=0;j<nd;j++) s=max(s,fabs(r.a[j])/max(1e-9,dof[j].reach)); if (s>1e-12 && (s<.5||s>2)) { for (int j=0;j<nd;j++) r.a[j]/=s; r.b/=s; } }
  Row ge(const Form&f,D v){ Row r; zero(r.a); for (int j=0;j<nd;j++) r.a[j]=-f.a[j]; r.b=f.c-v; return r; }   // f>=v
  void rows(Node&N,vector<Row>&out,vector<Row>*in) {
    out.clear(); if (in) in->clear(); Plane P;
    for (auto&t:N.items) {
      const Piece&a=A(t),&b=B(t); nearest(C,a,t.edge,b,vs);
      if (!t.cut) for (int v:vs) { planes(C,a,t.edge,b,v,N.box,&t,P); for (int q=0;q<P.nu;q++) out.push_back(ge(P.up[q],0)); if (in) in->push_back(ge(P.mid,a.eps+b.eps+grow)); }
      else {
        // not apart by this edge: some vertex is nearer than 0, so every vertex is nearer than its lead
        int v0=vs[0]; D lead=0; if (vs.size()>1) { // largest g(v0)-g(v) over the cell, first order bound
          D best=INF; for (int c:vs) { D m=0; for (int v:vs) m=max(m,gap(a,t.edge,b,c,v)); if (m<best) { best=m; v0=c; } } lead=best;
        }
        planes(C,a,t.edge,b,v0,N.box,&t,P); for (int q=0;q<P.nl;q++) { Row r; zero(r.a); for (int j=0;j<nd;j++) r.a[j]=P.low[q].a[j]; r.b=lead+a.eps+b.eps+grow+P.err+LAP-P.low[q].c; out.push_back(r); }
      }
    }
    for (auto&r:out) norm(r); if (in) for (auto&r:*in) norm(r);
  }
  // most that vertex c can be farther from the edge than vertex v
  D gap(const Piece&a,int e,const Piece&b,int c,int v) {
    const Ang&i=C.an[a.part],&j=C.an[b.part]; D W=0; for (int k=0;k<nd;k++) { D q=j.f.a[k]-i.f.a[k]; if (q!=0) W+=fabs(q)*(C.c->hi[k]-C.c->lo[k])/2; }
    D d=j.mid-i.mid,qx=b.v[c][0]-b.v[v][0],qy=b.v[c][1]-b.v[v][1],cd=cos(d),sd=sin(d),p=a.nrm[e][0]*(cd*qx-sd*qy)+a.nrm[e][1]*(sd*qx+cd*qy),q=a.nrm[e][0]*(-sd*qx-cd*qy)+a.nrm[e][1]*(cd*qx-sd*qy);
    return max(0.,p)+fabs(q)*W+1e-12+max(0.,-p)*W*W/2;
  }
  void setBounds(const Box&b){ lp.n=nd; for (int j=0;j<nd;j++) { lp.lo[j]=b.lo[j]; lp.hi[j]=b.hi[j]; } }
  // Deepest point. Returns false when the room is proved empty.
  bool deep(const vector<Row>&r,const Box&b,D*x,D&slack,D cap=2.) {
    lp.r=r; setBounds(b); lp.n=nd+1; lp.lo[nd]=-1e4; lp.hi[nd]=cap; for (auto&q:lp.r) q.a[nd]=1;
    D c[MX]; zero(c); c[nd]=1; int k=lp.solve(c); for (int j=0;j<nd;j++) x[j]=min(b.hi[j],max(b.lo[j],lp.x[j])); slack=lp.x[nd];
    if (k==0) return false; if (k==1 && lp.bound<0) return false; if (k<0) slack=-1; return true;
  }
  D most(const Form&f,D sg) { D c[MX]; zero(c); for (int j=0;j<nd;j++) c[j]=sg*f.a[j]; int k=lp.solve(c); if (k==0) return -INF; D v=INF; if (k==1) v=lp.bound; D b=0; for (int j=0;j<nd;j++) b+=c[j]>0?c[j]*lp.hi[j]:c[j]*lp.lo[j]; v=min(v,b+ROUND); return v+sg*f.c; }
  // Shrink the box and the ranges of the error terms. False when proved empty.
  bool tighten(Node&N,vector<Row>&r,int rounds) {
    for (int q=0;q<rounds;q++) {
      lp.r=r; setBounds(N.box); D drop=0;
      for (int j=0;j<nd;j++) for (int s=-1;s<=1;s+=2) {
        D c[MX]; zero(c); c[j]=s; int k=lp.solve(c); if (k==0) return false; if (k<0) continue;
        D v=s*lp.bound; if (s>0 && v<N.box.hi[j]) { drop=max(drop,(N.box.hi[j]-v)/(1e-9+N.box.hi[j]-N.box.lo[j])); N.box.hi[j]=v; }
        if (s<0 && v>N.box.lo[j]) { drop=max(drop,(v-N.box.lo[j])/(1e-9+N.box.hi[j]-N.box.lo[j])); N.box.lo[j]=v; }
        if (N.box.lo[j]>N.box.hi[j]) { if (N.box.lo[j]>N.box.hi[j]+1e-7) return false; swap(N.box.lo[j],N.box.hi[j]); }
      }
      setBounds(N.box); bool any=false; Plane P; Form S,T;
      for (auto&t:N.items) if (C.an[A(t).part].w>0) {
        const Piece&a=A(t),&b=B(t); nearest(C,a,t.edge,b,vs); D s0=INF,s1=-INF,a0=INF,a1=-INF;
        for (int v:vs) { planes(C,a,t.edge,b,v,N.box,nullptr,P,&S,&T); D h=most(S,1),l=-most(S,-1),h2=most(T,1),l2=-most(T,-1); if (h==-INF||l==INF||h2==-INF||l2==INF) return false; s0=min(s0,l); s1=max(s1,h); a0=min(a0,l2); a1=max(a1,h2); }
        s0=max(s0,t.s0); s1=min(s1,t.s1); if ((t.s1-t.s0)-(s1-s0)>.02+.1*(s1-s0)) any=true;
        t.s0=s0; t.s1=s1; t.a0=max(t.a0,a0); t.a1=min(t.a1,a1);
      }
      if (!any && drop<.05) break;
      rows(N,r,nullptr);
    }
    return true;
  }
  bool far(const Node&N,int p) {       // bounding circles apart over the whole box
    const Piece&a=pc[prs[p].first],&b=pc[prs[p].second]; D l[2],h[2],r=a.rad+b.rad;
    for (int k=0;k<2;k++) { l[k]=h[k]=0; for (int s=0;s<2;s++) { const Piece&q=s?b:a; const Part&t=parts[q.part]; int d=k?t.sy:t.sx; D sg=s?1:-1,lo=d>=0?N.box.lo[d]:(k?t.ty:t.tx),hi=d>=0?N.box.hi[d]:(k?t.ty:t.tx); const Ang&an=C.an[q.part]; D c=cos(an.mid),z=sin(an.mid),m=k?z*q.cx+c*q.cy:c*q.cx-z*q.cy,e=an.w*hypot(q.cx,q.cy); lo+=m-e; hi+=m+e; l[k]+=sg>0?lo:-hi; h[k]+=sg>0?hi:-lo; } }
    D dx=max(0.,max(l[0],-h[0])),dy=max(0.,max(l[1],-h[1])); return dx*dx+dy*dy>(r+a.eps+b.eps+grow+1e-6)*(r+a.eps+b.eps+grow+1e-6);
  }
  Item item(int p,int e,bool flip,bool cut){ return Item{p,(short)e,flip,cut,-1e6,1e6,-1e6,1e6}; }
  bool apartEverywhere(const Node&N,int p,int e,bool flip,bool useLP) {
    Item t=item(p,e,flip,false); const Piece&a=A(t),&b=B(t); nearest(C,a,e,b,vs); vector<int> w=vs; Plane P; D need=a.eps+b.eps+grow; Form S,T;
    for (int v:w) {
      planes(C,a,e,b,v,N.box,nullptr,P,&S,&T); D l,h; range(P.mid,N.box,l,h); if (l-ROUND>=need) continue;
      if (!useLP) return false;
      if (C.an[a.part].w>0) { t.s1=most(S,1); t.s0=-most(S,-1); t.a1=most(T,1); t.a0=-most(T,-1); if (t.s1==-INF) continue; planes(C,a,e,b,v,N.box,&t,P); }
      bool ok=false; for (int q=-1;q<P.nl&&!ok;q++) { D m=most(q<0?P.mid:P.low[q],-1); if (m==-INF || -m>=need) ok=true; } if (!ok) return false;
    }
    return true;
  }
  // no position of the box is apart by this edge, judged by ranges alone
  bool never(const Node&N,int p,int e,bool flip) { Item t=item(p,e,flip,false); const Piece&a=A(t),&b=B(t); nearest(C,a,e,b,vs); Plane P; for (int v:vs) { planes(C,a,e,b,v,N.box,nullptr,P); D l,h; range(P.up[0],N.box,l,h); if (h<-ROUND) return true; } return false; }
  void run(int cell) {
    ci=cell; C.c=&cells[cell]; C.an.clear(); for (size_t p=0;p<parts.size();p++) C.an.push_back(angleOf(p,cells[cell]));
    Node R; for (int j=0;j<nd;j++) { R.box.lo[j]=dof[j].turn?cells[cell].lo[j]:dof[j].lo; R.box.hi[j]=dof[j].turn?cells[cell].hi[j]:dof[j].hi; } R.done.assign(prs.size(),0);
    stack.clear(); stack.push_back(R); vector<Row> r,in; long steps=0;
    while (!stack.empty()) {
      Node N=move(stack.back()); stack.pop_back(); if (++steps>2000000) { fprintf(stderr,"too many rooms in one arc\n"); exit(3); }
      if (N.items.empty()) { // first cut the plane into boxes, without linear programs
        D x[MX]; for (int j=0;j<nd;j++) x[j]=(N.box.lo[j]+N.box.hi[j])/2; int left=0; bool dead=false;
        for (size_t p=0;p<prs.size()&&!dead;p++) if (!N.done[p]) { if (far(N,p)) { N.done[p]=1; continue; }
          const Piece&a=pc[prs[p].first],&b=pc[prs[p].second]; D best=-INF; int e=0; bool f=false;
          for (size_t k=0;k<a.v.size();k++) { D g=gAt(a,k,b,x); if (g>best) { best=g; e=k; f=false; } } for (size_t k=0;k<b.v.size();k++) { D g=gAt(b,k,a,x); if (g>best) { best=g; e=k; f=true; } }
          if (best>0 && apartEverywhere(N,p,e,f,false)) { N.done[p]=1; continue; }
          if (best<0) { bool may=false; for (size_t k=0;k<a.v.size()+b.v.size()&&!may;k++) if (!never(N,p,k<a.v.size()?k:k-a.v.size(),k>=a.v.size())) may=true; if (!may) dead=true; }
          left++; }
        if (dead) continue;
        int d=-1; D w=side; for (int j=0;j<nd;j++) if (!dof[j].turn && N.box.hi[j]-N.box.lo[j]>w) { w=N.box.hi[j]-N.box.lo[j]; d=j; }
        if (d>=0 && left>crowd) { Node K=N; D m=(N.box.lo[d]+N.box.hi[d])/2; N.box.hi[d]=m+LAP/2; K.box.lo[d]=m-LAP/2; stack.push_back(move(N)); stack.push_back(move(K)); continue; }
      }
      rows(N,r,nullptr); D x[MX],slack; if (!deep(r,N.box,x,slack)) continue;
      if (!tighten(N,r,1)) continue;
      if (!deep(r,N.box,x,slack)) continue;
      // pairs settled by distance, then the pair that overlaps most at the deepest point
      int bad=-1,be=-1; bool bf=false; D badv=-ROUND; vector<array<int,3>> ask; vector<D> askv;
      for (size_t p=0;p<prs.size();p++) if (!N.done[p]) {
        if (far(N,p)) { N.done[p]=1; continue; }
        const Piece&a=pc[prs[p].first],&b=pc[prs[p].second]; D best=-INF; int e=0; bool f=false;
        for (size_t k=0;k<a.v.size();k++) { D g=gAt(a,k,b,x); if (g>best) { best=g; e=k; f=false; } }
        for (size_t k=0;k<b.v.size();k++) { D g=gAt(b,k,a,x); if (g>best) { best=g; e=k; f=true; } }
        if (best>0 && apartEverywhere(N,p,e,f,false)) { N.done[p]=1; continue; }
        if (best<badv) { badv=best; bad=p; be=e; bf=f; }
        ask.push_back({(int)p,e,f}); askv.push_back(best);
      }
      if (bad<0) {
        lp.r=r; setBounds(N.box); vector<int> o(ask.size()); for (size_t k=0;k<o.size();k++) o[k]=k; sort(o.begin(),o.end(),[&](int a,int b){ return askv[a]<askv[b]; });
        for (int k:o) { if (apartEverywhere(N,ask[k][0],ask[k][1],ask[k][2],true)) { N.done[ask[k][0]]=1; continue; } bad=ask[k][0]; be=ask[k][1]; bf=ask[k][2]; break; }
      }
      if (bad<0) { // a room: every pair is settled
        if (!tighten(N,r,4)) continue; rows(N,r,&in);
        Room M; M.cell=ci; M.out=r; M.in=in; M.dead=false; M.near=false; M.items=N.items; for (int j=0;j<nd;j++) { M.lo[j]=N.box.lo[j]; M.hi[j]=N.box.hi[j]; }
        vector<Row> all=r; all.insert(all.end(),in.begin(),in.end()); D s; bool ok=deep(all,N.box,M.x,s); M.slack=s; M.inner=ok && s>1e-8; if (M.inner) M.inner=holds(all,N.box,M.x);
        M.in=all; cells[ci].rooms.push_back(rooms.size()); rooms.push_back(move(M)); continue;
      }
      // split by the edge that keeps the pair apart. Best edge first, earlier edges are excluded by cuts.
      const Piece&a=pc[prs[bad].first],&b=pc[prs[bad].second]; vector<array<D,3>> e; for (size_t k=0;k<a.v.size();k++) e.push_back({gAt(a,k,b,x),(D)k,0}); for (size_t k=0;k<b.v.size();k++) e.push_back({gAt(b,k,a,x),(D)k,1});
      (void)be; (void)bf; sort(e.begin(),e.end(),[](const array<D,3>&p,const array<D,3>&q){ return p[0]>q[0]; });
      N.done[bad]=1; vector<Node> kids; Node base=N;
      lp.r=r; setBounds(N.box);
      for (auto&q:e) {
        Node K=base; K.items.push_back(item(bad,(int)q[1],q[2]>0,false)); 
        // skip an edge that can never do it
        Item t=K.items.back(); const Piece&pa=A(t),&pb=B(t); nearest(C,pa,t.edge,pb,vs); Plane P; bool no=false; vector<int> w=vs;
        for (int v:w) { planes(C,pa,t.edge,pb,v,N.box,nullptr,P); D l,h; range(P.up[0],N.box,l,h); if (h<-ROUND) { no=true; break; } D m=most(P.up[0],1); if (m<0) { no=true; break; } }
        if (no) continue;
        kids.push_back(K); base.items.push_back(item(bad,(int)q[1],q[2]>0,true));
      }
      for (size_t k=kids.size();k-->0;) stack.push_back(move(kids[k]));
    }
  }
  bool holds(const vector<Row>&r,const Box&b,const D*x) { for (auto&q:r) { D s=-q.b; for (int j=0;j<nd;j++) s+=q.a[j]*x[j]; if (s>-ROUND) return false; } for (int j=0;j<nd;j++) if (x[j]<b.lo[j]-1e-12||x[j]>b.hi[j]+1e-12) return false; return true; }
};
Work W;

// ---- Cells ----
int newCell(const D*lo,const D*hi) { Cell c; for (int j=0;j<nd;j++) { c.lo[j]=lo[j]; c.hi[j]=hi[j]; } c.dim=-1; c.open=false; c.kid[0]=c.kid[1]=-1; cells.push_back(c); return cells.size()-1; }
int root=-1;
// The root grid is a tree of halvings of the index range, so that initial cells need not be a power of two.
int build(vector<array<int,2>> ix) {
  D lo[MX],hi[MX]; for (int j=0;j<nd;j++) { lo[j]=dof[j].lo; hi[j]=dof[j].hi; if (dof[j].turn) { D s=(dof[j].hi-dof[j].lo)/dof[j].cells; lo[j]=dof[j].lo+s*ix[j][0]; hi[j]=ix[j][1]==dof[j].cells?dof[j].hi:dof[j].lo+s*ix[j][1]; } }
  int id=newCell(lo,hi),d=-1,best=1; for (int j=0;j<nd;j++) if (dof[j].turn && ix[j][1]-ix[j][0]>best) { best=ix[j][1]-ix[j][0]; d=j; }
  if (d<0) return id; int m=(ix[d][0]+ix[d][1])/2; auto a=ix,b=ix; a[d][1]=m; b[d][0]=m; cells[id].dim=d; int p=build(a),q=build(b); cells[id].kid[0]=p; cells[id].kid[1]=q; return id;
}
void touching(int id,const D*lo,const D*hi,vector<int>&out) { const Cell&c=cells[id]; for (int j=0;j<nd;j++) if (dof[j].turn && (c.lo[j]>hi[j]+1e-12||c.hi[j]<lo[j]-1e-12)) return; if (c.dim<0) { out.push_back(id); return; } int a=c.kid[0],b=c.kid[1]; touching(a,lo,hi,out); touching(b,lo,hi,out); }
long openCount=0;
void openCell(int id) { if (cells[id].open) return; cells[id].open=true; openCount++; W.run(id); }

// ---- Links between rooms ----
// shift: whole turns added to the second room's angles
bool meet(const Room&a,const Room&b,const int*turns,bool inner,D*x,D&slack) {
  Box bx; for (int j=0;j<nd;j++) { D s=turns[j]?turns[j]*(dof[j].hi-dof[j].lo):0; D l=max(a.lo[j],b.lo[j]+s),h=min(a.hi[j],b.hi[j]+s); if (l>h) { if (l>h+1e-9) return false; D m=(l+h)/2; l=h=m; if (inner) { } } bx.lo[j]=l; bx.hi[j]=h; }
  vector<Row> r=inner?a.in:a.out; for (auto&q:inner?b.in:b.out) { Row k=q; for (int j=0;j<nd;j++) if (turns[j]) k.b+=k.a[j]*turns[j]*(dof[j].hi-dof[j].lo); r.push_back(k); }
  if (!W.deep(r,bx,x,slack)) return false; if (!inner) return true; return slack>1e-8 && W.holds(r,bx,x);
}
void linkRooms(int a,int b,const int*turns) {
  if (rooms[a].dead||rooms[b].dead) return; D x[MX],s; if (!meet(rooms[a],rooms[b],turns,false,x,s)) return;
  int f=1; if (rooms[a].inner&&rooms[b].inner&&meet(rooms[a],rooms[b],turns,true,x,s)) f=3;
  int code=0,back=0,m=1; for (int j=0;j<nd;j++) { code+=(turns[j]+1)*m; back+=(1-turns[j])*m; m*=3; }
  rooms[a].nb.push_back({b,code,f}); rooms[b].nb.push_back({a,back,f});
}
void decode(int code,int*t){ for (int j=0;j<nd;j++) { t[j]=code%3-1; code/=3; } }
// Link all rooms of a cell with rooms of touching open cells. each: open cells first if asked.
void linkCell(int id) {
  const auto R=cells[id].rooms; int z[MX]; for (int j=0;j<MX;j++) z[j]=0;
  for (size_t i=0;i<R.size();i++) for (size_t k=i+1;k<R.size();k++) linkRooms(R[i],R[k],z);
  vector<int> cyc; for (int j=0;j<nd;j++) if (dof[j].turn&&dof[j].cyclic) cyc.push_back(j);
  int n=1; for (size_t k=0;k<cyc.size();k++) n*=3;
  for (int q=0;q<n;q++) {
    int t[MX]; for (int j=0;j<MX;j++) t[j]=0; int m=q; bool skip=false; D lo[MX],hi[MX]; for (int j=0;j<nd;j++) { lo[j]=cells[id].lo[j]; hi[j]=cells[id].hi[j]; }
    for (int j:cyc) { t[j]=m%3-1; m/=3; D p=dof[j].hi-dof[j].lo; lo[j]-=t[j]*p; hi[j]-=t[j]*p; if (hi[j]<dof[j].lo-1e-9||lo[j]>dof[j].hi+1e-9) skip=true; }
    if (skip) continue; vector<int> o; touching(root,lo,hi,o);
    for (int c:o) { if (!cells[c].open) continue; if (c==id && q==(n-1)/2) continue; if (c==id) { // a cell that touches itself round the circle
          for (int a:R) for (int b:cells[c].rooms) { bool first=false; for (int j:cyc) if (t[j]) { first=t[j]>0; break; } if (first) linkRooms(a,b,t); } continue; }
      bool any=false; for (int j=0;j<nd;j++) if (t[j]) any=true; (void)any;
      for (int a:R) for (int b:cells[c].rooms) linkRooms(a,b,t); }
  }
}
void split(int id) {
  int d=-1; D best=0; for (int j=0;j<nd;j++) if (dof[j].turn) { D w=(cells[id].hi[j]-cells[id].lo[j])*dof[j].reach; if (w>best) { best=w; d=j; } }
  for (int r:cells[id].rooms) { rooms[r].dead=true; rooms[r].out.clear(); rooms[r].in.clear(); rooms[r].items.clear(); rooms[r].nb.clear(); } cells[id].rooms.clear(); cells[id].open=false;
  D lo[MX],hi[MX]; for (int j=0;j<nd;j++) { lo[j]=cells[id].lo[j]; hi[j]=cells[id].hi[j]; } D m=(lo[d]+hi[d])/2,h=hi[d]; hi[d]=m; int a=newCell(lo,hi); hi[d]=h; lo[d]=m; int b=newCell(lo,hi);
  cells[id].dim=d; cells[id].kid[0]=a; cells[id].kid[1]=b;
}
bool canSplit(int id){ for (int j=0;j<nd;j++) if (dof[j].turn && (cells[id].hi[j]-cells[id].lo[j])*dof[j].reach>2*minArc) return true; return false; }

// ---- Components with winding ----
struct Comp { vector<int> of; int n; vector<vector<array<int,MX>>> loops; };
Comp components(int bit) {
  Comp C; C.of.assign(rooms.size(),-1); C.n=0; vector<array<int,MX>> pot(rooms.size());
  for (size_t s=0;s<rooms.size();s++) { if (rooms[s].dead||C.of[s]>=0||(bit==2&&!rooms[s].inner)) continue; int id=C.n++; C.loops.push_back({}); vector<int> st{(int)s}; C.of[s]=id; pot[s].fill(0); set<array<int,MX>> seen;
    while (!st.empty()) { int a=st.back(); st.pop_back(); for (auto&e:rooms[a].nb) { int b=e[0]; if (rooms[b].dead||!(e[2]&bit)) continue; int t[MX]; decode(e[1],t); array<int,MX> q=pot[a]; for (int j=0;j<nd;j++) q[j]-=t[j]; if (C.of[b]<0) { C.of[b]=id; pot[b]=q; st.push_back(b); } else { array<int,MX> d; d.fill(0); bool nz=false; for (int j=0;j<nd;j++) { d[j]=q[j]-pot[b][j]; if (d[j]) nz=true; } if (nz) { for (int j=0;j<nd;j++) if (d[j]) { if (d[j]<0) for (int k=0;k<nd;k++) d[k]=-d[k]; break; } if (seen.size()<20) seen.insert(d); } } } }
    C.loops.back().assign(seen.begin(),seen.end()); }
  return C;
}
bool inBox(const Room&r,const Goal&g,bool inner,D*x) { Box b; for (int j=0;j<nd;j++) { b.lo[j]=max(r.lo[j],g.lo[j]); b.hi[j]=min(r.hi[j],g.hi[j]); if (b.lo[j]>b.hi[j]) return false; } D s; const auto&q=inner?r.in:r.out; if (!W.deep(q,b,x,s)) return false; return !inner||(s>1e-8&&W.holds(q,b,x)); }
int startRoom(bool inner) { for (size_t i=0;i<rooms.size();i++) if (!rooms[i].dead) { bool in=true; for (int j=0;j<nd&&in;j++) if (startX[j]<rooms[i].lo[j]-1e-9||startX[j]>rooms[i].hi[j]+1e-9) in=false; if (!in) continue; const auto&q=inner?rooms[i].in:rooms[i].out; if (inner&&!rooms[i].inner) continue; for (auto&r:q) { D s=-r.b; for (int j=0;j<nd;j++) s+=r.a[j]*startX[j]; if (s>(inner?0:1e-8)) { in=false; break; } } if (in) return i; } return -1; }

static void pr(const D*x,FILE*f=stdout){ fprintf(f,"["); for (int j=0;j<nd;j++) fprintf(f,"%s%.12g",j?",":"",x[j]); fprintf(f,"]"); }

int main(int argc,char**argv) {
  string w; auto t0=chrono::steady_clock::now(); auto sec=[&]{ return chrono::duration<double>(chrono::steady_clock::now()-t0).count(); };
  vector<bool> ign;
  while (cin>>w) {
    if (w=="dofs") { cin>>nd; if (nd+1>MX) { fprintf(stderr,"too many freedoms\n"); return 2; } dof.resize(nd); for (auto&d:dof) { string k; cin>>k>>d.lo>>d.hi>>d.cells; d.turn=k!="S"; d.cyclic=k=="C"; d.reach=0; } }
    else if (w=="part") { Part p; cin>>p.name>>p.sx>>p.tx>>p.sy>>p.ty>>p.a0; int k; cin>>k; while (k--) { int d; D r; cin>>d>>r; p.turn.push_back({d,r}); } parts.push_back(p); }
    else if (w=="piece") { Piece p; int n; cin>>p.part>>p.layer>>p.eps>>n; p.v.resize(n); for (auto&v:p.v) cin>>v[0]>>v[1]; pc.push_back(p); }
    else if (w=="start") for (int j=0;j<nd;j++) cin>>startX[j];
    else if (w=="goal") { Goal g; cin>>g.name; for (int j=0;j<nd;j++) cin>>g.lo[j]>>g.hi[j]; goals.push_back(g); }
    else if (w=="minarc") cin>>minArc; else if (w=="maxsec") cin>>maxSec; else if (w=="maxcells") cin>>maxCells; else if (w=="mode") cin>>mode; else if (w=="grow") cin>>grow; else if (w=="verbose") cin>>verbose; else if (w=="crowd") cin>>crowd; else if (w=="side") cin>>side;
    else { fprintf(stderr,"unknown word %s\n",w.c_str()); return 2; }
  }
  for (auto&p:pc) { int n=p.v.size(); D x0=INF,x1=-INF,y0=INF,y1=-INF; for (auto&v:p.v) { x0=min(x0,v[0]); x1=max(x1,v[0]); y0=min(y0,v[1]); y1=max(y1,v[1]); } p.cx=(x0+x1)/2; p.cy=(y0+y1)/2; p.rad=0; D far=0;
    for (auto&v:p.v) { p.rad=max(p.rad,hypot(v[0]-p.cx,v[1]-p.cy)); far=max(far,hypot(v[0],v[1])); }
    for (int k=0;k<n;k++) { D dx=p.v[(k+1)%n][0]-p.v[k][0],dy=p.v[(k+1)%n][1]-p.v[k][1],l=hypot(dx,dy); if (l<1e-9) { fprintf(stderr,"short edge\n"); return 2; } D nx=dy/l,ny=-dx/l; p.nrm.push_back({nx,ny}); p.h.push_back(nx*p.v[k][0]+ny*p.v[k][1]); p.ang.push_back(atan2(ny,nx)); 
      for (auto&v:p.v) if (nx*v[0]+ny*v[1]>p.h.back()+1e-7) { fprintf(stderr,"piece of %s is not convex and counterclockwise\n",parts[p.part].name.c_str()); return 2; } }
    for (auto&t:parts[p.part].turn) dof[t.first].reach=max(dof[t.first].reach,fabs(t.second)*far); }
  for (size_t a=0;a<pc.size();a++) for (size_t b=a+1;b<pc.size();b++) { if (pc[a].part==pc[b].part||pc[a].layer!=pc[b].layer) continue; const Part&p=parts[pc[a].part],&q=parts[pc[b].part]; bool fa=p.sx<0&&p.sy<0&&p.turn.empty(),fb=q.sx<0&&q.sy<0&&q.turn.empty(); if (fa&&fb) continue; prs.push_back({(int)a,(int)b}); }
  // The error bounds need arcs of half width at most one radian for every part and every pair.
  { int nt=0; for (auto&d:dof) nt+=d.turn; for (int j=0;j<nd;j++) if (dof[j].turn) { D r=0; for (auto&p:parts) for (auto&t:p.turn) if (t.first==j) r=max(r,fabs(t.second)); dof[j].cells=max(dof[j].cells,(int)ceil((dof[j].hi-dof[j].lo)*r*nt)); } }
  vector<array<int,2>> ix(nd,{0,1}); for (int j=0;j<nd;j++) if (dof[j].turn) ix[j]={0,dof[j].cells}; root=build(ix);
  if (side<=0) for (auto&d:dof) if (!d.turn) side=max(side,(d.hi-d.lo)/50);
  // mode 0: does the start reach goal 0?  mode 1: the whole map.
  string verdict="undecided"; int round=0; vector<D> goalx(MX); vector<int> todo; { D lo[MX],hi[MX]; for (int j=0;j<nd;j++) { lo[j]=dof[j].lo; hi[j]=dof[j].hi; } if (mode==1) touching(root,lo,hi,todo); else { vector<int> o; touching(root,startX,startX,o); todo=o; } }
  vector<int> path; vector<D> gx(MX); D widest=-1;
  auto openAll=[&](vector<int> list){ for (int c:list) if (!cells[c].open) { openCell(c); linkCell(c); } };
  // mode 0 opens cells only when the outer map reaches their border
  auto border=[&](int r,vector<int>&need) { const Room&R=rooms[r]; D lo[MX],hi[MX]; vector<int> cyc; for (int j=0;j<nd;j++) if (dof[j].cyclic) cyc.push_back(j); int n=1; for (size_t k=0;k<cyc.size();k++) n*=3; for (int q=0;q<n;q++) { int m=q; for (int j=0;j<nd;j++) { lo[j]=R.lo[j]-1e-9; hi[j]=R.hi[j]+1e-9; } for (int j:cyc) { int t=m%3-1; m/=3; D p=dof[j].hi-dof[j].lo; lo[j]-=t*p; hi[j]-=t*p; } vector<int> o; touching(root,lo,hi,o); for (int c:o) if (!cells[c].open) need.push_back(c); } };
  int gcur=0; (void)gcur;
  while (true) {
    openAll(todo); todo.clear(); round++;
    if (mode==0) {
      int s=startRoom(false); if (s<0) { verdict="start is not legal"; break; }
      // outer flood, opening cells on the way; cost counts links that are not proved real
      vector<int> cost,prev; vector<char> isGoal;
      while (true) {
        cost.assign(rooms.size(),1<<29); prev.assign(rooms.size(),-1); deque<int> q; for (size_t i=0;i<rooms.size();i++) if (!rooms[i].dead) { bool in=true; for (int j=0;j<nd&&in;j++) if (startX[j]<rooms[i].lo[j]-1e-9||startX[j]>rooms[i].hi[j]+1e-9) in=false; if (!in) continue; for (auto&r:rooms[i].out) { D v=-r.b; for (int j=0;j<nd;j++) v+=r.a[j]*startX[j]; if (v>1e-8) { in=false; break; } } if (!in) continue; bool real=rooms[i].inner; if (real) for (auto&r:rooms[i].in) { D v=-r.b; for (int j=0;j<nd;j++) v+=r.a[j]*startX[j]; if (v>0) { real=false; break; } } cost[i]=real?0:1; if (real) q.push_front(i); else q.push_back(i); }
        vector<int> need; vector<char> done(rooms.size(),0);
        while (!q.empty()) { int a=q.front(); q.pop_front(); if (done[a]) continue; done[a]=1; border(a,need); for (auto&e:rooms[a].nb) { int b=e[0]; if (rooms[b].dead) continue; int c=cost[a]+(e[2]&2?0:1); if (c<cost[b]) { cost[b]=c; prev[b]=a; if (c==cost[a]) q.push_front(b); else q.push_back(b); } } }
        if (need.empty()) break; sort(need.begin(),need.end()); need.erase(unique(need.begin(),need.end()),need.end()); openAll(need); if (openCount>maxCells||sec()>maxSec) break;
      }
      int best=-1,bc=1<<29; bool real=false; for (size_t i=0;i<rooms.size();i++) if (!rooms[i].dead&&cost[i]<1<<29) for (auto&g:goals) { D x[MX]; if (!inBox(rooms[i],g,false,x)) continue; int c=cost[i]; bool rr=rooms[i].inner&&inBox(rooms[i],g,true,x); if (!rr) c++; if (c<bc) { bc=c; best=i; real=rr; for (int j=0;j<nd;j++) gx[j]=x[j]; } }
      if (best<0) { verdict=(openCount>maxCells||sec()>maxSec)?"undecided":"impossible"; break; }
      path.clear(); for (int a=best;a>=0;a=prev[a]) path.push_back(a); reverse(path.begin(),path.end());
      if (verbose) fprintf(stderr,"round %d cells %ld rooms %zu doubtful links on the best way %d  %.1fs\n",round,openCount,rooms.size(),bc,sec());
      if (bc==0&&real) { verdict="solvable"; break; }
      // refine where the best way is not proved
      set<int> cut; for (size_t i=0;i<path.size();i++) { int a=path[i]; bool weak=(i==0&&cost[a]>0)||(i+1==path.size()&&!real); if (i&&cost[a]>cost[path[i-1]]) { weak=true; cut.insert(rooms[path[i-1]].cell); } if (weak) cut.insert(rooms[a].cell); }
      vector<int> go; for (int c:cut) if (canSplit(c)) go.push_back(c); if (go.empty()||openCount>maxCells||sec()>maxSec) { verdict="undecided"; break; }
      for (int c:go) { split(c); todo.push_back(cells[c].kid[0]); todo.push_back(cells[c].kid[1]); }
      // drop links to rooms that are gone
      for (auto&r:rooms) if (!r.dead) r.nb.erase(remove_if(r.nb.begin(),r.nb.end(),[&](const array<int,3>&e){ return rooms[e[0]].dead; }),r.nb.end());
    } else {
      Comp O=components(1),I=components(2); vector<set<int>> ins(O.n); for (size_t i=0;i<rooms.size();i++) if (!rooms[i].dead&&rooms[i].inner) ins[O.of[i]].insert(I.of[i]);
      set<int> cut; long doubt=0; for (size_t i=0;i<rooms.size();i++) if (!rooms[i].dead) { int o=O.of[i]; if (!rooms[i].inner&&(ins[o].size()!=1||mode==2)) { cut.insert(rooms[i].cell); doubt++; } if (ins[o].size()>1) for (auto&e:rooms[i].nb) if (!(e[2]&2)) { if (rooms[i].inner&&rooms[e[0]].inner&&I.of[i]==I.of[e[0]]) continue; cut.insert(rooms[i].cell); cut.insert(rooms[e[0]].cell); doubt++; } }
      int many=0,none=0; for (auto&s:ins) { if (s.size()>1) many++; if (s.empty()) none++; }
      if (verbose) fprintf(stderr,"round %d cells %ld outer %d inner %d outer with several inner %d with none %d  %.1fs\n",round,openCount,O.n,I.n,many,none,sec());
      if (!many&&!none) { verdict="settled"; break; }
      vector<int> go; for (int c:cut) if (canSplit(c)) go.push_back(c); if (go.empty()||openCount>maxCells||sec()>maxSec) { verdict=many?"undecided":"settled up to slivers"; break; }
      for (int c:go) { split(c); todo.push_back(cells[c].kid[0]); todo.push_back(cells[c].kid[1]); }
      for (auto&r:rooms) if (!r.dead) r.nb.erase(remove_if(r.nb.begin(),r.nb.end(),[&](const array<int,3>&e){ return rooms[e[0]].dead; }),r.nb.end());
    }
  }
  long live=0,inn=0,lc=0; for (auto&r:rooms) if (!r.dead) { live++; if (r.inner) inn++; } for (auto&c:cells) if (c.open) lc++;
  printf("{\"verdict\":\"%s\",\"cells\":%ld,\"opened\":%ld,\"rooms\":%ld,\"inner_rooms\":%ld,\"rounds\":%d,\"lps\":%ld,\"lps_given_up\":%ld,\"seconds\":%.2f",verdict.c_str(),lc,openCount,live,inn,round,lpCount,lpFail,sec());
  // did the outer map touch the edge of the window of a shift?
  printf(",\"window_touched\":["); { bool first=true; for (int j=0;j<nd;j++) if (!dof[j].turn||!dof[j].cyclic) for (int s=0;s<2;s++) { bool hit=false; for (auto&r:rooms) if (!r.dead&&(s?r.hi[j]>=dof[j].hi-1e-7:r.lo[j]<=dof[j].lo+1e-7)) { hit=true; break; } if (hit) { printf("%s[%d,%d]",first?"":",",j,s); first=false; } } } printf("]");
  if (verdict=="solvable") {
    vector<array<D,MX>> way; array<D,MX> p; for (int j=0;j<MX;j++) p[j]=j<nd?startX[j]:0; way.push_back(p); int tot[MX]; for (int j=0;j<MX;j++) tot[j]=0;
    for (size_t i=1;i<path.size();i++) { for (auto&e:rooms[path[i-1]].nb) if (e[0]==path[i]&&(e[2]&2)) { int t[MX]; decode(e[1],t); D x[MX],s; if (!meet(rooms[path[i-1]],rooms[path[i]],t,true,x,s)) continue; for (int j=0;j<nd;j++) p[j]=x[j]+tot[j]*(dof[j].hi-dof[j].lo); way.push_back(p); for (int j=0;j<nd;j++) tot[j]+=t[j]; break; } }
    for (int j=0;j<nd;j++) p[j]=gx[j]+tot[j]*(dof[j].hi-dof[j].lo); way.push_back(p);
    printf(",\"path\":["); for (size_t i=0;i<way.size();i++) { if (i) printf(","); pr(way[i].data()); } printf("]");
  }
  if (mode>=1) {
    Comp O=components(1),I=components(2); vector<map<int,int>> ins(O.n); vector<int> size(O.n,0),loose(O.n,0); vector<array<array<D,2>,MX>> ext(O.n); for (auto&e:ext) for (auto&q:e) q={INF,-INF};
    for (size_t i=0;i<rooms.size();i++) if (!rooms[i].dead) { int o=O.of[i]; size[o]++; if (rooms[i].inner) ins[o][I.of[i]]++; else loose[o]++; for (int j=0;j<nd;j++) { ext[o][j][0]=min(ext[o][j][0],rooms[i].lo[j]); ext[o][j][1]=max(ext[o][j][1],rooms[i].hi[j]); } }
    auto loops=[&](const vector<array<int,MX>>&l){ printf("["); for (size_t k=0;k<l.size();k++) { printf("%s[",k?",":""); for (int j=0;j<nd;j++) printf("%s%d",j?",":"",l[k][j]); printf("]"); } printf("]"); };
    printf(",\"components\":["); for (int o=0;o<O.n;o++) { printf("%s{\"rooms\":%d,\"unproved_rooms\":%d,\"extent\":[",o?",":"",size[o],loose[o]); for (int j=0;j<nd;j++) printf("%s[%.9g,%.9g]",j?",":"",ext[o][j][0],ext[o][j][1]); printf("],\"loops\":"); loops(O.loops[o]); printf(",\"inner\":["); bool f=true; for (auto&k:ins[o]) { printf("%s{\"rooms\":%d,\"loops\":",f?"":",",k.second); f=false; loops(I.loops[k.first]); D best=-INF; int b=-1; for (size_t i=0;i<rooms.size();i++) if (!rooms[i].dead&&rooms[i].inner&&I.of[i]==k.first&&rooms[i].slack>best) { best=rooms[i].slack; b=i; } printf(",\"deepest\":"); pr(rooms[b].x); printf(",\"clearance\":%.6g}",best); } printf("]}"); } printf("]");
    // which component holds each asked point or box
    printf(",\"places\":["); bool f=true; for (auto&g:goals) { set<int> a,b; D x[MX]; for (size_t i=0;i<rooms.size();i++) if (!rooms[i].dead) { if (inBox(rooms[i],g,false,x)) a.insert(O.of[i]); if (rooms[i].inner&&inBox(rooms[i],g,true,x)) b.insert(I.of[i]); } printf("%s{\"name\":\"%s\",\"outer\":[",f?"":",",g.name.c_str()); f=false; bool q=true; for (int k:a) { printf("%s%d",q?"":",",k); q=false; } printf("],\"inner\":["); q=true; for (int k:b) { printf("%s%d",q?"":",",k); q=false; } printf("]}"); } printf("]");
  }
  printf("}\n"); return 0;
}
