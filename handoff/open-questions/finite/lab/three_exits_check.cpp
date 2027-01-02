// Independent check of three-tilt certificates. Opens the cells of every route and slides the bead cell by cell.
// Input per line: n, out-masks, arrival axes, arrival signs, ranks on X,Y,Z, then per arc (type,U,V,dir).
// Passes when, from every pad, the first returns are exactly the out-neighbours, each with one shortest word of length 3.
#include <bits/stdc++.h>
using namespace std;
static vector<unsigned char> g; static int D[3]; static vector<int> touched;
int main(){ string l; long tot=0,bad=0; long long cellsum=0; map<int,long> plane;
  while(getline(cin,l)){ stringstream s(l); int n; if(!(s>>n)) continue; tot++; vector<int> v; int x; while(s>>x) v.push_back(x); if(s.fail()&&!s.eof()){bad++; cout<<"BAD "<<l<<"\n"; continue;}
    int p=0; vector<int> row(v.begin(),v.begin()+n); p=n; p+=n; vector<int> sg(v.begin()+p,v.begin()+p+n); p+=n; int rk[3][12]; for(int w=0;w<3;w++)for(int i=0;i<n;i++) rk[w][i]=v[p++];
    struct R{int i,j,t,U,V,d; double h;}; vector<R> r; int np=0; bool fail=false;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(row[i]>>j&1){ R q{i,j,v[p],v[p+1],v[p+2],v[p+3],0}; p+=4; if(q.t){ np++; int a=rk[q.U][i],b=rk[q.U][j]; // height between or beyond
          if(sg[j]>0) q.h= q.d>0? a+.5 : min(a,b)-.5; else q.h= q.d<0? a-.5 : max(a,b)+.5; } r.push_back(q);}
    plane[np]++; map<pair<double,int>,int> m[3]; for(int w=0;w<3;w++){ for(int i=0;i<n;i++) m[w][{rk[w][i],-1}]=0; for(size_t e=0;e<r.size();e++) if(r[e].t&&r[e].U==w) m[w][{r[e].h,(int)e}]=0; int k=0; for(auto&z:m[w]) z.second=12*(++k); D[w]=12*(k+1)+2; }
    size_t N=(size_t)D[0]*D[1]*D[2]; if(g.size()<N) g.resize(N); auto id=[&](const int*c){return ((size_t)c[0]*D[1]+c[1])*D[2]+c[2];};
    int st[3]={D[1]*D[2],D[2],1}; touched.clear(); auto open=[&](size_t c){ if(!g[c]){g[c]=1;touched.push_back(c);} };
    vector<size_t> pad(n); vector<array<int,3>> P(n); for(int i=0;i<n;i++){ for(int w=0;w<3;w++) P[i][w]=m[w][{rk[w][i],-1}]; pad[i]=id(P[i].data()); open(pad[i]); }
    for(size_t e=0;e<r.size();e++){ auto&q=r[e]; int W=3-q.U-q.V; array<int,3> c=P[q.i]; int ax[3]={q.U,q.V,q.t?q.U:W}; int to[3]={q.t?m[q.U][{q.h,(int)e}]:P[q.j][q.U],P[q.j][q.V],q.t?P[q.j][q.U]:P[q.j][W]};
      for(int t=0;t<3;t++){ int w=ax[t],d=to[t]>c[w]?1:-1; if(to[t]==c[w]){fail=true;break;} if(t) open(id(c.data())-d*st[w]); while(c[w]!=to[t]){ open(id(c.data())); c[w]+=d; } open(id(c.data())); } if(c!=P[q.j]) fail=true; }
    { // route table conditions, from the corner points alone
      map<array<int,3>,vector<array<int,4>>> L; auto key=[&](const array<int,3>&c,int w){ array<int,3> k=c; k[w]=-1-w; return k; }; vector<array<array<int,3>,4>> pts(r.size());
      for(size_t e=0;e<r.size();e++){ auto&q=r[e]; int W=3-q.U-q.V; array<int,3> c=P[q.i]; pts[e][0]=c; c[q.U]=q.t?m[q.U][{q.h,(int)e}]:P[q.j][q.U]; pts[e][1]=c; c[q.V]=P[q.j][q.V]; pts[e][2]=c; pts[e][3]=P[q.j]; int ax[3]={q.U,q.V,q.t?q.U:W};
        for(int t=0;t<3;t++) L[key(pts[e][t],ax[t])].push_back({t,(int)e,pts[e][t+1][ax[t]]>pts[e][t][ax[t]]?1:-1,t==0?q.i:t==2?q.j:-1}); }
      bool okt=true; struct Q{int lo,hi,t,e,d,p;}; map<array<int,3>,vector<Q>> I; for(size_t e=0;e<r.size();e++){ auto&q=r[e]; int ax[3]={q.U,q.V,q.t?q.U:3-q.U-q.V}; for(int t=0;t<3;t++){ int w=ax[t],x=pts[e][t][w],y=pts[e][t+1][w]; I[key(pts[e][t],w)].push_back({min(x,y),max(x,y),t,(int)e,y>x,t==0?q.i:t==2?q.j:-1}); } }
      for(auto&z:I) for(size_t x=0;x<z.second.size();x++) for(size_t y=0;y<x;y++){ Q&f=z.second[x],&h=z.second[y]; if(max(f.lo,h.lo)>min(f.hi,h.hi)) continue; if(f.t==h.t&&f.p==h.p&&((f.t==0&&f.d!=h.d)||(f.t==2&&f.d==h.d))) continue; okt=false; }
      auto has=[&](const array<int,3>&c,int w,int pad_){ auto it=I.find(key(c,w)); if(it==I.end()) return false; for(auto&f:it->second) if(f.lo<=c[w]&&c[w]<=f.hi&&!(pad_>=0&&f.t!=1&&f.p==pad_)) return true; return false; };
      for(int i=0;i<n;i++) for(int w=0;w<3;w++) if(has(P[i],w,i)) okt=false;
      for(size_t e=0;e<r.size();e++){ auto&q=r[e]; int W=3-q.U-q.V; if(has(pts[e][1],W,-1)||has(pts[e][2],q.t?W:q.U,-1)) okt=false; }
      if(!okt) fail=true; }
    cellsum+=touched.size(); set<size_t> ps(pad.begin(),pad.end()); if((int)ps.size()!=n) fail=true;
    for(int i=0;i<n&&!fail;i++){ map<size_t,long> lev; lev[pad[i]]=1; set<size_t> seen{pad[i]}; map<int,pair<int,long>> out; int dep=0;
      while(!lev.empty()){ dep++; map<size_t,long> nx; for(auto&z:lev) for(int w=0;w<3;w++)for(int d=-1;d<=1;d+=2){ size_t c=z.first; while(g[c+d*st[w]]) c+=d*st[w];
            int hit=-1; for(int j=0;j<n;j++) if(j!=i&&pad[j]==c) hit=j; if(hit>=0){ auto it=out.find(hit); if(it==out.end()) out[hit]={dep,z.second}; else if(it->second.first==dep) it->second.second+=z.second; } else if(!seen.count(c)) nx[c]+=z.second; }
        for(auto&z:nx) seen.insert(z.first); lev.swap(nx); }
      int mask=0; for(auto&o:out){ mask|=1<<o.first; if(o.second!=make_pair(3,1L)) fail=true; } if(mask!=row[i]) fail=true; }
    for(int c:touched) g[c]=0; if(fail){bad++; cout<<"BAD "<<l<<"\n";} }
  cout<<"checked "<<tot<<" failed "<<bad<<" mean cells "<<(tot?cellsum/tot:0)<<" graphs by number of in-plane routes:"; for(auto&z:plane) cout<<" "<<z.first<<":"<<z.second; cout<<"\n"; }
