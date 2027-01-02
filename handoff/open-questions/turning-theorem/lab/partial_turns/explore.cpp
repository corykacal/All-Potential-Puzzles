// Map of a turning puzzle whose turns may stop partway.
//
// A layout is a list of round cuts, on a ball (caps around axes through the center) or on a flat tray (discs).
// The pieces are the cells into which the cuts divide the surface. Cells outside every cut never move.
// Turn j is open when no piece crosses cut j. Turn j then takes along everything inside cut j, by any angle.
// A match is an angle at which the pieces inside cut j no longer cross another cut k that crosses cut j. The list keeps
// every match, also when turn k is still blocked from elsewhere, because two turns may have to line up before k opens.
// A stop is a listed position in which two turns with crossing cuts are open. Only stops are counted as positions.
//
// Input on standard input, one layout:
//   ball|flat  n  e  g  p  cap  out
//   n lines: center (ball: x y z, any length; flat: x y) and radius (ball: degrees)
//   e lines: stored cut: k j angle     (the image of cut k after turning about j, kept only inside cut j)
//   g lines: glue: two cells named by the cuts that contain them, such as 0 01 (the body of disc 0 and its overlap with 1)
//   p lines: paint: a cell and a color number. With p = -1 every piece is told apart and its direction counts.
//            With p >= 0 pieces of one color and one shape look alike, and unlisted pieces have color 0.
//   cap: largest number of positions to list. out: a file name for the whole map, or - for none
// Output: one line of key=value pairs. See README.md.
#include <bits/stdc++.h>
using namespace std;
typedef array<double,9> M;            // row-major 3x3. Flat motions are affine: last row 0 0 1.
typedef array<double,3> V;
static const double TOL=1e-8, PI=acos(-1.0);
static bool BALL;
static V mul(const M&m,const V&v){return {m[0]*v[0]+m[1]*v[1]+m[2]*v[2],m[3]*v[0]+m[4]*v[1]+m[5]*v[2],m[6]*v[0]+m[7]*v[1]+m[8]*v[2]};}
static M mul(const M&a,const M&b){M r;for(int i=0;i<3;i++)for(int j=0;j<3;j++){r[3*i+j]=0;for(int k=0;k<3;k++)r[3*i+j]+=a[3*i+k]*b[3*k+j];}return r;}
static double dot(const V&a,const V&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
static V cross(const V&a,const V&b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
static V unit(V a){double l=sqrt(dot(a,a));return {a[0]/l,a[1]/l,a[2]/l};}
static M rot(const V&c,double t){
  double C=cos(t),S=sin(t);
  if(!BALL) return {C,-S,c[0]-C*c[0]+S*c[1], S,C,c[1]-S*c[0]-C*c[1], 0,0,1};
  double x=c[0],y=c[1],z=c[2],D=1-C;
  return {C+x*x*D,x*y*D-z*S,x*z*D+y*S, y*x*D+z*S,C+y*y*D,y*z*D-x*S, z*x*D-y*S,z*y*D+x*S,C+z*z*D};
}
static double ang(const V&c,const V&p,const V&q){ // turn about c that carries the direction of p to that of q
  double s,co;
  if(BALL){s=dot(c,cross(p,q));co=dot(p,q)-dot(c,p)*dot(c,q);}
  else{double ax=p[0]-c[0],ay=p[1]-c[1],bx=q[0]-c[0],by=q[1]-c[1];s=ax*by-ay*bx;co=ax*bx+ay*by;}
  double a=atan2(s,co); if(a<-1e-9)a+=2*PI; if(a<0)a=0; return a;
}
static double dist(const V&p,const V&q){ if(BALL) return atan2(sqrt(dot(cross(p,q),cross(p,q))),dot(p,q)); return hypot(p[0]-q[0],p[1]-q[1]);}
struct Cut{V c;double r;vector<int> in;};   // in is empty for a turning cut. A stored cut is kept only inside the cuts listed in in.
struct Arc{int cut;V p,mid,q;double sweep;};
struct Cell{vector<Arc> arcs;vector<char> sign;};
static vector<Cut> cuts; static int n;
static double f(const V&x,const Cut&k){ return k.r-dist(x,k.c);}   // positive inside
static double zeroMax=0,gapMin=1e9;      // largest number taken as zero, smallest number taken as not zero
static double note(double z){double a=fabs(z);if(a<=TOL)zeroMax=max(zeroMax,a);else gapMin=min(gapMin,a);return z;}

template<int D> struct Ids{ // number nearby vectors alike, within 1e-6
  unordered_map<long long,vector<int>> h; vector<array<double,D>> v; double w[D];
  Ids(){for(int i=0;i<D;i++)w[i]=0.3+0.61803398875*fmod(1.7*i*i+0.37*i+0.11,1.0)+0.05*i;}
  int get(const array<double,D>&a){double s=0;for(int i=0;i<D;i++)s+=w[i]*a[i];long long b=(long long)floor(s/1e-5);
    for(long long q=b-1;q<=b+1;q++){auto it=h.find(q);if(it!=h.end())for(int id:it->second){bool ok=true;for(int i=0;i<D&&ok;i++)ok=fabs(v[id][i]-a[i])<1e-6;if(ok)return id;}}
    v.push_back(a);h[b].push_back(v.size()-1);return v.size()-1;}
};
int main(){
  string kind,out;int e,gl,pa;long cap; if(!(cin>>kind>>n>>e>>gl>>pa>>cap>>out))return 1; BALL=kind=="ball";
  for(int i=0;i<n;i++){Cut c;if(BALL){cin>>c.c[0]>>c.c[1]>>c.c[2]>>c.r;c.c=unit(c.c);c.r*=PI/180;}else{cin>>c.c[0]>>c.c[1]>>c.r;c.c[2]=1;}cuts.push_back(c);}
  for(int i=0;i<e;i++){int k,j;double a;cin>>k>>j>>a;Cut c=cuts[k];c.c=mul(rot(cuts[j].c,a*PI/180),c.c);c.in={j};
    bool dup=false;for(auto&o:cuts)if(dist(o.c,c.c)<1e-7&&fabs(o.r-c.r)<1e-9){dup=true;if(!o.in.empty())o.in.push_back(j);} if(!dup)cuts.push_back(c);}
  int m=cuts.size();
  vector<array<string,2>> glue(gl);for(auto&x:glue)cin>>x[0]>>x[1]; map<string,int> paint;for(int i=0;i<pa;i++){string a;int b;cin>>a>>b;paint[a]=b;}
  // vertices
  vector<V> vert; auto vid=[&](const V&p){for(size_t i=0;i<vert.size();i++)if(dist(vert[i],p)<1e-7)return (int)i;vert.push_back(p);return (int)vert.size()-1;};
  vector<vector<int>> on(m);
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
    double d=dist(cuts[i].c,cuts[j].c); if(d<1e-9)continue; double ri=cuts[i].r,rj=cuts[j].r,c;
    if(d>ri+rj+1e-9||d<fabs(ri-rj)-1e-9)continue; if(BALL&&d+ri+rj>2*PI+1e-9)continue;
    if(fabs(d-ri-rj)<1e-7||fabs(d-fabs(ri-rj))<1e-7){cout<<"error=tangent\n";return 0;}
    V s;
    if(BALL){c=(cos(rj)-cos(ri)*cos(d))/(sin(ri)*sin(d));V u=cuts[j].c;double t=dot(u,cuts[i].c);for(int q=0;q<3;q++)u[q]-=t*cuts[i].c[q];u=unit(u);for(int q=0;q<3;q++)s[q]=cos(ri)*cuts[i].c[q]+sin(ri)*u[q];}
    else{c=(ri*ri+d*d-rj*rj)/(2*ri*d);s={cuts[i].c[0]+ri*(cuts[j].c[0]-cuts[i].c[0])/d,cuts[i].c[1]+ri*(cuts[j].c[1]-cuts[i].c[1])/d,1};}
    double a=acos(max(-1.0,min(1.0,c)));
    for(int g=-1;g<=1;g+=2){int v=vid(mul(rot(cuts[i].c,g*a),s));on[i].push_back(v);on[j].push_back(v);}
  }
  // half edges, traced with the cell on the left
  struct H{int cut,from,to;V mid;double sweep;bool rev;int face;}; vector<H> he;
  vector<int> par(m);iota(par.begin(),par.end(),0);function<int(int)> fd=[&](int x){return par[x]==x?x:par[x]=fd(par[x]);};
  for(int i=0;i<m;i++){
    sort(on[i].begin(),on[i].end());on[i].erase(unique(on[i].begin(),on[i].end()),on[i].end());
    if(on[i].empty()){cout<<"error=loose_cut\n";return 0;}
    vector<pair<double,int>> o;for(int v:on[i])o.push_back({ang(cuts[i].c,vert[on[i][0]],vert[v]),v});sort(o.begin(),o.end());
    for(size_t q=0;q<o.size();q++){size_t z=(q+1)%o.size();double sw=o[z].first-o[q].first;if(z==0)sw+=2*PI;
      V mid=mul(rot(cuts[i].c,sw/2),vert[o[q].second]);
      he.push_back({i,o[q].second,o[z].second,mid,sw,false,-1});he.push_back({i,o[z].second,o[q].second,mid,sw,true,-1});}
  }
  for(int i=0;i<m;i++)for(int j=0;j<m;j++){for(int v:on[i])if(binary_search(on[j].begin(),on[j].end(),v)){par[fd(i)]=fd(j);break;}}
  for(int i=0;i<m;i++)if(fd(i)!=fd(0)){cout<<"error=apart\n";return 0;}
  // direction of a half edge at its start, for turning left
  auto dirat=[&](const H&h,bool start){ // tangent of the travelled direction at start or end
    V p=vert[start?h.from:h.to];const V&c=cuts[h.cut].c;V t; if(BALL)t=unit(cross(c,p));else t={-(p[1]-c[1]),p[0]-c[0],0}; double l=sqrt(dot(t,t));for(auto&x:t)x/=l; if(h.rev)for(auto&x:t)x=-x;return t;};
  auto normal=[&](int v){ if(BALL)return vert[v]; return V{0,0,1};};
  vector<vector<int>> outg(vert.size());for(size_t i=0;i<he.size();i++)outg[he[i].from].push_back(i);
  auto nxt=[&](int h){ // next half edge with the cell on the left: first one clockwise from the reverse direction
    V t=dirat(he[h],false);V back={-t[0],-t[1],-t[2]};V N=normal(he[h].to);int best=-1;double ba=1e9;
    for(int g:outg[he[h].to]){if(g==(h^1))continue;V u=dirat(he[g],true);
      double a=atan2(dot(N,cross(u,back)),dot(u,back));
      if(a<-1e-7)a+=2*PI;
      if(fabs(a)<1e-7||fabs(a-2*PI)<1e-7){ // touches the reverse direction: compare bending
        a=0; double bg=(he[g].rev?-1:1)*(BALL?1/tan(cuts[he[g].cut].r):1/cuts[he[g].cut].r), bb=(he[h].rev?1:-1)*(BALL?1/tan(cuts[he[h].cut].r):1/cuts[he[h].cut].r);
        a=(bg<bb)?1e-12:2*PI;}
      if(a<ba){ba=a;best=g;}}
    return best<0?(h^1):best;};
  vector<Cell> cells; vector<int> facePiece;
  for(size_t s=0;s<he.size();s++)if(he[s].face<0){Cell c;int h=s;while(he[h].face<0){he[h].face=cells.size();const H&x=he[h];
      c.arcs.push_back(Arc{x.cut,vert[x.from],x.mid,vert[x.to],x.sweep});h=nxt(h);}
    c.sign.assign(m,0);
    for(int k=0;k<m;k++){double hi=-1e9,lo=1e9; for(auto&a:c.arcs){double z;if(a.cut==k){ // side of the cell next to its own arc
            bool rev=false;for(auto&y:he)if(y.face==(int)cells.size()&&y.cut==k&&dist(y.mid,a.mid)<1e-9)rev=y.rev; z=rev?-1:1;}
          else z=f(a.mid,cuts[k]); hi=max(hi,z);lo=min(lo,z);}
      c.sign[k]= hi>TOL?1:0; if(hi>TOL&&lo<-TOL){cout<<"error=cell\n";return 0;}}
    cells.push_back(c);}
  int F=cells.size();
  {int E=he.size()/2;if((int)vert.size()-E+F!=2){cout<<"error=euler V="<<vert.size()<<" E="<<E<<" F="<<F<<"\n";return 0;}}
  // join cells split only by the unused part of a stored cut
  vector<int> jp(F);iota(jp.begin(),jp.end(),0);function<int(int)> jf=[&](int x){return jp[x]==x?x:jp[x]=jf(jp[x]);};
  for(size_t i=0;i<he.size();i+=2){const Cut&c=cuts[he[i].cut];bool used=c.in.empty();for(int q:c.in)used|=f(he[i].mid,cuts[q])>TOL;if(!used)jp[jf(he[i].face)]=jf(he[i+1].face);}
  map<string,vector<int>> named;for(int i=0;i<F;i++){string z;for(int k=0;k<n;k++)if(cells[i].sign[k])z+=to_string(k);named[z].push_back(i);}
  for(auto&x:glue){for(auto&y:x)if(!named.count(y)||(e==0&&named[y].size()!=1)){cout<<"error=glue\n";return 0;}jp[jf(named[x[0]][0])]=jf(named[x[1]][0]);}
  map<int,int> pn;vector<vector<int>> piece;vector<char> moving;
  for(int i=0;i<F;i++){int r=jf(i);if(!pn.count(r)){pn[r]=piece.size();piece.push_back({});}piece[pn[r]].push_back(i);}
  vector<vector<int>> mp,fx;for(auto&p:piece){bool mv=false;for(int c:p)for(int k=0;k<n;k++)mv|=cells[c].sign[k];(mv?mp:fx).push_back(p);}
  int P=mp.size(); vector<vector<int>> all=mp;for(auto&p:fx)all.push_back(p);
  // positions of pieces
  Ids<9> poses; M I={1,0,0,0,1,0,0,0,1};poses.get(I);
  double rmax=0;for(int k=0;k<n;k++)rmax=max(rmax,cuts[k].r);
  vector<vector<vector<signed char>>> side(all.size()); // side[piece][pose][k]: 1 in, 0 out, 2 crosses
  auto sideOf=[&](int p,int ps,int k)->int{auto&a=side[p];if((int)a.size()<=ps)a.resize(ps+1);auto&b=a[ps];if(b.empty())b.assign(n,-1);if(b[k]>=0)return b[k];
    const M&g=poses.v[ps];double hi=-1e9,lo=1e9;const Cut&K=cuts[k];
    for(int c:all[p])for(auto&ar:cells[c].arcs){V cc=mul(g,cuts[ar.cut].c);if(dist(cc,K.c)<1e-7&&fabs(cuts[ar.cut].r-K.r)<1e-9)continue;
      V s=mul(g,ar.p),q=mul(g,ar.q);for(const V&x:{s,q}){double z=note(f(x,K));hi=max(hi,z);lo=min(lo,z);}
      // the arc runs counterclockwise about its own center between its ends
      V first=s;{V md=mul(g,ar.mid);double t=ang(cc,s,md);if(fabs(t-ar.sweep/2)>1e-6)first=q;}
      if(dist(cc,K.c)>1e-9){double t=ang(cc,first,K.c);for(int h=0;h<2;h++){double u=fmod(t+h*PI,2*PI);if(u<ar.sweep){double z=note(f(mul(rot(cc,u),first),K));hi=max(hi,z);lo=min(lo,z);}}}}
    int r;
    if(hi>TOL&&lo<-TOL)r=2;else if(hi>TOL)r=1;else if(lo<-TOL)r=0;else r=1;
    if(r==0&&K.r<rmax-1e-9){ // a small cut could lie wholly inside the piece
      // pull the center back and compare its sides
      M gi; {V c0={g[0],g[3],g[6]},c1={g[1],g[4],g[7]},c2={g[2],g[5],g[8]}; if(BALL)gi={g[0],g[3],g[6],g[1],g[4],g[7],g[2],g[5],g[8]}; else gi={g[0],g[3],-(g[0]*g[2]+g[3]*g[5]),g[1],g[4],-(g[1]*g[2]+g[4]*g[5]),0,0,1};}
      V y=mul(gi,K.c);for(int c:all[p]){bool same=true;for(int q=0;q<m&&same;q++)same=(f(y,cuts[q])>0)==(cells[c].sign[q]>0);if(same)r=2;}}
    return b[k]=r;};
  vector<vector<char>> X(n,vector<char>(n,0));for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)for(int v:on[i])if(binary_search(on[j].begin(),on[j].end(),v))X[i][j]=1;
  Ids<1> angs; map<array<int,3>,int> mv; // (pose, j, angle) -> pose
  auto turn=[&](int ps,int j,int a){auto it=mv.find({ps,j,a});if(it!=mv.end())return it->second;int r=poses.get(mul(rot(cuts[j].c,angs.v[a][0]),poses.v[ps]));mv[{ps,j,a}]=r;return r;};
  vector<map<int,vector<array<double,2>>>> dummy;
  // candidate angles for piece p at pose ps inside cut j: its own cuts carried onto cut k
  map<array<int,3>,vector<int>> cand;
  auto cands=[&](int p,int ps,int j)->const vector<int>&{auto it=cand.find({p,ps,j});if(it!=cand.end())return it->second;vector<int> r;const M&g=poses.v[ps];
    set<int> cs;for(int c:all[p])for(auto&a:cells[c].arcs)cs.insert(a.cut);
    for(int c:cs){V cc=mul(g,cuts[c].c);double d=dist(cc,cuts[j].c);if(d<1e-7)continue;for(int k=0;k<n;k++)if(X[j][k]&&fabs(cuts[k].r-cuts[c].r)<1e-9&&fabs(note((dist(cuts[k].c,cuts[j].c)-d)/10)*10)<1e-7){double t=ang(cuts[j].c,cc,cuts[k].c);if(t>2*PI-1e-7)t=0;r.push_back(angs.get({t}));}}
    sort(r.begin(),r.end());r.erase(unique(r.begin(),r.end()),r.end());return cand[{p,ps,j}]=r;};
  angs.get({0.0});
  // shapes: the same picture without labels
  Ids<3> pts; map<pair<int,int>,int> reg; map<vector<int>,int> regn; auto region=[&](int p,int ps){auto it=reg.find({p,ps});if(it!=reg.end())return it->second;vector<int> r;for(int c:all[p])for(auto&a:cells[c].arcs){r.push_back(pts.get(mul(poses.v[ps],a.p)));r.push_back(pts.get(mul(poses.v[ps],a.mid)));}
    sort(r.begin(),r.end());r.erase(unique(r.begin(),r.end()),r.end());auto z=regn.emplace(r,(int)regn.size());return reg[{p,ps}]=z.first->second;};
  struct VH{size_t operator()(const vector<int>&v)const{size_t h=1469598103934665603ULL;for(int x:v){h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);}return h;}};
  vector<int> col(P,0);for(int p=0;p<P;p++)for(int c:mp[p])for(auto&x:paint)for(int c2:named[x.first])if(c==c2)col[p]=x.second;
  auto key=[&](const vector<int>&t){if(pa<0)return t;vector<int> r;for(int p=0;p<P;p++)r.push_back(region(p,t[p])*64+col[p]);sort(r.begin(),r.end());return r;};
  unordered_map<vector<int>,int,VH> id; vector<vector<int>> st; vector<int> dep,wholeSeen; vector<array<int,4>> edges; // from, to, j, angle
  st.push_back(vector<int>(P,0));id[key(st[0])]=0;dep.push_back(0);
  auto isOpen=[&](const vector<int>&s,int k){for(int p=0;p<P;p++)if(sideOf(p,s[p],k)==2)return false;for(size_t p=P;p<all.size();p++)if(sideOf(p,0,k)==2)return false;return true;};
  bool over=false; vector<int> nopen; vector<char> full,stop;
  double sumMoves=0; vector<vector<pair<int,int>>> startStops(n);
  for(size_t s=0;s<st.size();s++){
    vector<char> op(n);int no=0;for(int k=0;k<n;k++){op[k]=isOpen(st[s],k);no+=op[k];} nopen.push_back(no);full.push_back(no==n);{bool two=false;for(int a=0;a<n;a++)for(int b=0;b<a;b++)two|=op[a]&&op[b]&&X[a][b];stop.push_back(two);}
    if(over)continue;
    vector<int> cur=st[s];
    for(int j=0;j<n;j++)if(op[j]){
      vector<int> in;for(int p=0;p<P;p++)if(sideOf(p,cur[p],j)==1)in.push_back(p);
      set<int> as;for(int p:in)for(int a:cands(p,cur[p],j))as.insert(a);
      set<int> dests; map<int,int> da;
      for(int a:as){vector<int> t=cur;for(int p:in)t[p]=turn(cur[p],j,a);if(t==cur)continue;auto kt=key(t);
        int good=0;for(int k=0;k<n;k++)if(X[j][k]){bool fit=true;for(int p:in)fit=fit&&sideOf(p,t[p],k)!=2;good+=fit;} if(!good)continue;
        int c=0;for(int k=0;k<n;k++)if(X[j][k])c++;
        auto it=id.find(kt);int d;if(it==id.end()){d=st.size();id[kt]=d;st.push_back(t);dep.push_back(dep[s]+1);if((long)st.size()>cap)over=true;}else d=it->second;
        edges.push_back({(int)s,d,j,a});sumMoves++;
        if(s==0)startStops[j].push_back({a,good==c});
      }}
    if(over&&out=="-")break;
  }
  // whole turns only: from the start, turns after which every turn is open again
  size_t N=st.size();vector<vector<int>> wadj(N),adj(N);vector<char> isFull(N,0);for(size_t i=0;i<full.size();i++)isFull[i]=full[i];
  for(auto&x:edges){adj[x[0]].push_back(x[1]);if(isFull[x[0]]&&isFull[x[1]])wadj[x[0]].push_back(x[1]);}
  vector<int> wd(N,-1);deque<int> q={0};wd[0]=0;int W=0;while(!q.empty()){int u=q.front();q.pop_front();W++;for(int v:wadj[u])if(wd[v]<0){wd[v]=wd[u]+1;q.push_back(v);}}
  long nfull=0,nstop=0;int dfull=0,dmax=0;for(size_t i=0;i<N;i++){if(i<stop.size()&&stop[i]){dmax=max(dmax,dep[i]);nstop++;}if(isFull[i]){nfull++;dfull=max(dfull,dep[i]);}}
  set<vector<int>> shapes;set<vector<int>> homeLike;vector<int> shapeOf(N);map<vector<int>,int> sn;set<int> stopShapes;
  for(size_t i=0;i<N;i++){vector<int> r;for(int p=0;p<P;p++)r.push_back(region(p,st[i][p]));sort(r.begin(),r.end());auto z=sn.emplace(r,(int)sn.size());shapeOf[i]=z.first->second;if(i<stop.size()&&stop[i])stopShapes.insert(shapeOf[i]);}
  long same0=0;int d0=0;for(size_t i=0;i<N;i++)if(shapeOf[i]==0){same0++;d0=max(d0,dep[i]);}
  double ao=0;for(int x:nopen)ao+=x;ao/=nopen.size();
  printf("pieces=%d fixed=%d cells=%d positions=%ld complete=%d depth=%d shapes=%zu restored=%ld restored_depth=%d allopen=%ld allopen_depth=%d whole=%d moves=%.2f open=%.2f poses=%zu listed=%zu",P,(int)fx.size(),F,nstop,over?0:1,dmax,stopShapes.size(),same0,d0,nfull,dfull,W,sumMoves/nopen.size(),ao,poses.v.size(),N);
  printf(" stops=");for(int j=0;j<n;j++){if(j)printf("|");sort(startStops[j].begin(),startStops[j].end(),[&](auto&a,auto&b){return angs.v[a.first][0]<angs.v[b.first][0];});for(size_t i=0;i<startStops[j].size();i++)printf("%s%.3f%s",i?",":"",angs.v[startStops[j][i].first][0]*180/PI,startStops[j][i].second?"w":"");}
  printf(" zero=%.1e gap=%.1e\n",zeroMax,gapMin);
  if(out!="-"){ofstream o(out);o.precision(15);
    o<<"{\"pieces\":[";for(int p=0;p<(int)all.size();p++){if(p)o<<",";o<<"{\"moving\":"<<(p<P?"true":"false")<<",\"cells\":[";for(size_t c=0;c<all[p].size();c++){if(c)o<<",";o<<"[";auto&A=cells[all[p][c]].arcs;for(size_t a=0;a<A.size();a++){if(a)o<<",";o<<"["<<A[a].cut;for(const V&x:{A[a].p,A[a].mid,A[a].q})for(double y:x)o<<","<<y;o<<","<<A[a].sweep<<"]";}o<<"]";}o<<"]}";}
    o<<"],\n\"cuts\":[";for(int i=0;i<m;i++){if(i)o<<",";o<<"["<<cuts[i].c[0]<<","<<cuts[i].c[1]<<","<<cuts[i].c[2]<<","<<cuts[i].r<<","<<(cuts[i].in.empty()?-1:cuts[i].in[0])<<"]";}
    o<<"],\n\"poses\":[";for(size_t i=0;i<poses.v.size();i++){if(i)o<<",";o<<"[";for(int k=0;k<9;k++)o<<(k?",":"")<<poses.v[i][k];o<<"]";}
    o<<"],\n\"angles\":[";for(size_t i=0;i<angs.v.size();i++)o<<(i?",":"")<<angs.v[i][0]*180/PI;
    o<<"],\n\"states\":[";for(size_t i=0;i<N;i++){if(i)o<<",\n";o<<"[";for(int p=0;p<P;p++)o<<(p?",":"")<<st[i][p];o<<"]";}
    o<<"],\n\"depth\":[";for(size_t i=0;i<N;i++)o<<(i?",":"")<<dep[i];
    o<<"],\n\"shape\":[";for(size_t i=0;i<N;i++)o<<(i?",":"")<<shapeOf[i];
    o<<"],\n\"open\":[";for(size_t i=0;i<nopen.size();i++)o<<(i?",":"")<<nopen[i];
    o<<"],\n\"stop\":[";for(size_t i=0;i<stop.size();i++)o<<(i?",":"")<<(int)stop[i];
    o<<"],\n\"edges\":[";for(size_t i=0;i<edges.size();i++)o<<(i?",\n":"")<<"["<<edges[i][0]<<","<<edges[i][1]<<","<<edges[i][2]<<","<<edges[i][3]<<"]";o<<"]}\n";}
}
