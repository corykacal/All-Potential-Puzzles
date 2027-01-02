// search track layouts on a dome: belt at latitude 0, ring at latitude phi, strands between
#include <bits/stdc++.h>
using namespace std; typedef array<double,3> V;
const double PI=acos(-1),R=50,H=3.75*PI/180; 
V operator+(V a,V b){return {a[0]+b[0],a[1]+b[1],a[2]+b[2]};} V operator-(V a,V b){return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};}
V operator*(V a,double s){return {a[0]*s,a[1]*s,a[2]*s};} double dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];} V uni(V a){return a*(1/sqrt(dot(a,a)));}
V sph(double lo,double la){return {cos(la)*cos(lo),cos(la)*sin(lo),sin(la)};} V east(double lo){return {-sin(lo),cos(lo),0};}
double D(V a,V b){return R*sqrt(max(0.,dot(a-b,a-b)));}
struct Strand{int i,di,j,dj;};         // belt sample, direction leaving, ring sample, direction arriving (+1 east)
struct Layout{double phi;int M,U;int gap0,gap1;vector<Strand> s;int N;};
struct Graph{vector<V> p;vector<vector<pair<int,int>>> a[2];vector<int> kind;int n(){return p.size();}};
int add(Graph&g,V v,int k){g.p.push_back(v);g.a[0].push_back({});g.a[1].push_back({});g.kind.push_back(k);return g.p.size()-1;}
// side 1 is east/forward, side 0 west/backward. a[s][v] = (w,side by which w is entered)
void link(Graph&g,int v,int sv,int w,int sw){g.a[sv][v].push_back({w,sw});g.a[sw][w].push_back({v,sv});}
double CL=13.5;
bool build(const Layout&L,Graph&g,bool check=true){
  g=Graph();for(int i=0;i<L.M;i++)add(g,sph(i*H,0),0);
  for(int j=0;j<L.U;j++)add(g,sph(2*PI*j/L.U,L.phi),1);
  for(int i=0;i<L.M;i++)link(g,i,1,(i+1)%L.M,0);
  auto cut=[&](int j){return L.gap0>=0&&((j-L.gap0+L.U)%L.U)<L.gap1;};
  for(int j=0;j<L.U;j++)if(!cut(j)&&!cut((j+1)%L.U))link(g,L.M+j,1,L.M+(j+1)%L.U,0);
  vector<vector<int>> ids;
  for(auto&s:L.s){ if(cut(s.j))return false; double lo=s.i*H,l1=2*PI*s.j/L.U;V a=sph(lo,0),b=sph(l1,L.phi);V ta=east(lo)*s.di,tb=east(l1)*s.dj;double d=sqrt(dot(a-b,a-b));
    bool ok=false;
    for(double k:{.4,.5,.6,.75,.95,1.2}){V p1=a+ta*(k*d),p2=b-tb*(k*d);vector<V> q;for(int t=0;t<=400;t++){double u=t/400.,w=1-u;q.push_back(uni(a*(w*w*w)+p1*(3*w*w*u)+p2*(3*w*u*u)+b*(u*u*u)));}
      vector<double> c(1,0);for(int t=1;t<=400;t++)c.push_back(c.back()+D(q[t],q[t-1])/R);int n=max(4,(int)round(c.back()/H));vector<V> r;int t=0;
      for(int m=0;m<=n;m++){double x=c.back()*m/n;while(t<399&&c[t+1]<x)t++;double f=(x-c[t])/max(1e-9,c[t+1]-c[t]);r.push_back(uni(q[t]*(1-f)+q[t+1]*f));}
      double worst=0;double lowest=1;for(int m=0;m<=n;m++){lowest=min(lowest,r[m][2]);}
      for(int m=4;m+4<=n;m++){V z=r[m];V e=r[m]-r[m-4],f=r[m+4]-r[m];e=uni(e-z*dot(e,z));f=uni(f-z*dot(f,z));worst=max(worst,acos(max(-1.,min(1.,dot(e,f)))));}
      if(worst*180/PI>35||lowest<-.02)continue;
      // ends: bend against the lanes is tangent by construction
      vector<int> id;id.push_back(s.i);for(int m=1;m<n;m++)id.push_back(add(g,r[m],2));id.push_back(L.M+s.j);
      link(g,id[0],s.di>0?1:0,id[1],0);for(int m=1;m+1<n;m++)link(g,id[m],1,id[m+1],0);link(g,id[n-1],1,id[n],s.dj>0?0:1);
      ids.push_back(id);ok=true;break;}
    if(!ok)return false;}
  if(check)for(size_t x=0;x<ids.size();x++){auto&I=ids[x];int n=I.size();
    for(int m=1;m+1<n;m++){for(int i=0;i<L.M+L.U;i++){bool belt=i<L.M;if(!belt&&g.a[0][i].empty()&&g.a[1][i].empty())continue;if(belt&&m<9)continue;if(!belt&&n-1-m<9)continue;if(D(g.p[I[m]],g.p[i])<12)return false;}
      for(size_t y=x+1;y<ids.size();y++)for(size_t k=1;k+1<ids[y].size();k++)if(D(g.p[I[m]],g.p[ids[y][k]])<12.0)return false;}}
  return true;}
struct Res{int states=0,strokes=-1,forks=0,goals=0;double walk=-1;vector<vector<int>> route;int belt=0;};
struct Sim{Graph&g;int len;int M;double cl;vector<vector<char>> bad,badtip;vector<V> tip[2];
  Sim(Graph&g,int N,int M,double cl):g(g),len((N-1)*4+1),M(M),cl(cl){int n=g.n();bad.assign(n,vector<char>(n));
    for(int s=0;s<2;s++){tip[s].resize(n);for(int v=0;v<n;v++){V t={0,0,0};if(g.a[1-s][v].size()){t=g.p[v]-g.p[g.a[1-s][v][0].first];}else if(g.a[s][v].size())t=g.p[g.a[s][v][0].first]-g.p[v];else t={0,0,0};
      if(dot(t,t)>0)t=uni(t-g.p[v]*dot(t,g.p[v]));tip[s][v]=uni(g.p[v]+t*(9/R));}}
    for(int a=0;a<n;a++)for(int b=0;b<n;b++)bad[a][b]=D(g.p[a],g.p[b])<cl;
    badtip.assign(2*n,vector<char>(n));for(int s=0;s<2;s++)for(int a=0;a<n;a++)for(int b=0;b<n;b++)badtip[2*a+s][b]=D(tip[s][a],g.p[b])<cl-2.5;}
  // state: nodes with side out (toward head). code = 2*node+out
  typedef vector<short> S;
  bool fine(const S&x)const{ // full check
    for(int i=0;i<len;i++)for(int j=i+5;j<len;j++)if(bad[x[i]>>1][x[j]>>1])return false;return ends(x);}
  bool ends(const S&x)const{int h=x[len-1];for(int i=0;i<len-5;i++)if(badtip[h][x[i]>>1])return false;int t=x[0]^1;for(int i=5;i<len;i++)if(badtip[t][x[i]>>1])return false;
    return D(tip[h&1][h>>1],tip[t&1][t>>1])>=cl-4;}
  void next(const S&x,int dir,vector<S>&o)const{o.clear();
    if(dir>0){int h=x[len-1];for(auto&e:g.a[h&1][h>>1]){short c=2*e.first+(1-e.second);bool b=false;for(int i=1;i<len-4&&!b;i++)b=bad[e.first][x[i]>>1];if(b)continue;S y(x.begin()+1,x.end());y.push_back(c);if(ends(y))o.push_back(y);}}
    else{int t=x[0];for(auto&e:g.a[1-(t&1)][t>>1]){short c=2*e.first+e.second;bool b=false;for(int i=4;i<len-1&&!b;i++)b=bad[e.first][x[i]>>1];if(b)continue;S y;y.reserve(len);y.push_back(c);y.insert(y.end(),x.begin(),x.end()-1);if(ends(y))o.push_back(y);}}}
  bool goal(const S&x)const{for(int c:x)if(R*asin(max(-1.,min(1.,g.p[c>>1][2])))<9)return false;return true;}
  bool onbelt(const S&x)const{for(int c:x)if((c>>1)>=M)return false;return true;}
  S belt(int i,int d)const{S x;for(int k=0;k<len;k++)x.push_back(2*(((i+d*k)%M+M)%M)+(d>0));return x;}
};
struct HS{size_t operator()(const vector<short>&v)const{size_t h=1469598103934665603ull;for(short c:v){h^=(size_t)c+77;h*=1099511628211ull;}return h;}};
Res solve(Sim&S_,int d,int limit,bool route){typedef vector<short> S;Res r;unordered_map<S,int,HS> id;vector<const S*> st;vector<array<int,2>> dist;
  // every belt pose facing d is a start, because the dragon may turn on the belt freely; cost = number of slides in one direction
  deque<pair<int,int>> q;auto get=[&](const S&x){auto it=id.find(x);if(it!=id.end())return it->second;int k=st.size();auto jt=id.emplace(x,k).first;st.push_back(&jt->first);dist.push_back({1<<29,1<<29});return k;};
  vector<array<pair<int,int>,2>> par;S x=S_.belt(0,d);if(!S_.fine(x))return r;
  for(int i=0;i<S_.M;i++){S y=S_.belt(i,d);int k=get(y);dist[k]={0,0};q.push_back({k,0});q.push_back({k,1});}
  par.resize(st.size());vector<S> o;int best=-1;pair<int,int> bn;r.belt=1;
  // start cost: first slide costs 1: treat dist 0 states as "no direction yet": handle by adding 1 at the end
  while(q.size()){auto [k,dd]=q.front();q.pop_front();int dk=dist[k][dd];
    if(best<0&&S_.goal(*st[k])){best=dk;bn={k,dd};if(!route&&limit<0)break;}
    S_.next(*st[k],dd?1:-1,o);for(auto&y:o){int m=get(y);if(par.size()<st.size())par.resize(st.size());if(dist[m][dd]>dk){dist[m][dd]=dk;par[m][dd]={k,dd};q.push_front({m,dd});}}
    if(dist[k][1-dd]>dk+1){dist[k][1-dd]=dk+1;par[k][1-dd]={k,dd};q.push_back({k,1-dd});}
    if((int)st.size()>abs(limit))break;}
  r.states=st.size();r.strokes=best<0?-1:best+1;
  if(route&&best>=0){pair<int,int> c=bn;int g=0;while(true){vector<int> z;for(short v:*st[c.first])z.push_back(v);r.route.push_back(z);if(dist[c.first][c.second]==0&&S_.onbelt(*st[c.first]))break;c=par[c.first][c.second];if(++g>100000)break;}reverse(r.route.begin(),r.route.end());}
  return r;}
int main(int argc,char**argv){unsigned seed=atoi(argv[1]);double secs=atof(argv[2]);int want=argc>3?atoi(argv[3]):4;mt19937 rg(seed);auto rn=[&](int n){return (int)(rg()%n);};
  auto t0=chrono::steady_clock::now();long tried=0,built=0;map<int,int> hist;int top=0;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){tried++;Layout L;L.M=96;L.phi=(44+rn(10))*PI/180;L.U=(int)round(2*PI*cos(L.phi)/H);L.gap0=-1;L.gap1=0;
    if(rn(3)==0){L.gap0=rn(L.U);L.gap1=5+rn(14);}
    int k=2+rn(4);for(int i=0;i<k;i++){Strand s;s.i=rn(96);s.di=rn(2)?1:-1;s.dj=rn(4)?s.di:-s.di;double lo=s.i*3.75+(s.dj==s.di?s.di*(40+rn(70)):s.di*(-10+rn(50)));s.j=((int)round(lo/360*L.U)%L.U+L.U)%L.U;L.s.push_back(s);}
    Graph g;if(!build(L,g))continue;built++;
    for(int N=16;N<=21;N++){L.N=N;Sim S(g,N,96,CL);int b=99;int st=0;array<int,2> v;for(int d:{1,-1}){Res r=solve(S,d,-60000,false);v[d>0]=r.strokes;st=max(st,r.states);}
      b=max(v[0],v[1]);hist[b]++;
      if(b>=want){printf("%d %d | N %d phi %.0f U %d gap %d %d states %d |",v[1],v[0],N,L.phi*180/PI,L.U,L.gap0,L.gap1,st);for(auto&s:L.s)printf(" %d,%d,%d,%d",s.i,s.di,s.j,s.dj);puts("");fflush(stdout);}}}
  fprintf(stderr,"tried %ld built %ld\n",tried,built);for(auto&h:hist)fprintf(stderr,"%d:%d ",h.first,h.second);fprintf(stderr,"\n");}
