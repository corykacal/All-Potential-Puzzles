// three turning crescents (two eyes, one mouth) and a fixed nose. Search for shapes where the moods are far apart.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
const int N=72; const double PI=acos(-1.);
struct Lash{double a,L;}; struct Bite{double a,d,w;};
struct G{ double re,oe,rm,om,w,x,y,my,nr,ny; vector<Lash> l[2]; vector<Lash> bump,tooth,nose; vector<Bite> bite; bool sym;};
static mt19937 rg; int ri(int n){return rg()%n;} template<class T> T ch(initializer_list<T> v){return *(v.begin()+ri(v.size()));}
double cap(double x,double y,double ax,double ay,double bx,double by,double r){double dx=bx-ax,dy=by-ay,t=((x-ax)*dx+(y-ay)*dy)/(dx*dx+dy*dy+1e-9);t=max(0.,min(1.,t));return hypot(x-ax-t*dx,y-ay-t*dy)-r;}
double cres(double x,double y,double R,double o){return max(hypot(x,y)-R, R-hypot(x,y+o));}
double ray(double x,double y,double a,double r0,double r1,double w){double c=cos(a*PI/180),s=sin(a*PI/180);return cap(x,y,r0*c,r0*s,r1*c,r1*s,w);}
double eye(const G&g,int k,double x,double y){ if(k==1&&g.sym)x=-x; double d=cres(x,y,g.re,g.oe); for(auto&q:g.l[g.sym?0:k]) d=min(d,ray(x,y,q.a,g.re-3,g.re+q.L-g.w/2,g.w/2)); return d;}
double inner(const G&g,double a){ // radius of the hollow's edge along direction a
  double c=cos(a*PI/180),s=sin(a*PI/180); double b=g.om*s, q=g.om*g.om-g.rm*g.rm; double D=b*b-q; return -b+sqrt(max(0.,D)); }
double mouth(const G&g,double x,double y){ double d=cres(x,y,g.rm,g.om);
  for(auto&b:g.bite){double t=b.a*PI/180,r=g.rm-b.d+b.w; d=max(d,b.w-hypot(x-r*cos(t),y-r*sin(t)));}
  for(auto&q:g.bump) d=min(d,ray(x,y,q.a,g.rm-3,g.rm+q.L-2.5,2.5));
  for(auto&q:g.tooth){double r=inner(g,q.a); d=min(d,ray(x,y,q.a,r+1,r-q.L+2,2.));}
  return d;}
double nose(const G&g,double x,double y){ if(g.nr<=0)return 99; double d=hypot(x,y-g.ny)-g.nr; for(auto&q:g.nose)d=min(d,ray(x,y-g.ny,q.a,0,q.L-2.2,2.2)); return d;}
double reach(const G&g,int k){ double r=k<2?g.re:g.rm; double m=r; if(k<2)for(auto&q:g.l[g.sym?0:k])m=max(m,r+q.L); else for(auto&q:g.bump)m=max(m,r+q.L); return m;}
double part(const G&g,int k,double x,double y){return k<2?eye(g,k,x,y):mouth(g,x,y);}
typedef vector<array<u64,24>> Ras; // up to 1536 px
double BUF=.35;
struct Tab{ bool c[N][N]; };
void centre(const G&g,int k,double&x,double&y){ if(k==0){x=-g.x;y=g.y;}else if(k==1){x=g.x;y=g.y;}else{x=0;y=g.my;} }
bool table(const G&g,int i,int j,Tab&t,double px=.7){ memset(&t,0,sizeof t); double ax,ay,bx,by;centre(g,i,ax,ay);centre(g,j,bx,by); double ra=reach(g,i)+BUF,rb=reach(g,j)+BUF;
  double x0=max(ax-ra,bx-rb),x1=min(ax+ra,bx+rb),y0=max(ay-ra,by-rb),y1=min(ay+ra,by+rb); vector<pair<double,double>> P;
  for(double x=x0;x<=x1;x+=px)for(double y=y0;y<=y1;y+=px) if(hypot(x-ax,y-ay)<ra&&hypot(x-bx,y-by)<rb)P.push_back({x,y});
  if(P.size()>1536){ if(px>1.4)return false; return table(g,i,j,t,px*1.2);} static Ras A(N),B(N); int W=(P.size()+63)/64;
  for(int a=0;a<N;a++){A[a].fill(0);B[a].fill(0);double c=cos(a*2*PI/N),s=sin(a*2*PI/N); for(size_t p=0;p<P.size();p++){double dx=P[p].first-ax,dy=P[p].second-ay; if(part(g,i,dx*c+dy*s,-dx*s+dy*c)<BUF)A[a][p>>6]|=1ull<<(p&63);
     dx=P[p].first-bx;dy=P[p].second-by; if(part(g,j,dx*c+dy*s,-dx*s+dy*c)<BUF)B[a][p>>6]|=1ull<<(p&63);}}
  for(int a=0;a<N;a++)for(int b=0;b<N;b++){u64 o=0;for(int w=0;w<W;w++)o|=A[a][w]&B[b][w];t.c[a][b]=o!=0;} return true;}
void stat_(const G&g,int k,bool*b){ memset(b,0,N); if(g.nr<=0)return; double cx,cy;centre(g,k,cx,cy); double R=g.nr;for(auto&q:g.nose)R=max(R,q.L);R+=BUF;
  for(double x=-R;x<=R;x+=.7)for(double y=-R;y<=R;y+=.7) if(nose(g,x,y+g.ny)<BUF){ double dx=x-cx,dy=y+g.ny-cy; if(hypot(dx,dy)>reach(g,k)+1)continue; for(int a=0;a<N;a++)if(!b[a]){double c=cos(a*2*PI/N),s=sin(a*2*PI/N); if(part(g,k,dx*c+dy*s,-dx*s+dy*c)<BUF)b[a]=1;} } }
static unsigned char fr[N][N][N]; static short dist[N][N][N]; 
struct Mood{int c[3];int tol[3];}; // centre in steps, tolerance in steps
Mood MD[4]={{{7,65,0},{2,2,2}},{{0,0,36},{2,2,2}},{{36,36,36},{2,2,2}},{{65,7,0},{2,2,2}}}; // sad happy asleep angry
int wr(int a){a%=N;return a<0?a+N:a;}
template<class F> void inmood(int m,F f){auto&q=MD[m];for(int i=-q.tol[0];i<=q.tol[0];i++)for(int j=-q.tol[1];j<=q.tol[1];j++)for(int k=-q.tol[2];k<=q.tol[2];k++)f(wr(q.c[0]+i),wr(q.c[1]+j),wr(q.c[2]+k));}
struct Res{int d[4][4]; double free; int comp; int ok;};
bool build(const G&g,Tab*t,bool st[3][N]){ if(!table(g,0,1,t[0])||!table(g,0,2,t[1])||!table(g,1,2,t[2]))return false; for(int k=0;k<3;k++)stat_(g,k,st[k]); return true;}

// cost = how often the direction of some piece has to be turned round. Pieces may move together.
static signed char ds[8][N*N*N]; static short best[N][N][N]; int QN;
void phases(int m){ memset(ds,-1,sizeof ds);memset(best,-1,sizeof best); static vector<int> cur,nxt; cur.clear();nxt.clear(); QN=0; unsigned char*f=&fr[0][0][0]; short*bs=&best[0][0][0];
  inmood(m,[&](int a,int b,int c){int s=(a*N+b)*N+c;if(f[s]&&bs[s]<0){bs[s]=0;QN++;for(int o=0;o<8;o++){ds[o][s]=1;cur.push_back(s*8+o);}}});
  for(int lev=1;cur.size()&&lev<100;lev++){ nxt.clear(); 
    for(size_t h=0;h<cur.size();h++){ int s=cur[h]>>3,o=cur[h]&7; if(ds[o][s]!=lev)continue; int p[3]={s/(N*N),s/N%N,s%N}; static const int mul[3]={N*N,N,1};
      for(int k=0;k<3;k++){int e=(o>>k&1)?1:-1;int q=p[k]+e;int t=s+e*mul[k]; if(q<0)t+=N*mul[k]; else if(q>=N)t-=N*mul[k]; if(!f[t])continue; if(ds[o][t]<0||ds[o][t]>lev){ds[o][t]=lev;cur.push_back(t*8+o); if(bs[t]<0){bs[t]=lev;QN++;
          for(int w=0;w<8;w++)if(ds[w][t]<0){ds[w][t]=lev+1;nxt.push_back(t*8+w);} } } } }
    swap(cur,nxt);} }
int NM=3;
Res eval(const G&g){ Res r;memset(&r,0,sizeof r);for(auto&a:r.d)for(int&b:a)b=-1; static Tab t[3]; bool st[3][N]; for(int k=0;k<3;k++)stat_(g,k,st[k]);
  for(int m=0;m<NM;m++){bool any[3]={0,0,0};for(int k=0;k<3;k++)for(int i=-MD[m].tol[k];i<=MD[m].tol[k];i++)any[k]|=!st[k][wr(MD[m].c[k]+i)];if(!any[0]||!any[1]||!any[2])return r;}
  if(!table(g,0,1,t[0])||!table(g,0,2,t[1])||!table(g,1,2,t[2]))return r;
  auto F=[&](int a,int b,int c){return !(st[0][a]||st[1][b]||st[2][c]||t[0].c[a][b]||t[1].c[a][c]||t[2].c[b][c]);};
  for(int m=0;m<NM;m++){bool any=false;inmood(m,[&](int a,int b,int c){any|=F(a,b,c);});if(!any)return r;} r.ok=1;
  long cnt=0;for(int a=0;a<N;a++)for(int b=0;b<N;b++)for(int c=0;c<N;c++)cnt+=fr[a][b][c]=F(a,b,c); r.free=double(cnt)/(N*N*N);
  for(int m=0;m<4;m++){ phases(m); if(m==0)r.comp=QN;
    for(int n=0;n<4;n++)if(n!=m){int b=9999;inmood(n,[&](int x,int y,int c){int D=best[x][y][c];if(D>=0)b=min(b,D);});r.d[m][n]=b==9999?-1:b;}
    if(m==0&&(r.d[0][1]<0||r.d[0][2]<0||r.d[0][1]<3))return r; }
  return r;}
vector<Lash> lashes(int k){vector<Lash> v;for(int i=0;i<k;i++)v.push_back({double(15*ri(13)),ch({4.,5.5,7.,8.5,10.})});return v;}
G rnd(bool sym){G g;g.sym=sym;g.re=ch({14.,16.,18.,20.});g.oe=ch({7.,8.5,10.,12.});g.rm=ch({24.,26.,28.,30.,32.});g.om=ch({11.,13.,15.,17.});g.w=3.6;g.x=ch({16.,18.,20.,22.,24.});g.y=ch({14.,16.,18.,20.,22.,24.});g.my=ch({-10.,-13.,-16.,-19.});
  g.nr=ch({0.,3.,4.,5.,6.});g.ny=ch({0.,3.,6.,9.,12.,15.});g.l[0]=lashes(ri(4));g.l[1]=sym?g.l[0]:lashes(ri(4)); int n=ri(3);for(int i=0;i<n;i++)g.bump.push_back({double(15*ri(13)),ch({3.,5.,7.})}); n=ri(3);for(int i=0;i<n;i++)g.bite.push_back({double(15*ri(13)),ch({3.,5.,7.}),ch({4.,6.,8.})});
  n=ri(3);for(int i=0;i<n;i++)g.tooth.push_back({double(30+15*ri(9)),ch({4.,6.,8.})}); n=ri(4);for(int i=0;i<n;i++)g.nose.push_back({double(15*ri(24)),ch({6.,8.,10.,12.,14.})});return g;}
template<class T> void mutv(vector<T>&v,const vector<T>&h){ if(v.size()&&ri(3)==0){v.erase(v.begin()+ri(v.size()));} else if(h.size()){ if(v.size()&&ri(2))v[ri(v.size())]=h[0]; else if(v.size()<4)v.push_back(h[0]);} }
G mut(G g){G h=rnd(g.sym);int n=1+ri(3);while(n--)switch(ri(16)){case 0:g.re=h.re;break;case 1:g.oe=h.oe;break;case 2:g.rm=h.rm;break;case 3:g.om=h.om;break;case 4:g.x=h.x;break;case 5:g.y=h.y;break;case 6:g.my=h.my;break;case 7:g.nr=h.nr;break;case 8:g.ny=h.ny;break;
   case 9:case 10:mutv(g.l[0],h.l[0]);break;case 11:mutv(g.l[1],h.l[1]);break;case 12:mutv(g.bump,h.bump);break;case 13:mutv(g.bite,h.bite);break;case 14:mutv(g.tooth,h.tooth);break;case 15:mutv(g.nose,h.nose);break;} return g;}
string js(const G&g){ostringstream o;auto L=[&](const vector<Lash>&v){o<<"[";for(size_t i=0;i<v.size();i++)o<<(i?",":"")<<"["<<v[i].a<<","<<v[i].L<<"]";o<<"]";};
 o<<"{\"re\":"<<g.re<<",\"oe\":"<<g.oe<<",\"rm\":"<<g.rm<<",\"om\":"<<g.om<<",\"w\":"<<g.w<<",\"x\":"<<g.x<<",\"y\":"<<g.y<<",\"my\":"<<g.my<<",\"nr\":"<<g.nr<<",\"ny\":"<<g.ny<<",\"sym\":"<<g.sym<<",\"L\":";L(g.l[0]);o<<",\"R\":";L(g.l[1]);o<<",\"bump\":";L(g.bump);o<<",\"tooth\":";L(g.tooth);o<<",\"nose\":";L(g.nose);o<<",\"bite\":[";for(size_t i=0;i<g.bite.size();i++)o<<(i?",":"")<<"["<<g.bite[i].a<<","<<g.bite[i].d<<","<<g.bite[i].w<<"]";o<<"]}";return o.str();}
double score(const Res&r,const G&g){ if(!r.ok)return -2; if(r.d[0][1]<0||r.d[0][2]<0||r.d[1][2]<0)return -1+.0*r.free; int a=r.d[0][1],b=r.d[1][2],c=r.d[2][0]; double s=min(a,min(b,c))*.7+.3*a+.15*b+.15*c; if(r.d[0][3]>=0)s+=.5+.1*r.d[0][3]; int f=g.l[0].size()+(g.sym?0:g.l[1].size())+g.bump.size()+g.bite.size()+g.tooth.size()+g.nose.size(); return s-.12*f;}
#ifndef LIB
int main(int c,char**v){ rg.seed(atoi(v[1]));bool sym=atoi(v[2]);double T=atof(v[3]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  vector<tuple<double,G,Res>> P; long n=0; auto add=[&](double s,const G&g,const Res&r,size_t M){ string j=js(g);for(auto&p:P)if(js(get<1>(p))==j)return; P.push_back({s,g,r});stable_sort(P.begin(),P.end(),[](auto&a,auto&b){return get<0>(a)>get<0>(b);});if(P.size()>M)P.pop_back();};
  int rounds=v[4]?atoi(v[4]):4; tuple<double,G,Res> BEST;get<0>(BEST)=-9;
  for(int ro=0;ro<rounds;ro++){P.clear();double a=T*ro/rounds,b=T*(ro+1)/rounds; while(el()<a+(b-a)*.25){G g=rnd(sym);Res r=eval(g);n++;add(score(r,g),g,r,16);} 
    while(el()<b){ G g=mut(get<1>(P[ri(P.size())]));Res r=eval(g);n++;double s=score(r,g);if(s>=get<0>(P.back()))add(s,g,r,16);} 
    for(int i=0;i<2;i++){auto&[s,g,r]=P[i]; printf("%.2f sh%d ha%d as%d | angry %d | free %.3f comp %d n %ld\n%s\n",s,r.d[0][1],r.d[1][2],r.d[2][0],r.d[0][3],r.free,r.comp,n,js(g).c_str());} fflush(stdout);}
}
#endif
