// all variants: same hill-climb budget, exact BFS. dirs E W N S (reverse = d^1)
#include <bits/stdc++.h>
using namespace std; typedef array<int,3> V; typedef array<V,3> M;
mt19937 rng(7); int rnd(int n){return rng()%n;}
// orientation = face ids at T B N S E W ; ids 0..5 named by home slot; star = id0
int ori[24][6],tipT[24][4];
void initO(){map<array<int,6>,int> id;vector<array<int,6>> q={{5,0,1,2,3,4}};id[q[0]]=0;
 auto tip=[](array<int,6>o,int d){int T=o[0],B=o[1],N=o[2],S=o[3],E=o[4],W=o[5];
  if(d==0)return array<int,6>{W,E,N,S,T,B}; if(d==1)return array<int,6>{E,W,N,S,B,T};
  if(d==2)return array<int,6>{S,N,T,B,E,W}; return array<int,6>{N,S,B,T,E,W};};
 for(size_t i=0;i<q.size();i++)for(int d=0;d<4;d++){auto t=tip(q[i],d);if(!id.count(t)){id[t]=q.size();q.push_back(t);}tipT[i][d]=id[t];}
 assert(q.size()==24);for(int i=0;i<24;i++)for(int k=0;k<6;k++)ori[i][k]=q[i][k];}
struct Met{int L=-1;int reach=0;double br=0;int dec=0;double ways=0,dead=0;double walk=0;string path;};
struct Var{string name;int W,H;virtual int N()=0;virtual int start()=0;virtual bool goal(int s)=0;virtual int nx(int s,int d)=0;
 virtual void randomize()=0;virtual void mutate()=0;virtual vector<int> get()=0;virtual void set(vector<int>)=0;virtual string show()=0;virtual int moves(){return 4;}
 vector<int> dist,par;
 Met eval(bool full){Met m;int n=N();dist.assign(n,-1);if(full)par.assign(n,-1);vector<double> w(full?n:0);int s=start();if(s<0)return m;vector<int>q={s};dist[s]=0;if(full)w[s]=1;int g=-1;int K=moves();
  for(size_t i=0;i<q.size();i++){int u=q[i];if(g<0&&goal(u)){g=u;m.L=dist[u];if(!full)return m;}
   for(int d=0;d<K;d++){int v=nx(u,d);if(v<0)continue;if(dist[v]<0){dist[v]=dist[u]+1;if(full)par[v]=u*8+d;q.push_back(v);}if(full&&dist[v]==dist[u]+1)w[v]+=w[u];}}
  if(!full||g<0)return m;m.reach=q.size();double e=0;for(int u:q)for(int d=0;d<K;d++)if(nx(u,d)>=0)e++;m.br=e/q.size()-1;
  for(int u:q)if(goal(u)&&dist[u]==m.L)m.ways+=w[u];
  vector<int> p;int u=g;while(u!=s){int x=par[u];p.push_back(x%8);u=x/8;}reverse(p.begin(),p.end());u=s;
  for(size_t i=0;i<p.size();i++){int c=0;for(int d=0;d<K;d++)if(nx(u,d)>=0&&!(K==4&&i&&d==(p[i-1]^1)))c++;if(c>1)m.dec++;m.path+="EWNS"[p[i]&3];u=nx(u,p[i]);}
  vector<vector<int>> rev(n);for(int a:q)for(int d=0;d<K;d++){int b=nx(a,d);if(b>=0)rev[b].push_back(a);}
  vector<char> ok(n);vector<int> r;for(int a:q)if(goal(a)){ok[a]=1;r.push_back(a);}for(size_t i=0;i<r.size();i++)for(int a:rev[r[i]])if(!ok[a]){ok[a]=1;r.push_back(a);}
  m.dead=1-double(r.size())/q.size();
  int win=0;for(int t=0;t<2000;t++){int a=s,last=-1;for(int k=0;k<5*m.L;k++){int c[8],z=0;for(int d=0;d<K;d++)if(!(K==4&&last>=0&&d==(last^1))&&nx(a,d)>=0)c[z++]=d;if(!z)c[z++]=last^1;int d=c[rnd(z)];int b=nx(a,d);if(b<0)break;a=b;last=d;if(goal(a)){win++;break;}}}m.walk=win/2000.;
  return m;}};
int DX[4]={1,-1,0,0},DY[4]={0,0,-1,1};// row 0 = north/top
struct Grid:Var{vector<int>c;int st=0; // c: peg codes; -1 blank, -2 hole
 int step(int a,int d){int x=a%W+DX[d],y=a/W+DY[d];return x<0||y<0||x>=W||y>=H?-1:y*W+x;}
 vector<int> get()override{auto v=c;v.push_back(st);return v;}void set(vector<int>v)override{st=v.back();v.pop_back();c=v;}
 string show()override{string s;for(int i=0;i<W*H;i++){s+=c[i]==-1?'.':c[i]==-2?'#':char('0'+c[i]);if(i%W==W-1)s+=i==W*H-1?" ":"/";}return s+"start "+to_string(st%W)+","+to_string(st/W)+"(row)";}};
struct Base:Grid{int mode;bool holes;/*0 strict,1 nested chain,2 yaw keyed*/Base(string n,int w,int h,int m,bool ho=false){name=n;W=w;H=h;mode=m;holes=ho;}
 int N()override{return W*H*24;}bool fit(int p,int o){if(p==-1)return 1;if(p==-2)return 0;int f=ori[o][1];if(mode==0)return p==f;if(mode==1)return p>=f;return p/4==f&&yaw(o)==p%4;}
 int yaw(int o){int f=ori[o][1],r=f==0||f==5?1:0;int k=ori[o][2];/*north neighbour identifies yaw*/int z=0;for(int i=0;i<6;i++)if(i!=f&&i!=5-f&&!((f==1&&i==2)||(f==2&&i==1)||(f==3&&i==4)||(f==4&&i==3)||(f==1&&i==4))){}
  vector<int>a;for(int s=2;s<6;s++)a.push_back(ori[o][s]);sort(a.begin(),a.end());(void)r;(void)z;return lower_bound(a.begin(),a.end(),k)-a.begin();}
 int start()override{return fit(c[st],0)?st*24:-1;}bool goal(int s)override{int p=c[s/24];return(mode==2?p>=0&&p/4==0:p==0)&&ori[s%24][1]==0;}
 int nx(int s,int d)override{int b=step(s/24,d);if(b<0)return-1;int o=tipT[s%24][d];return fit(c[b],o)?b*24+o:-1;}
 int rp(){int k=rnd(10);if(k<3)return-1;if(k<5)return holes?-2:-1;return mode==2?4+rnd(20):1+rnd(5);}
 void randomize()override{c.resize(W*H);for(int&x:c)x=rp();int g=rnd(W*H);do st=rnd(W*H);while(st==g);c[g]=mode==2?rnd(4):0;c[st]=-1;}
 void mutate()override{int k=1+rnd(3);while(k--){int a=rnd(W*H),b=rnd(W*H);if(rnd(2)||c[a]==0||(mode==2&&c[a]>=0&&c[a]<4)||a==st)swap(c[a],c[b]),st=st==a?b:st==b?a:st;else c[a]=rp();}}};
struct Press:Grid{int K;bool pick;/*pick: six different shapes picked up; start on star*/Press(string n,int w,int h,int k,bool p){name=n;W=w;H=h;K=k;pick=p;}
 vector<int>idx;int so=0;void prep(){idx.assign(W*H,-1);int k=0;for(int i=0;i<W*H;i++)if(c[i]>=0)idx[i]=k++;}
 void set(vector<int>v)override{Grid::set(v);prep();}
 int N()override{return (W*H*24)<<K;}int start()override{int m=0;if(pick){if(c[st]!=0)return-1;m=1<<idx[st];}else if(c[st]!=-1)return-1;return((st*24+so)<<K)|m;}
 bool goal(int s)override{return (s&((1<<K)-1))==(1<<K)-1;}
 int nx(int s,int d)override{int m=s&((1<<K)-1),q=s>>K;int b=step(q/24,d);if(b<0||c[b]==-2)return-1;int o=tipT[q%24][d];int i=idx[b];if(i>=0&&!(m>>i&1)){if(ori[o][1]!=c[b])return-1;m|=1<<i;}return((b*24+o)<<K)|m;}
 void randomize()override{c.assign(W*H,-1);vector<int>p(W*H);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);for(int i=0;i<K;i++)c[p[i]]=pick?i:rnd(6);st=pick?p[0]:p[K];prep();}
 void mutate()override{int k=1+rnd(2);while(k--){int a=rnd(W*H),b=rnd(W*H);if(!pick&&c[a]>=0&&rnd(3)==0){c[a]=rnd(6);continue;}swap(c[a],c[b]);st=st==a?b:st==b?a:st;}prep();}};
struct Two:Grid{Two(string n,int w,int h){name=n;W=w;H=h;}int s2=1;int moves()override{return 8;}int A(){return W*H*24;}
 int N()override{return A()*A();}bool fit(int p,int o){return p==-1||p==ori[o][1];}
 vector<int> get()override{auto v=c;v.push_back(s2);v.push_back(st);return v;}void set(vector<int>v)override{st=v.back();v.pop_back();s2=v.back();v.pop_back();c=v;}
 int start()override{return c[st]==-1&&c[s2]==-1&&st!=s2?st*24*A()+s2*24:-1;}
 bool goal(int s)override{int a=s/A(),b=s%A();return c[a/24]==0&&c[b/24]==0;}
 int nx(int s,int d)override{int q[2]={s/A(),s%A()};int k=d/4;int b=step(q[k]/24,d&3);if(b<0||b==q[1-k]/24)return-1;int o=tipT[q[k]%24][d&3];if(!fit(c[b],o))return-1;q[k]=b*24+o;return q[0]*A()+q[1];}
 void randomize()override{vector<int>p(W*H);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);c.assign(W*H,-1);for(int&x:c)x=rnd(2)?-1:1+rnd(5);c[p[0]]=c[p[1]]=0;st=p[2];s2=p[3];c[st]=c[s2]=-1;}
 void mutate()override{int k=1+rnd(2);while(k--){int a=rnd(W*H),b=rnd(W*H);if(c[a]!=0&&a!=st&&a!=s2&&rnd(2))c[a]=rnd(2)?-1:1+rnd(5);else{swap(c[a],c[b]);st=st==a?b:st==b?a:st;s2=s2==a?b:s2==b?a:s2;}}}
 string show()override{return Grid::show()+" & "+to_string(s2%W)+","+to_string(s2/W);}};
// 3D stuff
M mul(M a,M b){M c;for(int i=0;i<3;i++)for(int j=0;j<3;j++){c[i][j]=0;for(int k=0;k<3;k++)c[i][j]+=a[i][k]*b[k][j];}return c;}
V ap(M a,V v){V r;for(int i=0;i<3;i++)r[i]=a[i][0]*v[0]+a[i][1]*v[1]+a[i][2]*v[2];return r;}
V cr(V a,V b){return{a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
M rot90(V k){M r;for(int i=0;i<3;i++)for(int j=0;j<3;j++)r[i][j]=k[i]*k[j];/*cos=0*/r[0][1]-=k[2];r[0][2]+=k[1];r[1][0]+=k[2];r[1][2]-=k[0];r[2][0]-=k[1];r[2][1]+=k[0];return r;}
vector<M> R24;map<M,int> Rid;void init3(){M I={{{1,0,0},{0,1,0},{0,0,1}}};R24={I};Rid[I]=0;for(size_t i=0;i<R24.size();i++)for(V k:{V{1,0,0},V{0,1,0},V{0,0,1}}){M t=mul(rot90(k),R24[i]);if(!Rid.count(t)){Rid[t]=R24.size();R24.push_back(t);}}assert(R24.size()==24);}
V invap(M a,V v){V r;for(int i=0;i<3;i++)r[i]=a[0][i]*v[0]+a[1][i]*v[1]+a[2][i]*v[2];return r;}
int fid(V v){return v[2]==-1?0:v[2]==1?5:v[1]==1?1:v[1]==-1?2:v[0]==1?3:4;}
struct Shell:Var{int n;vector<V>P,Nn;map<pair<V,V>,int>id;vector<int>c,T;int st; // outside of an n-cube
 Shell(string nm,int k){name=nm;n=k;W=6*n*n;H=1;for(V u:{V{0,0,1},V{0,0,-1},V{0,1,0},V{0,-1,0},V{1,0,0},V{-1,0,0}})for(int i=0;i<n;i++)for(int j=0;j<n;j++){V p;int z=0;for(int a=0;a<3;a++)p[a]=u[a]?(u[a]>0?n-1:0):(z++?j:i);id[{p,u}]=P.size();P.push_back(p);Nn.push_back(u);}
  T.assign(W*24*4,-1);for(int a=0;a<W;a++){vector<V>ds;V u=Nn[a];for(V v:{V{1,0,0},V{-1,0,0},V{0,1,0},V{0,-1,0},V{0,0,1},V{0,0,-1}})if(v[0]*u[0]+v[1]*u[1]+v[2]*u[2]==0)ds.push_back(v);
   for(int d=0;d<4;d++){V v=ds[d],q=P[a];bool in=1;for(int i=0;i<3;i++){q[i]+=v[i];if(q[i]<0||q[i]>=n)in=0;}M r=rot90(cr(u,v));int b;M rr;if(in){b=id[{q,u}];rr=r;}else{b=id[{P[a],v}];rr=mul(r,r);}
    for(int o=0;o<24;o++)T[(a*24+o)*4+d]=b*24+Rid[mul(rr,R24[o])];}}}
 int face(int s){V u=Nn[s/24];for(int&x:u)x=-x;return fid(invap(R24[s%24],u));}
 int N()override{return W*24;}int start()override{int o=0;while(face(st*24+o)!=5)o++;return c[st]==-1?st*24+o:-1;}bool goal(int s)override{return c[s/24]==0&&face(s)==0;}
 int nx(int s,int d)override{int t=T[s*4+d];int p=c[t/24];return p==-1||p==face(t)?t:-1;}
 int rp(){return rnd(5)<2?-1:1+rnd(5);}void randomize()override{c.resize(W);for(int&x:c)x=rp();int g=rnd(W);do st=rnd(W);while(st==g);c[g]=0;c[st]=-1;}
 void mutate()override{int k=1+rnd(3);while(k--){int a=rnd(W),b=rnd(W);if(c[a]!=0&&a!=st&&rnd(2))c[a]=rp();else{swap(c[a],c[b]);st=st==a?b:st==b?a:st;}}}
 vector<int> get()override{auto v=c;v.push_back(st);return v;}void set(vector<int>v)override{st=v.back();v.pop_back();c=v;}
 string show()override{string s;for(int i=0;i<W;i++){s+=c[i]==-1?'.':char('0'+c[i]);if(i%(n*n)==n*n-1)s+="|";}return s+" start "+to_string(st)+" (faces +z -z +y -y +x -x)";}};
struct Dom:Grid{Dom(string n,int w,int h){name=n;W=w;H=h;} // ends 0 star,1 ; sides unit0:2,3,4,5 unit1:3,4,5,2
 int N()override{return W*H*2*24;}int pock(int u,V f){int k=fid(f);if(k==0)return 0;if(k==5)return 1;static int m[2][5]={{0,2,3,4,5},{0,3,2,5,4}};return m[u][k];}
 // y up = north; row = H-1-y
 bool fitU(int x,int y,int o,int u){if(x<0||y<0||x>=W||y>=H)return 0;int p=c[(H-1-y)*W+x];if(p==-2)return 0;if(p==-1)return 1;return p==pock(u,invap(R24[o],V{0,0,-1}));}
 int enc(int x,int y,int z,int o){return((y*W+x)*2+z)*24+o;}
 bool legal(int x,int y,int z,int o){V a=ap(R24[o],V{0,0,1});int X=x+a[0],Y=y+a[1],Z=z+a[2];if(z==0&&!fitU(x,y,o,0))return 0;if(Z==0&&!fitU(X,Y,o,1))return 0;return 1;}
 int start()override{int x=st%W,y=H-1-st/W;int o=0;/*upside down: star up*/while(!(ap(R24[o],V{0,0,1})[2]==-1))o++;return c[st]==-1?enc(x,y,1,o):-1;}
 bool goal(int s)override{int o=s%24,q=s/24,z=q%2,a=q/2;if(z||ap(R24[o],V{0,0,1})[2]!=1)return 0;return c[(H-1-a/W)*W+a%W]==0;}
 int nx(int s,int d)override{int o=s%24,q=s/24,z=q%2,a=q/2,x=a%W,y=a/W;V ax=ap(R24[o],V{0,0,1});int X=x+ax[0],Y=y+ax[1];V v={d==0?1:d==1?-1:0,d==2?1:d==3?-1:0,0};
  int f0=x*v[0]+y*v[1],f1=X*v[0]+Y*v[1];int P=max(f0,f1);/*leading cell*/int nz=P-f0;int nf=P+1+z;M r=mul(rot90(cr(V{0,0,1},v)),R24[o]);int nX=x+(nf-f0)*v[0],nY=y+(nf-f0)*v[1];V b=ap(r,V{0,0,1});int o2=Rid[r];
  if(nX<0||nY<0||nX>=W||nY>=H)return-1;assert(nz>=0&&nz<2&&nz+b[2]>=0&&nz+b[2]<2);return legal(nX,nY,nz,o2)?enc(nX,nY,nz,o2):-1;}
 int rp(){int k=rnd(10);return k<6?-1:1+rnd(5);}
 void randomize()override{c.resize(W*H);for(int&x:c)x=rp();int g=rnd(W*H);do st=rnd(W*H);while(st==g);c[g]=0;c[st]=-1;}
 void mutate()override{int k=1+rnd(3);while(k--){int a=rnd(W*H),b=rnd(W*H);if(c[a]!=0&&a!=st&&rnd(2))c[a]=rp();else{swap(c[a],c[b]);st=st==a?b:st==b?a:st;}}}};
void run(Var&v,double sec){auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 vector<int>best;int B=-1;long ev=0;vector<int> samp;
 while(el()<sec){v.randomize();auto cur=v.get();int L=v.eval(0).L;ev++;if(samp.size()<400)samp.push_back(L);int stale=0;while(stale<1500&&el()<sec){v.set(cur);v.mutate();int l=v.eval(0).L;ev++;if(l>=L){if(l>L)stale=0;L=l;cur=v.get();}else if(rnd(400)==0&&l>0){L=l;cur=v.get();}stale++;if(L>B){B=L;best=cur;}}}
 v.set(best);Met m=v.eval(1);vector<int>g;for(int x:samp)if(x>=0)g.push_back(x);sort(g.begin(),g.end());
 printf("%-22s L=%d reach=%d branch=%.2f decisions=%d ways=%.0f dead=%.2f randwalk5L=%.3f | random: solvable %.2f median %d | evals %ld\n   %s\n   %s\n",v.name.c_str(),m.L,m.reach,m.br,m.dec,m.ways,m.dead,m.walk,double(g.size())/samp.size(),g.empty()?-1:g[g.size()/2],ev,v.show().c_str(),m.path.c_str());fflush(stdout);}
#ifndef LIB
int main(int c,char**a){initO();init3();double s=atof(a[1]);
 {Base b("base 4x4",4,4,0);run(b,s);}{Base b("base 5x5",5,5,0);run(b,s);}
 {Base b("nested 4x4",4,4,1);run(b,s);}{Base b("nested 5x5",5,5,1);run(b,s);}{Base b("yaw-keyed 5x5",5,5,2);run(b,s);}
 {Press b("press-all 8pegs 4x4",4,4,8,0);run(b,s);}
 {Press b("fill-cube 3x3",3,3,6,1);run(b,s);}{Press b("fill-cube 3x4",4,3,6,1);run(b,s);}{Press b("fill-cube 4x4",4,4,6,1);run(b,s);}
 {Two b("two cubes 3x3",3,3);run(b,s);}{Two b("two cubes 4x3",4,3);run(b,s);}
 {Shell b("shell 2x2x2",2);run(b,s);}{Shell b("shell 3x3x3",3);run(b,s);}
 {Dom b("domino 5x5",5,5);run(b,s);}{Dom b("domino 6x6",6,6);run(b,s);}}
#endif
