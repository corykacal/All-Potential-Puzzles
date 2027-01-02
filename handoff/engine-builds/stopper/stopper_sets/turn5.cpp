// Box 3x3x3 with a hole in the top wall. K polycubes. Count packings (all pieces inside) and which can be got in by slides.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef uint32_t u32;
static u64 S=1234567891011ULL; inline u32 rnd(){S^=S<<13;S^=S>>7;S^=S<<17;return (u32)(S>>20);} inline int R(int n){return rnd()%n;}
const int N=3; typedef array<int,3> P3; typedef vector<P3> Shape;
inline int id(int x,int y,int z){return x+3*y+9*z;}
vector<array<array<int,3>,3>> rots;
void mk(){ int p[3]={0,1,2}; do{ for(int s=0;s<8;s++){ int m[3][3]={}; for(int i=0;i<3;i++) m[i][p[i]]=(s>>i&1)?-1:1; int d=m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]); if(d==1){array<array<int,3>,3> a;for(int i=0;i<3;i++)for(int j=0;j<3;j++)a[i][j]=m[i][j];rots.push_back(a);} } }while(next_permutation(p,p+3)); }
Shape norm(Shape s){ P3 lo={99,99,99}; for(auto&c:s)for(int i=0;i<3;i++)lo[i]=min(lo[i],c[i]); for(auto&c:s)for(int i=0;i<3;i++)c[i]-=lo[i]; sort(s.begin(),s.end()); return s; }
Shape rot(const Shape&s,int r){ Shape o; for(auto&c:s){P3 q; for(int i=0;i<3;i++) q[i]=rots[r][i][0]*c[0]+rots[r][i][1]*c[1]+rots[r][i][2]*c[2]; o.push_back(q);} return norm(o); }
// printable without support: some orientation where each column is filled from the bed (height field)
bool heightfield(const Shape&s){ for(int r=0;r<24;r++){ Shape t=rot(s,r); set<P3> q(t.begin(),t.end()); bool ok=true; for(auto&c:t) if(c[2]>0&&!q.count({c[0],c[1],c[2]-1})){ok=false;break;} if(ok) return true;} return false; }
struct Place{u32 mask;Shape s;};
int K; 
// grid for motion: x,y in -? .. ; outside region above z>=4 is free. use coordinates x 0..2,y 0..2 inside; through hole z=3; above z>=4 pieces may go anywhere, treat as removed when all cells z>=3+? 
bool blockedCell(int x,int y,int z,int hole){ if(z>=4) return false; if(x<0||y<0||x>2||y>2) return true; if(z<0) return true; if(z==3) return !(hole>>(x+3*y)&1); return false; }
// BFS over joint offsets. each piece offset (dx,dy,dz) from its packed pose, or OUT.
static bool SINGLE=false;
int solveMoves(const vector<Shape>&p,int hole,long&states,vector<int>&order,int cap=400000){
  int k=p.size(); struct St{array<signed char,15> o;}; auto key=[&](const array<signed char,15>&o){u64 h=0;for(int i=0;i<3*k;i++) h=h*17+(o[i]+6);return h;};
  unordered_map<u64,int> dist; dist.reserve(1<<16); unordered_map<u64,u64> par; vector<array<signed char,15>> q; array<signed char,15> s0{}; for(int i=3*k;i<15;i++)s0[i]=0; const signed char OUT=10;
  q.push_back(s0); dist[key(s0)]=0; auto cellsFree=[&](const array<signed char,15>&o,u32 grp)->bool{ // check moved group vs walls and others
    bool occ[9][9][11]; memset(occ,0,sizeof occ); for(int i=0;i<k;i++) if(!(grp>>i&1)&&o[3*i]!=OUT) for(auto&c:p[i]){int x=c[0]+o[3*i]+3,y=c[1]+o[3*i+1]+3,z=c[2]+o[3*i+2]; if(z<11&&x>=0&&x<9&&y>=0&&y<9) occ[x][y][z]=true;}
    for(int i=0;i<k;i++) if(grp>>i&1) for(auto&c:p[i]){int x=c[0]+o[3*i],y=c[1]+o[3*i+1],z=c[2]+o[3*i+2]; if(blockedCell(x,y,z,hole)) return false; if(x+3<0||x+3>=9||y+3<0||y+3>=9) continue; if(z<11&&occ[x+3][y+3][z]) return false;} return true; };
  for(size_t i=0;i<q.size();i++){ if((int)q.size()>cap){states=q.size();return -2;} auto s=q[i]; int d=dist[key(s)]; u32 alive=0; for(int j=0;j<k;j++) if(s[3*j]!=OUT) alive|=1<<j; if(!alive){ states=q.size(); return d; }
    for(u32 g=alive;g;g=(g-1)&alive) if(!SINGLE||!(g&(g-1))) for(int ax=0;ax<3;ax++) for(int sg=-1;sg<=1;sg+=2){ auto t=s; bool rel=false; for(int step=1;step<=6;step++){ bool bad=false; for(int j=0;j<k;j++) if(g>>j&1){ t[3*j+ax]+=sg; if(abs(t[3*j+ax])>5) bad=true;} if(bad) break; if(!cellsFree(t,g)) break;
          auto u=t; for(int j=0;j<k;j++) if((g>>j&1)){ bool out=true; for(auto&c:p[j]) if(c[2]+t[3*j+2]<4) out=false; if(out){u[3*j]=u[3*j+1]=u[3*j+2]=OUT; rel=true;} }
          u64 kk=key(u); if(!dist.count(kk)){dist[kk]=d+1;q.push_back(u);} if(rel) break; } } }
  states=q.size(); return -1; }


// ---- quarter turns inside the box. A turn about any integer or half-integer centre is legal when every cell swept by the slightly shrunk piece is free.
struct Turn{int ori;P3 d;vector<P3> sw;};
struct PT{vector<Shape> o;vector<vector<Turn>> t;};
PT mkPT(const Shape&s,double half){ PT p; map<Shape,int> ix; for(int r=0;r<24;r++){Shape q=rot(s,r); if(!ix.count(q)){ix[q]=p.o.size();p.o.push_back(q);}} p.t.resize(p.o.size());
  for(size_t k=0;k<p.o.size();k++){ map<pair<int,P3>,vector<set<P3>>> best; for(int ax=0;ax<3;ax++){int u=(ax+1)%3,v=(ax+2)%3; for(int sg=-1;sg<=1;sg+=2) for(int a2=-2;a2<=8;a2++) for(int b2=-2;b2<=8;b2++){ if((a2&1)!=(b2&1)) continue; double cu=a2/2.0,cv=b2/2.0; set<P3> sw; bool big=false; for(auto&c:p.o[k]){ for(int deg=3;deg<90&&!big;deg+=3){ double th=sg*deg*M_PI/180,C=cos(th),Sn=sin(th); for(int i=0;i<4;i++)for(int j=0;j<4;j++){ double pu=c[u]+half*(-1+2*i/3.0)-cu,pv=c[v]+half*(-1+2*j/3.0)-cv; double qu=cu+C*pu-Sn*pv,qv=cv+Sn*pu+C*pv; P3 e; e[ax]=c[ax];e[u]=(int)floor(qu+0.5);e[v]=(int)floor(qv+0.5); sw.insert(e);} } if(sw.size()>40) big=true; } if(big) continue; Shape e; for(auto&c:p.o[k]){P3 q; q[ax]=c[ax]; double pu=c[u]-cu,pv=c[v]-cv; q[u]=(int)lround(cu-sg*pv); q[v]=(int)lround(cv+sg*pu); e.push_back(q); sw.insert(q);} P3 lo={99,99,99}; for(auto&c:e)for(int i=0;i<3;i++)lo[i]=min(lo[i],c[i]); Shape n=norm(e); int o=ix[n]; auto&V=best[{o,lo}]; bool dom=false; for(auto&w:V) if(includes(sw.begin(),sw.end(),w.begin(),w.end())){dom=true;break;} if(!dom) V.push_back(sw); } }
    for(auto&b:best) for(auto&w:b.second) p.t[k].push_back({b.first.first,b.first.second,vector<P3>(w.begin(),w.end())}); } return p; }
// can this packing be taken out with slides (single or grouped) and quarter turns? 1 yes, 0 no, -1 too many states
int outWithTurns(const vector<PT>&pt,const vector<Shape>&place,int hole,long cap,long&st,bool turns){ int k=pt.size(); typedef array<signed char,4> Q; typedef array<Q,5> St; auto key=[&](const St&s){__uint128_t h=0;for(int i=0;i<k;i++) h=(h<<15)|(u64)(s[i][0]<0?32767:(s[i][0]+24*((s[i][1]+4)+11*((s[i][2]+4)+11*(s[i][3]))))%32767); return h;}; St s0{}; for(int i=0;i<k;i++){P3 lo={99,99,99}; for(auto&c:place[i])for(int j=0;j<3;j++)lo[j]=min(lo[j],c[j]); Shape n=norm(place[i]); int o=-1; for(size_t j=0;j<pt[i].o.size();j++) if(pt[i].o[j]==n) o=j; s0[i]={(signed char)o,(signed char)lo[0],(signed char)lo[1],(signed char)lo[2]};}
  set<__uint128_t> seen{key(s0)}; vector<St> q{s0}; for(size_t h=0;h<q.size();h++){ if((long)q.size()>cap){st=q.size();return -1;} St s=q[h]; int alive=0; for(int i=0;i<k;i++) alive+=s[i][0]>=0; if(alive==0){st=q.size();return 1;}
    bool occ[11][11][9]; auto fill_=[&](int skip){memset(occ,0,sizeof occ); for(int i=0;i<k;i++) if(s[i][0]>=0&&!(skip>>i&1)) for(auto&c:pt[i].o[s[i][0]]){int x=c[0]+s[i][1]+4,y=c[1]+s[i][2]+4,z=c[2]+s[i][3]; if(z<9&&x>=0&&y>=0&&x<11&&y<11) occ[x][y][z]=1;}};
    auto freeC=[&](int x,int y,int z){ if(blockedCell(x,y,z,hole)) return false; if(z>=9||x<-4||y<-4||x>6||y>6) return true; return !occ[x+4][y+4][z]; };
    auto push=[&](St t){ for(int i=0;i<k;i++) if(t[i][0]>=0&&t[i][3]>=4) t[i]={-1,0,0,0}; for(int i=0;i<k;i++) if(t[i][0]>=0&&(abs(t[i][1])>3||abs(t[i][2])>3)) return; __uint128_t kk=key(t); if(seen.insert(kk).second) q.push_back(t); };
    int live=0; for(int i=0;i<k;i++) if(s[i][0]>=0) live|=1<<i; for(int g=live;g;g=(g-1)&live){ if(g==live&&alive>1) { /* whole load together is allowed too */ } fill_(g); for(int ax=0;ax<3;ax++)for(int sg=-1;sg<=1;sg+=2){ bool ok=true; for(int i=0;i<k&&ok;i++) if(g>>i&1) for(auto&c:pt[i].o[s[i][0]]){int p[3]={c[0]+s[i][1],c[1]+s[i][2],c[2]+s[i][3]}; p[ax]+=sg; if(!freeC(p[0],p[1],p[2])){ok=false;break;}} if(!ok) continue; St t=s; for(int i=0;i<k;i++) if(g>>i&1) t[i][1+ax]+=sg; push(t);} }
    if(turns) for(int i=0;i<k;i++) if(s[i][0]>=0){ fill_(1<<i); for(auto&t:pt[i].t[s[i][0]]){ bool ok=true; for(auto&c:t.sw) if(!freeC(c[0]+s[i][1],c[1]+s[i][2],c[2]+s[i][3])){ok=false;break;} if(!ok) continue; St n=s; n[i]={(signed char)t.ori,(signed char)(s[i][1]+t.d[0]),(signed char)(s[i][2]+t.d[1]),(signed char)(s[i][3]+t.d[2])}; if(n[i][3]<0) continue; push(n);} } }
  st=q.size(); return 0; }
// Flush version: the hole is one pitch deep; solved = every hole cell filled, nothing above the rim.
struct Pc{Shape s;};

// For each grid: can this finished box be taken apart by slides and quarter turns (exhaustive on the grid)?
int main(int c,char**v){ mk(); double half=atof(v[1]); string g; while(cin>>g){ int k=0,hole=0; for(char ch:g) if(ch!='.') k=max(k,ch-'A'+1); vector<Shape> ps(k); for(int i=0;i<36;i++) if(g[i]!='.'){ ps[g[i]-'A'].push_back({i%3,i/3%3,i/9}); if(i>=27) hole|=1<<(i-27); } K=k; vector<PT> pt; for(auto&p:ps){ Shape q=p; sort(q.begin(),q.end()); static map<Shape,PT> memo; Shape nq=norm(q); if(!memo.count(nq)) memo[nq]=mkPT(nq,half); pt.push_back(memo[nq]); } long a=0,b=0; int s0=outWithTurns(pt,ps,hole,400000,a,false),s1=outWithTurns(pt,ps,hole,400000,b,true); printf("%s slides %d turns %d states %ld %ld\n",g.c_str(),s0,s1,a,b); fflush(stdout);} }
