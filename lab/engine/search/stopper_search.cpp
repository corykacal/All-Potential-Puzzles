// Stopper. Searches block sets with one way in and a flush last block. Run: stopper_search 4 2 4 3 6 1  (blocks, empty cells, seconds, smallest hole, largest hole, seed)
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
int solveMoves(const vector<Shape>&p,int hole,long&states,vector<int>&order,int cap=400000){
  int k=p.size(); struct St{array<signed char,15> o;}; auto key=[&](const array<signed char,15>&o){u64 h=0;for(int i=0;i<3*k;i++) h=h*17+(o[i]+6);return h;};
  unordered_map<u64,int> dist; dist.reserve(1<<16); unordered_map<u64,u64> par; vector<array<signed char,15>> q; array<signed char,15> s0{}; for(int i=3*k;i<15;i++)s0[i]=0; const signed char OUT=10;
  q.push_back(s0); dist[key(s0)]=0; auto cellsFree=[&](const array<signed char,15>&o,u32 grp)->bool{ // check moved group vs walls and others
    bool occ[9][9][11]; memset(occ,0,sizeof occ); for(int i=0;i<k;i++) if(!(grp>>i&1)&&o[3*i]!=OUT) for(auto&c:p[i]){int x=c[0]+o[3*i]+3,y=c[1]+o[3*i+1]+3,z=c[2]+o[3*i+2]; if(z<11&&x>=0&&x<9&&y>=0&&y<9) occ[x][y][z]=true;}
    for(int i=0;i<k;i++) if(grp>>i&1) for(auto&c:p[i]){int x=c[0]+o[3*i],y=c[1]+o[3*i+1],z=c[2]+o[3*i+2]; if(blockedCell(x,y,z,hole)) return false; if(x+3<0||x+3>=9||y+3<0||y+3>=9) continue; if(z<11&&occ[x+3][y+3][z]) return false;} return true; };
  for(size_t i=0;i<q.size();i++){ if((int)q.size()>cap){states=q.size();return -2;} auto s=q[i]; int d=dist[key(s)]; u32 alive=0; for(int j=0;j<k;j++) if(s[3*j]!=OUT) alive|=1<<j; if(!alive||!(alive&(alive-1))){ states=q.size(); return d; }
    for(u32 g=alive;g;g=(g-1)&alive) for(int ax=0;ax<3;ax++) for(int sg=-1;sg<=1;sg+=2){ auto t=s; bool rel=false; for(int step=1;step<=6;step++){ bool bad=false; for(int j=0;j<k;j++) if(g>>j&1){ t[3*j+ax]+=sg; if(abs(t[3*j+ax])>5) bad=true;} if(bad) break; if(!cellsFree(t,g)) break;
          auto u=t; for(int j=0;j<k;j++) if((g>>j&1)){ bool out=true; for(auto&c:p[j]) if(c[2]+t[3*j+2]<4) out=false; if(out){u[3*j]=u[3*j+1]=u[3*j+2]=OUT; rel=true;} }
          u64 kk=key(u); if(!dist.count(kk)){dist[kk]=d+1;q.push_back(u);} if(rel) break; } } }
  states=q.size(); return -1; }

// Flush version: the hole is one pitch deep; solved = every hole cell filled, nothing above the rim.
struct Pc{Shape s;};
int main(int argc,char**argv){ mk(); K=atoi(argv[1]); int voids=atoi(argv[2]); double T=atof(argv[3]); int hm=atoi(argv[4]),hM=atoi(argv[5]); S^=(u64)atoi(argv[6])*0x9E3779B97F4A7C15ULL; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  long tried=0,sets=0,tests=0,one=0; map<int,int> hist; struct Rec{double sc;int moves,fits,plugs;string txt;}; vector<Rec> rec; map<int,int> fitHist;
  while(el()<T){ tried++; int hole=0; int hs=hm+R(hM-hm+1); vector<int> hc{R(9)}; hole|=1<<hc[0]; int gg=0; while((int)hc.size()<hs&&gg++<100){int c=hc[R(hc.size())];int x=c%3,y=c/3;int d=R(4);int nx=x+(d==0)-(d==1),ny=y+(d==2)-(d==3);if(nx<0||ny<0||nx>2||ny>2)continue;int e=nx+3*ny;if(hole>>e&1)continue;hole|=1<<e;hc.push_back(e);} if((int)hc.size()<hs) continue;
    u64 region=(1u<<27)-1; for(int c:hc) region|=1ull<<(27+c); int cells=27+hs, tgt=cells-voids;
    int owner[36]; fill(owner,owner+36,-1); vector<vector<int>> pc(K); for(int i=0;i<K;i++){int c,g=0; do c=R(36); while((!(region>>c&1)||owner[c]>=0)&&++g<200); owner[c]=i;pc[i].push_back(c);} int used=K,guard=0; int cap=(tgt+K-1)/K+2;
    while(used<tgt&&guard++<3000){ int i=R(K); if((int)pc[i].size()>=cap) continue; int c=pc[i][R(pc[i].size())]; int x=c%3,y=c/3%3,z=c/9; int d=R(6); int nx=x+(d==0)-(d==1),ny=y+(d==2)-(d==3),nz=z+(d==4)-(d==5); if(nx<0||ny<0||nz<0||nx>2||ny>2||nz>3) continue; int e=id(nx,ny,nz); if(!(region>>e&1)||owner[e]>=0) continue; owner[e]=i;pc[i].push_back(e);used++; } if(used<tgt) continue; bool ok=true; for(int c:hc) if(owner[27+c]<0) ok=false; if(!ok) continue;
    vector<Shape> sh; for(int i=0;i<K;i++){Shape s; for(int c:pc[i]) s.push_back({c%3,c/3%3,c/9}); s=norm(s); if((int)s.size()<4||!heightfield(s)){ok=false;break;} sh.push_back(s);} if(!ok) continue; vector<Shape> can; for(auto&s:sh){Shape b=rot(s,0); for(int r=1;r<24;r++) b=min(b,rot(s,r)); can.push_back(b);} set<Shape> ds(can.begin(),can.end()); if((int)ds.size()<K) continue; sets++;
    struct Pl{u64 m;Shape s;}; vector<vector<Pl>> pl(K); u64 holeMask=0; for(int c:hc) holeMask|=1ull<<(27+c); int plugs=0; for(int i=0;i<K;i++){ set<Shape> os; for(int r=0;r<24;r++) os.insert(rot(sh[i],r)); bool plug=false; for(auto&o:os){ P3 hi={0,0,0}; for(auto&c:o)for(int j=0;j<3;j++)hi[j]=max(hi[j],c[j]); for(int x=0;x+hi[0]<3;x++)for(int y=0;y+hi[1]<3;y++)for(int z=0;z+hi[2]<4;z++){u64 m=0;Shape q;bool in=true;for(auto&c:o){int e=id(c[0]+x,c[1]+y,c[2]+z); if(!(region>>e&1)){in=false;break;} q.push_back({c[0]+x,c[1]+y,c[2]+z});m|=1ull<<e;} if(in){pl[i].push_back({m,q}); if((m&holeMask)==holeMask) plug=true;} } } plugs+=plug; }
    // all flush packings
    vector<vector<int>> sols; vector<int> cur(K); function<void(int,u64)> go=[&](int i,u64 occ){ if(sols.size()>400) return; if(i==K){ if((occ&holeMask)==holeMask) sols.push_back(cur); return;} for(size_t j=0;j<pl[i].size();j++) if(!(pl[i][j].m&occ)){cur[i]=j;go(i+1,occ|pl[i][j].m);} }; go(0,0); if(sols.empty()||sols.size()>400) continue;
    int reach=0,mv=0,idx=-1; long st; bool over=false; for(size_t q=0;q<sols.size()&&!over;q++){ vector<Shape> ps; for(int i=0;i<K;i++) ps.push_back(pl[i][sols[q][i]].s); vector<int> ord; int m=solveMoves(ps,hole,st,ord); if(m==-2) over=true; else if(m>=0){reach++;mv=m;idx=q;if(reach>1)break;} if(el()>T) over=true; } if(over) continue; tests++; if(reach!=1) continue; one++; hist[mv]++; fitHist[min<int>(sols.size(),20)]++;
    char b[2000]; int n=0; n+=sprintf(b+n,"hole "); for(int y=0;y<3;y++){for(int x=0;x<3;x++) n+=sprintf(b+n,"%c",(hole>>(x+3*y)&1)?'O':'#'); n+=sprintf(b+n," ");} n+=sprintf(b+n,"| layers z=0..3: "); char g[36]; memset(g,'.',36); for(int i=0;i<K;i++) for(auto&c:pl[i][sols[idx][i]].s) g[id(c[0],c[1],c[2])]='A'+i; for(int z=0;z<4;z++){for(int y=0;y<3;y++) n+=sprintf(b+n,"%.3s/",g+9*z+3*y); n+=sprintf(b+n,"  ");} set<char> top; for(int c:hc) top.insert(g[27+c]); rec.push_back({mv*2.0+min<int>(sols.size(),12)*1.0+plugs*1.5,mv,(int)sols.size(),plugs,b}); }
  printf("K %d voids %d hole %d-%d: tried %ld, printable distinct sets %ld, tested %ld, exactly one reachable %ld\n moves:",K,voids,hm,hM,tried,sets,tests,one); for(auto&h:hist) printf(" %d:%d",h.first,h.second); printf("\n flush arrangements that exist on paper (20=20 or more):"); for(auto&h:fitHist) printf(" %d:%d",h.first,h.second); puts(""); sort(rec.begin(),rec.end(),[](const Rec&a,const Rec&b){return a.sc>b.sc;}); for(size_t i=0;i<rec.size()&&i<6;i++) printf(" moves %d, flush on paper %d, reachable 1, pieces that could each plug the hole %d of %d : %s\n",rec[i].moves,rec[i].fits,rec[i].plugs,K,rec[i].txt.c_str()); }
