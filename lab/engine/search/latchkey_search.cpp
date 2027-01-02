// Latchkey. Searches slot routes and walls on both faces. Run: latchkey_search 3 4 1  (stops across, seconds, seed)
// C-KEY (LATCHKEY with both arms on the same side). Pixel model, 1 pixel = 8 mm.
// Slot = tree of pixels cut through the plate. F[z][pixel] = raised block on face z (z=0 back face, used when the key is pulled out; z=1 front face, used when it is pushed in).
// Arm at pixel p, direction d lies over pixel p+d. Turn sweeps p+d, diagonal, p+d'. Slide by a pixel needs the new pixel under the arm free. Push/pull needs the pixel under the arm free on the other face.
// Win: pulled, at the keyhole pixel, arm in the keyhole direction.
#include <bits/stdc++.h>
using namespace std;
typedef vector<char> VC;mt19937 rng;int M,N;int DX[4]={0,1,0,-1},DY[4]={1,0,-1,0};
struct B{VC slot;VC F[2];int s,sd,sz,e,ed;};
inline int px(int x,int y){return y*N+x;}
struct R{int d=-1,tog=0,turn=0,glide=0,reach=0,minT=-1,revis=0,wrong=0,side=0;double deg=0;string path;vector<int> sol;};
static inline bool fr(const B&b,int z,int x,int y){if(x<0||y<0||x>=N||y>=N)return true;return !b.F[z][px(x,y)];}
void nb(const B&b,int u,vector<array<int,2>>&out,bool glide){out.clear();int z=u&1,d=u>>1&3,p=u>>3,x=p%N,y=p/N;if(fr(b,1-z,x+DX[d],y+DY[d]))out.push_back({u^1,0});
  for(int q=1;q<4;q+=2){int e=(d+q)&3;if(fr(b,z,x+DX[e],y+DY[e])&&fr(b,z,x+DX[e]+DX[d],y+DY[e]+DY[d]))out.push_back({(p<<3)|(e<<1)|z,q});}
  for(int k=0;k<4;k++){int cx=x,cy=y;while(true){cx+=DX[k];cy+=DY[k];if(cx<0||cy<0||cx>=N||cy>=N||!b.slot[px(cx,cy)]||!fr(b,z,cx+DX[d],cy+DY[d]))break;out.push_back({(px(cx,cy)<<3)|(d<<1)|z,4+k});if(!glide)break;}}}
R solve(const B&b,bool verb){R r;int S=N*N*8;static vector<int>D,P;D.assign(S,-1);P.assign(S,-1);auto st=[&](int p,int d,int z){return(p<<3)|(d<<1)|z;};auto lie=[&](int p,int d,int z){return fr(b,z,p%N+DX[d],p/N+DY[d]);};
  if(!b.slot[b.s]||!b.slot[b.e]||!lie(b.s,b.sd,b.sz)||!lie(b.e,b.ed,0)||!lie(b.e,b.ed,1))return r;{int ex=b.e%N+DX[b.ed],ey=b.e/N+DY[b.ed];if(b.slot[px(ex,ey)])return r;}
  int s=st(b.s,b.sd,b.sz),g=st(b.e,b.ed,0);vector<int>Q={s};D[s]=0;vector<array<int,2>>o;long ed=0;for(size_t h=0;h<Q.size();h++){int u=Q[h];nb(b,u,o,true);for(auto&v:o)if(D[v[0]]<0){D[v[0]]=D[u]+1;P[v[0]]=u;Q.push_back(v[0]);}}
  r.reach=Q.size();r.d=D[g];if(r.d<0||!verb)return r;
  for(int v=g;v>=0;v=P[v])r.sol.push_back(v);reverse(r.sol.begin(),r.sol.end());set<int>nodes;for(size_t i=1;i<r.sol.size();i++){int u=r.sol[i-1],v=r.sol[i];if((u^v)==1){r.tog++;r.path+=(v&1)?"i":"o";}else if((u>>3)==(v>>3)){r.turn++;r.path+=(((v>>1)-(u>>1))&3)==1?")":"(";}else{r.glide++;int q=(v>>3)-(u>>3);int a=abs(q)>=N?abs(q)/N:abs(q);r.path+=abs(q)>=N?(q>0?"U":"D"):(q>0?"R":"L");if(a>1)r.path+=to_string(a);if(nodes.count(v>>3))r.revis++;nodes.insert(v>>3);}}
  // fewest push/pulls over all solutions
  {vector<int>T(S,1e9);deque<int>q;T[s]=0;q.push_back(s);while(!q.empty()){int u=q.front();q.pop_front();nb(b,u,o,false);for(auto&v:o){int w=(v[0]^u)==1;if(T[u]+w<T[v[0]]){T[v[0]]=T[u]+w;if(w)q.push_back(v[0]);else q.push_front(v[0]);}}}r.minT=T[g];}
  // unit-step graph: degree, and how much lies off the solution
  {set<int>on;int cur=s;for(size_t i=0;i<r.sol.size();i++)on.insert(r.sol[i]);for(int u:Q){nb(b,u,o,false);ed+=o.size();}r.deg=(double)ed/Q.size();}
  return r;}
// bridges: cut states on every solution => measures corridor; returns number of unit-graph states that every solution must visit
int forced(const B&b,const R&r){int S=N*N*8;int cnt=0;int s=r.sol.front(),g=r.sol.back();vector<array<int,2>>o;for(size_t i=1;i+1<r.sol.size();i++){int ban=r.sol[i];VC seen(S,0);vector<int>q={s};seen[s]=1;seen[ban]=1;for(size_t h=0;h<q.size();h++){nb(b,q[h],o,false);for(auto&v:o)if(!seen[v[0]]){seen[v[0]]=1;q.push_back(v[0]);}}if(!seen[g])cnt++;}return cnt;}
// expected number of unit moves of an aimless player who never undoes the last move unless stuck
double walk(const B&b,const R&r,int runs){int s=r.sol.front(),g=r.sol.back();vector<array<int,2>>o;double tot=0;for(int k=0;k<runs;k++){int u=s,pr=-1;long n=0;while(u!=g&&n<200000){nb(b,u,o,false);vector<int>c;for(auto&v:o)if(v[0]!=pr)c.push_back(v[0]);int v=c.empty()?pr:c[rng()%c.size()];pr=u;u=v;n++;}tot+=n;}return tot/runs;}
void show(const B&b){for(int y=N-1;y>=0;y--){string l;for(int x=0;x<N;x++){int p=px(x,y);char c=b.slot[p]?'+':(b.F[0][p]&&b.F[1][p])?'#':b.F[1][p]?'f':b.F[0][p]?'b':'.';if(p==b.s)c='S';if(p==b.e)c='E';l+=c;l+=' ';}printf("   %s\n",l.c_str());}printf("   start arm %c %s, keyhole arm %c\n","NESW"[b.sd],b.sz?"pushed in":"pulled out","NESW"[b.ed]);}
B rnd(){B b;b.slot.assign(N*N,0);vector<array<int,3>>e;for(int y=0;y<M;y++)for(int x=0;x<M;x++){if(x+1<M)e.push_back({x,y,0});if(y+1<M)e.push_back({x,y,1});}shuffle(e.begin(),e.end(),rng);vector<int>p(M*M);iota(p.begin(),p.end(),0);function<int(int)>f=[&](int a){return p[a]==a?a:p[a]=f(p[a]);};for(auto&q:e){int a=q[1]*M+q[0],c=q[2]?a+M:a+1;if(f(a)!=f(c)){p[f(a)]=f(c);int X=2*q[0]+1,Y=2*q[1]+1;b.slot[px(X,Y)]=1;if(q[2]){b.slot[px(X,Y+1)]=b.slot[px(X,Y+2)]=1;}else b.slot[px(X+1,Y)]=b.slot[px(X+2,Y)]=1;}}
  for(int z=0;z<2;z++){b.F[z].resize(N*N);for(auto&c:b.F[z])c=rng()%100<50;}b.s=px(2*(rng()%M)+1,2*(rng()%M)+1);b.sd=rng()%4;b.sz=rng()%2;b.e=px(2*(rng()%M)+1,2*(rng()%M)+1);b.ed=rng()%4;return b;}
void fix(B&b){for(int p=0;p<N*N;p++)if(b.slot[p])b.F[0][p]=b.F[1][p]=0;int ex=b.e%N+DX[b.ed],ey=b.e/N+DY[b.ed];if(ex>=0&&ey>=0&&ex<N&&ey<N)b.F[0][px(ex,ey)]=b.F[1][px(ex,ey)]=0;}
#ifndef LIB
int main(int c,char**v){M=atoi(v[1]);N=2*M+1;double secs=atof(v[2]);rng.seed(atoi(v[3]));auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  B best=rnd(),gb=best;fix(best);double bs=-1,gs=-1,last=0;long ev=0;map<int,int>hist;
  while(el()<secs){B q=best;int m=1+rng()%3;while(m--){int k=rng()%20;if(k<16){int z=rng()%2;q.F[z][rng()%(N*N)]^=1;}else if(k<17){B t=rnd();q.slot=t.slot;}else if(k<18){q.s=px(2*(rng()%M)+1,2*(rng()%M)+1);q.sd=rng()%4;q.sz=rng()%2;}else{q.e=px(2*(rng()%M)+1,2*(rng()%M)+1);q.ed=rng()%4;}}fix(q);R r=solve(q,false);ev++;if(r.d<0)continue;if(r.d>=bs){if(r.d>bs)last=el();bs=r.d;best=q;if(bs>gs){gs=bs;gb=q;}}if(el()-last>1.5){best=rnd();fix(best);bs=-1;last=el();}}
  R r=solve(gb,true);printf("C-key %dx%d stops (%d mm plate): evals %ld, shortest %d moves = %d glides + %d turns + %d push/pulls; fewest push/pulls possible %d; reachable %d; mean ways on %.2f; returns to a spot already visited %d; forced states on the way %d; aimless player %.0f unit moves\n",M,M,N*8,ev,r.d,r.glide,r.turn,r.tog,r.minT,r.reach,r.deg,r.revis,forced(gb,r),walk(gb,r,200));printf("   %s\n",r.path.c_str());show(gb);
  // what the two faces are worth: strip one face
  {B t=gb;fill(t.F[1].begin(),t.F[1].end(),0);R a=solve(t,false);t=gb;fill(t.F[0].begin(),t.F[0].end(),0);R d=solve(t,false);B u=gb;u.F[1].assign(N*N,1);fix(u);for(int p=0;p<N*N;p++)if(!gb.slot[p])u.F[1][p]=1;R f=solve(u,false);u=gb;for(int p=0;p<N*N;p++)if(!gb.slot[p])u.F[0][p]=1;fix(u);R h=solve(u,false);printf("   front face smooth: %d moves; back face smooth: %d; front face solid (never push in): %d; back face solid (never pull out): %d\n",a.d,d.d,f.d,h.d);}}
#endif
