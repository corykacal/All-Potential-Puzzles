// Somersault. Searches pit depths and shut lanes. Run: somersault_search 3 3 1 1 2 1 10  (width, height, 1 or 2 special legs, shut lanes allowed, seconds, seed, rolls)
// SOMERSAULT, which boards give real choices? Reduced states. mode 1: one short leg (state = cell x 6). mode 2: short leg + mid leg at right angles (cell x 24).
// pads: '.' deep (any), 'm' medium (mid or short), 'r' shallow (short only). Measures: farthest distance D, choices per position, blind play (random, never straight back) rolls to get out.
// usage ./jack5 W H mode walls seconds seed minD
#include <cstdio>
#include <cstdlib>
#include <array>
#include <vector>
#include <map>
#include <set>
#include <random>
#include <algorithm>
#include <ctime>
#include <string>
using namespace std;typedef array<int,6> O6;vector<O6> ors;map<O6,int> oid;int rollT[24][4];
O6 roll(const O6&o,int d){O6 r=o;int op=(d+2)%4;r[5]=o[d];r[d]=o[4];r[4]=o[op];r[op]=o[5];return r;}
int main(int c,char**a){int W=atoi(a[1]),H=atoi(a[2]),mode=atoi(a[3]),walls=atoi(a[4]);double T=atof(a[5]);int seed=atoi(a[6]);int minD=atoi(a[7]);int N=W*H;
  ors.push_back({0,1,2,3,4,5});oid[ors[0]]=0;for(size_t i=0;i<ors.size();i++)for(int d=0;d<4;d++){O6 r=roll(ors[i],d);if(!oid.count(r)){oid[r]=ors.size();ors.push_back(r);}rollT[i][d]=oid[r];}
  // merge orientations that look alike
  map<array<int,6>,int> cls;vector<int> cl(24);vector<array<int,6>> look;vector<int> rep;for(int i=0;i<24;i++){array<int,6> k;for(int j=0;j<6;j++)k[j]=ors[i][j]==0?2:(mode==2&&ors[i][j]==1)?1:0;if(!cls.count(k)){cls[k]=look.size();look.push_back(k);rep.push_back(i);}cl[i]=cls[k];}int K=look.size();vector<array<int,4>> rl(K);for(int k=0;k<K;k++)for(int d=0;d<4;d++)rl[k][d]=cl[rollT[rep[k]][d]];
  int dx[4]={1,0,-1,0},dy[4]={0,1,0,-1};mt19937 g(seed);struct B{string c;vector<char> h,v;int e;};auto fits=[&](char k,int l){return k=='.'||(k=='m'&&l>=1)||(k=='r'&&l==2);};
  auto nb=[&](const B&b,int z,auto f){int cell=z/K,k=z%K,x=cell%W,y=cell/W;for(int d=0;d<4;d++){int X=x+dx[d],Y=y+dy[d];if(X<0||Y<0||X>=W||Y>=H)continue;bool open=d==0?b.h[y*W+x]:d==2?b.h[y*W+X]:d==1?b.v[y*W+x]:b.v[Y*W+x];if(!open)continue;int n=Y*W+X,q=rl[k][d];if(fits(b.c[n],look[q][5]))f(n*K+q);}};
  struct O{int D=-1,start=-1,pos=0,forks=0,rev=0,away=0;double deg=0,mean=0;vector<int> path;};
  auto ev=[&](const B&b,bool full){O o;vector<int> ds(N*K,-1),pv(N*K,-1),q;for(int k=0;k<K;k++)if(look[k][5]==2){ds[b.e*K+k]=0;q.push_back(b.e*K+k);}double dg=0;for(size_t i=0;i<q.size();i++)nb(b,q[i],[&](int v){dg++;if(ds[v]<0){ds[v]=ds[q[i]]+1;pv[v]=q[i];q.push_back(v);}});o.pos=q.size();o.deg=dg/q.size();for(int z:q)o.mean+=ds[z];o.mean/=q.size();o.start=q.back();o.D=ds[q.back()];if(full){map<int,int> vis;for(int z=o.start;z>=0;z=pv[z]){o.path.push_back(z);vis[z/K]++;int m=0;nb(b,z,[&](int){m++;});if(m>2)o.forks++;if(pv[z]>=0){auto md=[&](int s){int x=s/K%W-b.e%W,y=s/K/W-b.e/W;return abs(x)+abs(y);};if(md(pv[z])>md(z))o.away++;}}for(auto&p:vis)o.rev+=p.second-1;}return o;};
  auto sc=[&](const O&o){return min(o.D,minD)*3.0+40.0*(o.deg-2.0)+0.05*o.D;};clock_t t0=clock();double best=-1e9;B bb;
  while((double)(clock()-t0)/CLOCKS_PER_SEC<T){B b;b.c.assign(N,'.');b.h.assign(N,1);b.v.assign(N,1);for(char&x:b.c){int r=g()%10;x=r<6?'.':(r<8&&mode==2)?'m':'r';}b.e=g()%W;b.c[b.e]='r';double s=sc(ev(b,false));int st=0;while(st<900){B n=b;int k=1+g()%3;while(k--){int r=g()%(walls?4:2),i=g()%N;if(r==0){const char*t=mode==2?"..mr":"..rr";n.c[i]=t[g()%4];}else if(r==1&&g()%4==0)n.e=g()%W;else if(r==2)n.h[i]^=1;else if(r==3)n.v[i]^=1;}n.c[n.e]='r';double v=sc(ev(n,false));if(v>=s){if(v>s)st=0;else st++;b=n;s=v;}else st++;}if(s>best){best=s;bb=b;}}
  O o=ev(bb,true);// blind play from the farthest position, never straight back
  double tot=0;vector<long> v;for(int r=0;r<2000;r++){int z=o.start,p=-1;long k=0;while(!(z/K==bb.e&&look[z%K][5]==2)&&k<100000){vector<int> m;nb(bb,z,[&](int w){m.push_back(w);});vector<int> m2;for(int w:m)if(w!=p)m2.push_back(w);if(m2.empty())m2=m;p=z;z=m2[g()%m2.size()];k++;}v.push_back(k);tot+=k;}sort(v.begin(),v.end());
  printf("%dx%d %s%s: positions %d, farthest %d, mean %.1f, choices per position %.2f, forks on the route %d, rolls that move away from the door %d, cells revisited %d; blind play needs %.0f rolls on average (median %ld)\n",W,H,mode==2?"short+mid":"short only",walls?", some lanes shut":", all lanes open",o.pos,o.D,o.mean,o.deg,o.forks,o.away,o.rev,tot/2000,v[1000]);
  for(int y=H-1;y>=0;y--){printf("   ");for(int x=0;x<W;x++){int i=y*W+x;printf("%c%s%s",bb.c[i],i==bb.e?"D":i==o.start/K?"s":" ",x<W-1?(bb.h[i]?"-":" "):"");}printf("\n");if(y&&walls){printf("   ");for(int x=0;x<W;x++)printf("%s  ",bb.v[(y-1)*W+x]?"|":" ");printf("\n");}}
  const char*nm="ENWSUD";printf("   route (cell, short leg%s):",mode==2?", mid leg":"");for(int z:o.path){int s=0,m=0;for(int j=0;j<6;j++){if(look[z%K][j]==2)s=j;if(look[z%K][j]==1)m=j;}printf(" %d%c",z/K,nm[s]);if(mode==2)printf("%c",nm[m]);}printf("\n");
}
