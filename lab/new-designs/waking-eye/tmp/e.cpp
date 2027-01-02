// three stops. lid pattern = two mazes (upper, lower), each 10 bits: A bits a*2+b (a=0,1 inner step; b=0,1 outer column), B bits 4+a*2+b (row a 0..2, outer step b 0..1)
#include <bits/stdc++.h>
using namespace std; typedef mt19937 RNG;
typedef unsigned U;
inline bool Aop(U m,int a,int b){return b==2||((m>>(a*2+b))&1);} inline bool Bop(U m,int a,int b){return (m>>(4+a*2+b))&1;}
bool joined(U m){ // every wall corner hangs on the rest of the lid. nodes Q(i,j) i,j in 0,1 ; root
  int p[5]={0,1,2,3,4}; function<int(int)> f=[&](int x){return p[x]==x?x:p[x]=f(p[x]);}; auto un=[&](int a,int b){p[f(a)]=f(b);};
  auto q=[](int i,int j){return i*2+j;};
  for(int i=0;i<2;i++){ if(!Aop(m,i,0))un(q(i,0),4); if(!Aop(m,i,1))un(q(i,0),q(i,1)); }
  for(int j=0;j<2;j++){ if(!Bop(m,0,j)&&j==0)un(q(0,j),4); if(!Bop(m,1,j))un(q(0,j),q(1,j)); if(!Bop(m,2,j))un(q(1,j),4);} 
  for(int k=0;k<4;k++)if(f(k)!=f(4))return false; return true;}
struct Ev{int push,steps,reach,dec,far,wrong,maxw;double branch;};
int nx[81][8]; 
// state u,d,l,r ; mazes m[0]=UL m[1]=DL (left lid) m[2]=UR m[3]=DR
void build(const U*m){ for(int x=0;x<81;x++){int s[4]={x/27,x/9%3,x/3%3,x%3}; static const int w[4]={27,9,3,1};
  for(int k=0;k<4;k++)for(int d=0;d<2;d++){int lo=d?s[k]:s[k]-1; bool ok=lo>=0&&lo<2; if(ok){ if(k==0)ok=Aop(m[0],lo,s[2])&&Aop(m[2],lo,s[3]); if(k==1)ok=Aop(m[1],lo,s[2])&&Aop(m[3],lo,s[3]); if(k==2)ok=Bop(m[0],s[0],lo)&&Bop(m[1],s[1],lo); if(k==3)ok=Bop(m[2],s[0],lo)&&Bop(m[3],s[1],lo);} nx[x][k*2+d]=ok?x+(d?w[k]:-w[k]):-1; } } }
int bfs(int st,int*D,bool push){ fill(D,D+81,-1); int q[81],n=1; q[0]=st; D[st]=0; for(int i=0;i<n;i++){int x=q[i]; for(int e=0;e<8;e++){int y=nx[x][e]; while(y>=0){ if(D[y]<0){D[y]=D[x]+1;q[n++]=y;} if(!push)break; y=nx[y][e];} } } return n;}
Ev eval(const U*m){ build(m); Ev r; int a[81],b[81],c[81]; r.reach=bfs(0,a,false); r.steps=a[80]; if(r.steps<0){r.push=-1;return r;} bfs(0,b,true); r.push=b[80]; bfs(80,c,true); r.far=0; int E=0; for(int x=0;x<81;x++)if(a[x]>=0){r.far=max(r.far,c[x]); for(int e=0;e<8;e++)E+=nx[x][e]>=0;} r.branch=E/(double)r.reach;
  // push path: at each stop count lids that could move other than the one just moved and are not on a shortest route
  r.dec=0; int x=0,last=-1; while(x!=80){ set<int> L; int good=-1,ge=-1; int w=0; for(int e=0;e<8;e++){int y=nx[x][e]; bool g=false,any=false; while(y>=0){any=true; if(c[y]==c[x]-1){g=true; if(good<0){good=y;ge=e;}} y=nx[y][e];} if(any&&!g&&e/2!=last)w++; } if(w)r.dec++; last=ge/2; x=good;} return r;}
double greedy(const U*m,RNG&g,int tries){ build(m); int win=0; for(int t=0;t<tries;t++){int x=0,last=-1; for(int n=0;n<60&&x!=80;n++){ int o[16],k=0; for(int e=1;e<8;e+=2){int y=nx[x][e],z=-1; while(y>=0){z=y;y=nx[y][e];} if(z>=0)o[k++]=z;} if(!k){ for(int e=0;e<8;e+=2){int y=nx[x][e]; while(y>=0){o[k++]=y;y=nx[y][e];}} } if(!k)break; x=o[g()%k];} win+=x==80;} return 100.*win/tries; }
double careless(const U*m,int cap,RNG&g,int tries){ build(m); vector<int> v; for(int t=0;t<tries;t++){int x=0,p=-1,n=0; while(x!=80&&n<cap){int o[8],k=0; for(int e=0;e<8;e++)if(nx[x][e]>=0&&nx[x][e]!=p)o[k++]=nx[x][e]; int y=k?o[g()%k]:p; p=x;x=y;n++;} v.push_back(n);} sort(v.begin(),v.end()); return v[v.size()/2]; }
U prune(const U*m,U*o){ // keep only slots a reachable move uses
  build(m); int D[81]; bfs(0,D,false); for(int i=0;i<4;i++)o[i]=0; for(int x=0;x<81;x++)if(D[x]>=0){int s[4]={x/27,x/9%3,x/3%3,x%3}; for(int k=0;k<4;k++){ if(nx[x][k*2+1]<0)continue; int lo=s[k]; if(k<2){ if(s[2]<2)o[k]|=1u<<(lo*2+s[2]); if(s[3]<2)o[2+k]|=1u<<(lo*2+s[3]); } else {int j=(k-2)*2; o[j]|=1u<<(4+s[0]*2+lo); o[j+1]|=1u<<(4+s[1]*2+lo);} } } return 0;}
#ifndef LIB
int main(int c,char**v){ int secs=atoi(v[1]),seed=atoi(v[2]); double wd=atof(v[3]),wo=atof(v[4]); int cappush=atoi(v[5]); RNG g(seed); vector<U> good; for(U m=0;m<1024;m++)if(joined(m))good.push_back(m); fprintf(stderr,"joined mazes %zu\n",good.size());
  auto t0=chrono::steady_clock::now(); map<array<U,4>,double> seen; 
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){ U p[4]; for(auto&x:p)x=good[g()%good.size()]; double cur=-1e9; 
    for(int i=0;i<6000;i++){double T=3*pow(.03,i/6000.); U q[4]; copy(p,p+4,q); int n=1+g()%2; bool ok=true; while(n--)q[g()%4]^=1u<<(g()%10); for(int k=0;k<4;k++)ok&=joined(q[k]); if(!ok)continue; Ev r=eval(q); double s; if(r.push<0)s=-1e9; else { int o=0; for(int k=0;k<4;k++)o+=__builtin_popcount(q[k]); s=min(r.push,cappush)+wd*r.dec-wo*o; }
      if(s>=cur||exp((s-cur)/T)*4294967296.0>g()){copy(q,q+4,p);cur=s;} if(r.push>0){ U o[4]; if(s>12&&i>3000){prune(q,o); array<U,4> k={o[0],o[1],o[2],o[3]}; seen[k]=s;} } } }
  vector<pair<double,array<U,4>>> R; for(auto&k:seen)R.push_back({k.second,k.first}); sort(R.rbegin(),R.rend()); fprintf(stderr,"%zu\n",R.size());
  for(size_t i=0;i<R.size()&&i<14;i++){auto&m=R[i].second; Ev r=eval(m.data()); int o=0; for(int k=0;k<4;k++)o+=__builtin_popcount(m[k]); bool J=true; for(int k=0;k<4;k++)J&=joined(m[k]); printf("%.1f push %d steps %d reach %d dec %d far %d branch %.2f open %d careless %.0f joined %d greedy60 %.0f%% | %03x %03x %03x %03x\n",R[i].first,r.push,r.steps,r.reach,r.dec,r.far,r.branch,o,careless(m.data(),20000,g,300),J,greedy(m.data(),g,400),m[0],m[1],m[2],m[3]); } }
#endif
