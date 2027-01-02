// four legs, one shared height. Each leg: columns 0..C-1 by rows 0..L, a tree of slots, plus lane column C rows 0..E joined at row 0 (or J).
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; mt19937 R;
const int N=4; int C=4,L=3,E=5,MAXE=9;
struct Leg{ bool v[6][6]; bool s[6][6]; int start; }; // v[c][l]: (c,l)-(c,l+1); s[c][l]: (c,l)-(c+1,l)
int rnd(int n){return R()%n;}
int find(int*p,int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;}
bool okLeg(const Leg&g){ // maze edges must be a tree containing (C-1,0), start reachable
  int p[36];iota(p,p+36,0);int id[6][6];for(int c=0;c<6;c++)for(int l=0;l<6;l++)id[c][l]=c*6+l;
  int e=0;bool used[36]={0};
  for(int c=0;c<C;c++)for(int l=0;l<L;l++)if(g.v[c][l]){int a=find(p,id[c][l]),b=find(p,id[c][l+1]);if(a==b)return 0;p[a]=b;e++;used[id[c][l]]=used[id[c][l+1]]=1;}
  for(int c=0;c+1<C;c++)for(int l=0;l<=L;l++)if(g.s[c][l]){int a=find(p,id[c][l]),b=find(p,id[c+1][l]);if(a==b)return 0;p[a]=b;e++;used[id[c][l]]=used[id[c+1][l]]=1;}
  int r=find(p,id[C-1][0]);for(int i=0;i<36;i++)if(used[i]&&find(p,i)!=r)return 0;
  return e<=MAXE && e>0 && used[id[g.start][0]];
}
Leg randLeg(){for(;;){Leg g;memset(&g,0,sizeof g);int e=4+rnd(MAXE-3);// grow
    vector<pair<int,int>> nodes={{C-1,0}};set<pair<int,int>> in={{C-1,0}};
    for(int t=0;t<200&&e;t++){auto[c,l]=nodes[rnd(nodes.size())];int d=rnd(4);int c2=c+(d==0)-(d==1),l2=l+(d==2)-(d==3);if(c2<0||c2>=C||l2<0||l2>L||in.count({c2,l2}))continue;
      if(d==0)g.s[c][l]=1;if(d==1)g.s[c2][l]=1;if(d==2)g.v[c][l]=1;if(d==3)g.v[c][l2]=1;in.insert({c2,l2});nodes.push_back({c2,l2});e--;}
    vector<int> z;for(auto&q:in)if(q.second==0&&q.first<C-1)z.push_back(q.first);if(z.empty())continue;g.start=z[rnd(z.size())];if(okLeg(g))return g;}}
int S; inline int enc(int h,const int*c){int r=h;for(int i=0;i<N;i++)r=r*(C+1)+c[i];return r;}
inline void dec(int s,int&h,int*c){for(int i=N-1;i>=0;i--){c[i]=s%(C+1);s/=C+1;}h=s;}
bool V(const Leg&g,int c,int h){return c==C? h<E : (h<L&&g.v[c][h]);}
bool H(const Leg&g,int c,int h){ // c to c+1
  if(c==C-1)return h==0; return h<=L&&g.s[c][h];}
int dist_[200000];int qq[200000];

// cost = 64 per sweep (any length one way) + 1 per sidestep. bucket queue. returns sweeps and sidesteps of the cheapest win
int SW,SD,SEP=0;
bool hit(const int*c,int mask){return SEP&&(((mask&5)==5&&c[0]+c[2]<SEP)||((mask&10)==10&&c[1]+c[3]<SEP));}
int solve(const Leg*g,int&states,int mask=15){
  S=(E+1);for(int i=0;i<N;i++)S*=C+1;static vector<int> D;D.assign(S,1<<29);int c[N];for(int i=0;i<N;i++)c[i]=(mask>>i&1)?g[i].start:C;
  if(hit(c,mask))return -1;priority_queue<pair<int,int>,vector<pair<int,int>>,greater<>> q;int s0=enc(0,c);D[s0]=0;q.push({0,s0});int best=-1;states=0;
  while(!q.empty()){auto[d,s]=q.top();q.pop();if(d>D[s])continue;states++;int h;dec(s,h,c);
    bool all=h==0;for(int i=0;i<N;i++)all&=c[i]==C;if(all&&best<0){best=d+64;}
    auto push=[&](int hh,int w){int t=enc(hh,c);if(D[t]>d+w){D[t]=d+w;q.push({d+w,t});}};
    for(int hh=h;hh<E;){bool k=1;for(int i=0;i<N&&k;i++)k&=V(g[i],c[i],hh);if(!k)break;hh++;push(hh,64);}
    for(int hh=h;hh>0;){bool k=1;for(int i=0;i<N&&k;i++)k&=V(g[i],c[i],hh-1);if(!k)break;hh--;push(hh,64);}
    for(int i=0;i<N;i++){int c0=c[i];while(c[i]<C&&H(g[i],c[i],h)){c[i]++;if(hit(c,mask))break;push(h,1);}c[i]=c0;while(c[i]>0&&H(g[i],c[i]-1,h)){c[i]--;if(hit(c,mask))break;push(h,1);}c[i]=c0;}
  }
  if(best<0)return -1;SW=best/64;SD=best%64;return SW;}
int edges(const Leg&g){int e=0;for(auto&a:g.v)for(bool x:a)e+=x;for(auto&a:g.s)for(bool x:a)e+=x;return e;}
void out(const Leg*g){for(int i=0;i<N;i++){printf("  leg %d start %d V:",i,g[i].start);for(int c=0;c<C;c++)for(int l=0;l<L;l++)if(g[i].v[c][l])printf(" %d,%d",c,l);printf(" S:");for(int c=0;c+1<C;c++)for(int l=0;l<=L;l++)if(g[i].s[c][l])printf(" %d,%d",c,l);puts("");}}
int SYM=0;double WE=.12;void sym(Leg*k,int i){auto cp=[&](int j){int st=k[j].start;k[j]=k[i];k[j].start=st;};if(SYM==1)cp(i^1);if(SYM==2)for(int j=0;j<4;j++)if(j!=i)cp(j);}
int main(int n,char**v){if(n>7)SYM=atoi(v[7]);if(n>8)WE=atof(v[8]);if(n>9)SEP=atoi(v[9]);R.seed(atoi(v[1]));double T=atof(v[2]);C=atoi(v[3]);L=atoi(v[4]);E=atoi(v[5]);MAXE=atoi(v[6]);
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  double gb=-1;Leg G[N];int runs=0;
  while(el()<T){runs++;Leg g[N];for(auto&x:g)x=randLeg();if(SYM){for(int i=0;i<4;i+=(SYM==1?2:4)){sym(g,i);}bool ok=1;for(auto&x:g)ok&=okLeg(x);if(!ok)continue;}int st;auto score=[&](Leg*g){int s=solve(g,st);if(s<0)return -1.0;double e=0;for(int i=0;i<N;i++)e+=edges(g[i]);double k=SW+0.15*SD;int st2;double z=0;for(int m=0;m<4;m++){int a=solve(g,st2,15^(1<<m));z+=min(3,(int)k-a);}return k+0.4*z-WE*e+0.001*min(st,800);};
    double cur=score(g);int stale=0;
    while(stale<1500&&el()<T){Leg k[N];memcpy(k,g,sizeof k);int i=rnd(N);int m=rnd(10);if(m==0)k[i]=randLeg();else if(m==1)k[i].start=rnd(C);else{int q=1+rnd(3);while(q--){if(rnd(2)){auto&b=k[i].v[rnd(C)][rnd(L)];b=!b;}else{auto&b=k[i].s[rnd(C-1)][rnd(L+1)];b=!b;}}}
      if(SYM)sym(k,i);bool ok=1;for(auto&x:k)ok&=okLeg(x);if(!ok){stale++;continue;}double s=score(k);if(s>=cur||(rnd(1000)<exp((s-cur)/0.4)*200)){if(s>cur)stale=0;memcpy(g,k,sizeof g);cur=s;}else stale++;
      if(cur>gb){gb=cur;memcpy(G,g,sizeof G);}}
  }
  int st;int s=solve(G,st);printf("best %d sweeps %d sidesteps, %d states, runs %d, score %.2f\n",s,SD,st,runs,gb);for(int m=0;m<4;m++){int z;printf(" without leg %d: %d;",m,solve(G,z,15^(1<<m)));}printf(" alone:");for(int m=0;m<4;m++){int z;printf(" %d",solve(G,z,1<<m));}puts("");out(G);
}
