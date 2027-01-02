// class-based search. Angles in cells of 360/N deg. lane i centred at i*N/C with width W cells.
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8; typedef unsigned u32;
int N=120,C=5,K=2,P=2,W=6; mt19937 rng;
struct Ring{ int m; vector<int> len; vector<array<u8,4>> cls; vector<u8> cov; /*union*/ vector<vector<array<int,3>>> adj; /* arc*2+dir, lane crossing(-1 none), to */ };
map<vector<int>,Ring> cache;
// enumerate classes by DFS over fine placements using order arcs 0..m-1 cyclic order fixed
Ring& ringOf(vector<int> len){ auto it=cache.find(len); if(it!=cache.end())return it->second; Ring R; R.m=len.size();R.len=len; int m=R.m; int g=2; int n=N/g; // coarse step g cells
  auto mask=[&](int a,int s){int r=0;for(int i=0;i<C;i++){int c=i*N/C; int lo=c-W/2; // lane interval [lo,lo+W)
      int d=((lo-s)%N+N)%N; if(d<len[a]||((s-lo)%N+N)%N<W) r|=1<<i;}return r;};
  map<array<u8,4>,int> id; vector<int> s(m); map<array<u8,4>,set<array<int,3>>> ad; 
  function<void(int)> rec=[&](int a){ if(a==m){ // cyclic order check
        array<u8,4> c{}; for(int i=0;i<m;i++)c[i]=mask(i,s[i]); if(!id.count(c)){id[c]=R.cls.size();R.cls.push_back(c);int u=0;for(int i=0;i<m;i++)u|=c[i];R.cov.push_back(u);}
        for(int i=0;i<m;i++)for(int d=0;d<2;d++){int t=(s[i]+(d?g:-g)+N)%N; bool ok=true; if(m>1)for(int j=0;j<m&&ok;j++)if(j!=i){int dd=((s[j]-t)%N+N)%N; if(dd<len[i]||N-dd<len[j])ok=false;} if(!ok)continue; array<u8,4>c2=c;c2[i]=mask(i,t); if(c2!=c){ad[c].insert({i*2+d,c[i]^c2[i],0});}}
        return;}
     for(int x=0;x<N;x+=g){ bool ok=true; for(int j=0;j<a&&ok;j++){int dd=((s[j]-x)%N+N)%N; if(dd<len[a]||N-dd<len[j]||dd==0)ok=false;} if(!ok)continue; if(a>=2){ // keep cyclic order
           int d1=((s[a-1]-s[0])%N+N)%N,d2=((x-s[0])%N+N)%N; if(d2<d1)continue;} s[a]=x; rec(a+1);} };
  rec(0); R.adj.resize(R.cls.size()); for(auto&kv:ad){int a=id[kv.first]; for(auto&e:kv.second){array<u8,4>c=kv.first; int i=e[0]/2; c[i]^=e[1]; R.adj[a].push_back({e[0],e[1],id[c]});}}
  return cache[len]=R; }
struct D{ int bits[8]; vector<vector<int>> len; };
static vector<u8> dist; static vector<u32> q;
struct Ev{int best;u32 st;long states;int goals;};
Ev eval(const D&d){ int S=P+1; Ring*R[3]; long nr[3]={1,1,1}; for(int k=0;k<K;k++){R[k]=&ringOf(d.len[k]);nr[k]=R[k]->cls.size();} int M=1;for(int i=0;i<C;i++)M*=S; long T=nr[0]*nr[1]*nr[2];
  vector<array<u8,3>> sol(M); vector<array<u8,8>> pos(M); for(int x=0;x<M;x++){int y=x;array<u8,3>s{};for(int i=0;i<C;i++){int p=y%S;y/=S;pos[x][i]=p;for(int k=0;k<K;k++)if(d.bits[i]>>(k+p)&1)s[k]|=1<<i;}sol[x]=s;}
  vector<int>pw(C);{int m=1;for(int i=0;i<C;i++){pw[i]=m;m*=S;}}
  dist.assign(T*M,255);q.clear();Ev e{-1,0,0,0};
  for(long t=0;t<T;t++){long y=t;bool ok=true;for(int k=0;k<K;k++){int c=y%nr[k];y/=nr[k];if(R[k]->cov[c]&sol[M-1][k])ok=false;}if(ok){dist[t*M+M-1]=0;q.push_back(t*M+M-1);e.goals++;}}
  for(size_t h=0;h<q.size();h++){u32 x=q[h];int dd=dist[x];int w=x%M;long t=x/M;int c[3];long mul[3];{long y=t,m=1;for(int k=0;k<K;k++){c[k]=y%nr[k];y/=nr[k];mul[k]=m;m*=nr[k];}}
    if(w==0&&dd>e.best){e.best=dd;e.st=x;} if(dd>=250)break;
    for(int i=0;i<C;i++)for(int dir=-1;dir<=1;dir+=2){int ww=w,p=pos[w][i];while(1){p+=dir;if(p<0||p>P)break;ww+=dir*pw[i];bool ok=true;for(int k=0;k<K;k++)if(R[k]->cov[c[k]]&sol[ww][k]){ok=false;break;}if(!ok)break;long z=t*M+ww;if(dist[z]==255){dist[z]=dd+1;q.push_back(z);}}}
    for(int k=0;k<K;k++){ for(auto&e0:R[k]->adj[c[k]]){int lab=e0[0];int cur=c[k];int lane=e0[1],to=e0[2];int guard=0; while(1){ if(lane&sol[w][k])break; long z=(t+(to-c[k])*mul[k])*M+w; if(dist[z]==255){dist[z]=dd+1;q.push_back(z);} cur=to; if(cur==c[k]||++guard>20)break; bool f=false; for(auto&e1:R[k]->adj[cur])if(e1[0]==lab){lane=e1[1];to=e1[2];f=true;break;} if(!f)break; } } } }
  e.states=q.size();return e;}
string show(const D&d,Ev e){string r=to_string(e.best)+" states "+to_string(e.states)+" goals "+to_string(e.goals)+" bits";int solid=0;for(int i=0;i<C;i++){r+=" ";for(int b=0;b<K+P;b++){r+=char('0'+(d.bits[i]>>b&1));solid+=d.bits[i]>>b&1;}}r+=" arcs";for(auto&v:d.len){r+=" [";for(int l:v)r+=to_string(l)+" ";r+="]";}
  int M=1;for(int i=0;i<C;i++)M*=P+1;long t=e.st/M;r+=" start";for(int k=0;k<K;k++){Ring&R=ringOf(d.len[k]);auto&c=R.cls[t%R.cls.size()];t/=R.cls.size();r+=" (";for(int j=0;j<R.m;j++){for(int i=0;i<C;i++)r+=char('0'+(c[j]>>i&1));r+=" ";}r+=")";}return r;}
int main(int c,char**v){ // C K P W secs seed per...
  C=atoi(v[1]);K=atoi(v[2]);P=atoi(v[3]);W=atoi(v[4]);double secs=atof(v[5]);rng.seed(atoi(v[6]));vector<int>per;for(int i=7;i<c;i++)per.push_back(atoi(v[i]));
  auto rnd=[&](int n){return(int)(rng()%n);};auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  int U=N/C; // lane period; lengths chosen mid-class
  vector<int> L; for(int l=10;l<N*3/4;l+=4)L.push_back(l); 
  auto ok=[&](const D&d){for(auto&x:d.len){int s=0;for(int l:x)s+=l;if(s>N-8)return false;}return true;};
  long ev=0;set<string>seen;
  while(el()<secs){D d;do{d.len.assign(K,{});for(int k=0;k<K;k++)for(int j=0;j<per[k];j++)d.len[k].push_back(L[rnd(L.size())]);}while(!ok(d));for(int i=0;i<C;i++)d.bits[i]=rnd(1<<(K+P));
    Ev e=eval(d);ev++;int stuck=0;while(el()<secs&&stuck<150){D f=d;int m=rnd(3);if(m<2)f.bits[rnd(C)]^=1<<rnd(K+P);else{int k=rnd(K);f.len[k][rnd(per[k])]=L[rnd(L.size())];}if(rnd(3)==0)f.bits[rnd(C)]=rnd(1<<(K+P));if(!ok(f))continue;Ev g=eval(f);ev++;if(g.best>=e.best){if(g.best>e.best)stuck=0;else stuck++;d=f;e=g;}else stuck++;}
    string r=show(d,e);if(e.best>=10&&seen.insert(r).second)puts(r.c_str()),fflush(stdout);}printf("0 evals %ld\n",ev);}
