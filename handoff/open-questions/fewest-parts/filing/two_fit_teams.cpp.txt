// two-team machine: exhaustive check. args: hx hy dirs(comma) dens seed runs
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long u;
int hx,hy,n,S,W,N[16];vector<int>D; vector<char> A; // A[a | b<<hx]
int team(int j){return j>=hx;} int loc(int j){return team(j)?j-hx:j;} int hh(int t){return t?hy:hx;}
int sw(int h,int j,int b){ if(((b>>j)^(b>>(h-1)))&1){b^=1<<j; if(j!=h-1)b^=1<<(h-1);} return b;}
int B; // block length = |D| * W ; W = 3n+3*max
struct Lb{int a,i,z,e;}; // z=0 hop zone with mode e ; z=1 edge zone with mode e; i = direction
Lb lab(int j,int p){int b=p/B,o=p%B; Lb l; l.a=sw(hh(team(j)),loc(j),b); l.i=D[o/W]; int r=o%W; l.z=r>=3*n; l.e=l.z?r-3*n:r; return l;}
bool nearm(const Lb&p,const Lb&q){ if(p.z==0&&q.z==0)return abs(p.e-q.e)<=1; if(p.z&&q.z)return p.i==q.i&&abs(p.e-q.e)<=1; const Lb&x=p.z?q:p,&y=p.z?p:q; return x.i==y.i&&x.e==3*n-1&&y.e==0;}
bool all(int a,int b){return A[a|(b<<hx)];}
bool same(int j,int p,int k,int q){Lb x=lab(j,p),y=lab(k,q); if(!nearm(x,y))return 0;
 if(team(j)==team(k)){ if(x.a==y.a)return 1; return x.z&&y.z&&team(x.i)==team(j)&&(x.a^y.a)==(1<<loc(x.i)); }
 int a=team(j)?y.a:x.a,b=team(j)?x.a:y.a; if(!all(a,b))return 0; if(x.z||y.z){int i=x.z?x.i:y.i; if(team(i))b^=1<<loc(i);else a^=1<<loc(i); if(!all(a,b))return 0;} return 1;}
bool fr(int j,int p,int k,int q){Lb x=lab(j,p); if(x.e%3!=1)return 0; int c=x.e/3; if(!x.z){ if(c!=k)return 0; if(team(j)!=team(k))return 1; return lab(k,q).a==x.a;}
 if(c>=hh(team(x.i)))return 0; if(team(x.i))c+=hx; if(c!=k)return 0; if(team(j)!=team(k))return 1; int h=hh(team(k)); int s=sw(h,loc(k),x.a),t=sw(h,loc(k),x.a^(1<<loc(x.i))); if(s>t)swap(s,t); return s<=q/B&&q/B<=t;}
bool ok(int j,int p,int k,int q){return same(j,p,k,q)||fr(j,p,k,q)||fr(k,q,j,p);}
int main(int c,char**v){hx=atoi(v[1]);hy=atoi(v[2]);n=hx+hy;{stringstream s(v[3]);string x;while(getline(s,x,','))D.push_back(stoi(x));}double dens=atof(v[4]);mt19937 g(atoi(v[5]));int runs=atoi(v[6]);
 W=3*n+3*max(hx,hy);B=W*D.size();int M=0;for(int j=0;j<n;j++){N[j]=B<<hh(team(j));M=max(M,N[j]);}
 int bw=0;while((1<<bw)<M)bw++; if(bw*n>64){puts("too wide");return 1;}
 for(int r=0;r<runs;r++){A.assign(1<<n,0);string SS;for(int s=0;s<1<<n;s++){A[s]=(g()%100000)<dens*100000;SS+=A[s]?'1':'0';} if(c>7){A.assign(1<<n,0);stringstream s(v[7]);string x;while(getline(s,x,','))A[stoi(x)]=1;SS=v[7];}
  typedef vector<u> V;int Wd=(M+63)/64;vector<vector<vector<V>>>t(n,vector<vector<V>>(n));
  for(int j=0;j<n;j++)for(int k=j+1;k<n;k++){t[j][k].assign(N[j],V(Wd));for(int p=0;p<N[j];p++)for(int q=0;q<N[k];q++)if(ok(j,p,k,q))t[j][k][p][q/64]|=1ull<<(q%64);}
  vector<u> P;bool over=0;
  function<void(int,u,vector<V>&)> go=[&](int d,u key,vector<V>&l){ if(over)return; if(d==n){P.push_back(key);if(P.size()>150000000)over=1;return;}
   for(int w=0;w<Wd;w++)for(u x=l[d][w];x;x&=x-1){int a=w*64+__builtin_ctzll(x);auto l2=l;bool g=1;for(int e=d+1;e<n&&g;e++){bool any=0;for(int y=0;y<Wd;y++){l2[e][y]&=t[d][e][a][y];any|=l2[e][y]!=0;}g=any;}if(g)go(d+1,key<<bw|a,l2);}};
  vector<V> l(n,V(Wd,0));for(int j=0;j<n;j++)for(int p=0;p<N[j];p++)l[j][p/64]|=1ull<<(p%64);
  go(0,0,l);if(over){puts("over");continue;}
  vector<int>up(P.size());iota(up.begin(),up.end(),0);function<int(int)>rt=[&](int x){while(up[x]!=x)x=up[x]=up[up[x]];return x;};
  auto pos=[&](u p,int j){return (int)(p>>(bw*(n-1-j))&((1ull<<bw)-1));};
  auto rd=[&](u p){int s=0;for(int j=0;j<n;j++)if(pos(p,j)>=N[j]/2)s|=1<<j;return s;};
  ll pieces=P.size();set<pair<int,int>>ch;set<int>seen;bool bad=0;
  for(size_t x=0;x<P.size();x++){int s=rd(P[x]);seen.insert(s);if(!A[s])bad=1;for(int j=0;j<n;j++){if(pos(P[x],j)+1<N[j]){u w=P[x]+(1ull<<(bw*(n-1-j)));auto it=lower_bound(P.begin(),P.end(),w);if(it!=P.end()&&*it==w){int y=it-P.begin();int z=rd(*it);if(z==s){int a=rt(x),b=rt(y);if(a!=b)up[a]=b,pieces--;}else ch.insert({s,z});}}}}
  if(getenv("DBG")){map<int,int>cnt;for(size_t x=0;x<P.size();x++)cnt[rt(x)]++;int sh=0;for(auto&kv:cnt)if(kv.second<P.size()/20&&sh++<atoi(getenv("DBG"))){printf("size %d:",kv.second);int q=0;for(size_t x=0;x<P.size()&&q<3;x++)if(rt(x)==kv.first){q++;printf(" [");for(int j=0;j<n;j++){Lb l=lab(j,pos(P[x],j));printf("%d:%c%d.%d ",l.a,l.z?'E':'Z',l.i,l.e);}printf("]");}puts("");}}
  int al=0,ed=0;for(int s=0;s<1<<n;s++)if(A[s]){al++;for(int i:D)if(!(s>>i&1)&&A[s|1<<i])ed++;}
  printf("%s poses %zu settings %d seen %zu pieces %lld edges(D) %d ch %zu bad %d %s\n",SS.c_str(),P.size(),al,seen.size(),pieces,ed,ch.size(),bad,bad||pieces!=al||(int)seen.size()!=al||(int)ch.size()!=ed?"FAIL":"ok");fflush(stdout);}
}
