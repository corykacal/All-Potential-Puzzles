// Key Bunch. Searches tooth heights for keys on one ring. Run: keybunch_search 3 9 5 4 1 0 0.01  (keys, stops, ring heights, seconds, seed, lean, weight)
// KEYRING: n flat toothed keys on one tight ring. Handles close the left end. Key i at station s lets the ring sit only at heights lo..hi (tooth up = high lo, tooth down = low hi).
// A slide moves one key. Some ring height must suit every key at once, also while the ring straddles two stations of the moving key.
// TILT: the ring may also lean by one station (top bar over s, bottom bar over s-1 or s+1) at the price of one level of slack. Leaning is free of charge, so it can only shorten the count.
#include <bits/stdc++.h>
using namespace std;typedef vector<int> V;int n,L,H;bool TILT=true;double WT=0;int CAP=1000000;mt19937 rng;struct I{V lo,hi;};struct G{vector<I>k;V s;};
struct R{int d=-1,steps=0,rev=0,reach=0;double deg=0;string p;vector<V> seq;};
static const int BIG=1000;
struct Sys{const vector<I>&a;int W,T;Sys(const vector<I>&x):a(x),W(L+2),T(TILT?3:1){}
  int lo(int i,int q)const{return q<1?-BIG:q>L?-BIG:a[i].lo[q-1];}int hi(int i,int q)const{return q<1?BIG:q>L?BIG:a[i].hi[q-1];}
  // t index 0:none 1:+1 2:-1 ; bottom bar over s-tau
  static int tau(int t){return t==0?0:t==1?1:-1;}
  bool legal(const V&x,int t)const{int l=-BIG,h=BIG,u=tau(t);for(int i=0;i<(int)x.size();i++){l=max(l,lo(i,x[i]));h=min(h,hi(i,x[i]-u));}return l<=h-(t?1:0);}
  bool slide(const V&x,int i,int e,int t)const{int l=-BIG,h=BIG,u=tau(t);for(int j=0;j<(int)x.size();j++){l=max(l,lo(j,x[j]));h=min(h,hi(j,x[j]-u));}l=max(l,lo(i,x[i]+e));h=min(h,hi(i,x[i]+e-u));return l<=h-(t?1:0);}
  bool lean(const V&x,int t)const{int l=-BIG,h=BIG,u=tau(t);for(int j=0;j<(int)x.size();j++){l=max(l,lo(j,x[j]));h=min(h,min(hi(j,x[j]),hi(j,x[j]-u)));}return l<=h-1;}};
// goal: key g out at the right end (g=-1 any). Other keys may not leave when g>=0.
R solve(const vector<I>&a,const V&s,int goal,bool verb){R r;Sys S(a);int m=a.size();int W=S.W,N=1;for(int i=0;i<m;i++)N*=W;int NT=N*S.T;static V D,P;D.assign(NT,INT_MAX);P.assign(NT,-1);V x(m);auto enc=[&](const V&y){int e=0;for(int i=0;i<m;i++)e=e*W+y[i];return e;};auto dec=[&](int u,V&y){for(int i=m-1;i>=0;i--){y[i]=u%W;u/=W;}};
  if(!S.legal(s,0))return r;deque<int>q;int s0=enc(s)*S.T;D[s0]=0;q.push_back(s0);int g=-1;V done(NT,0);long ed=0,cnt=0;
  while(!q.empty()){int u=q.front();q.pop_front();if(done[u])continue;done[u]=1;int t=u%S.T;dec(u/S.T,x);bool win=false;for(int i=0;i<m;i++)if(x[i]==W-1&&(goal<0||goal==i))win=true;if(win){g=u;break;}bool other=false;for(int i=0;i<m;i++)if(x[i]==W-1)other=true;if(other)continue;if(t==0)cnt++;
    if(S.T==3){if(t==0){for(int v=1;v<3;v++)if(S.legal(x,v)&&S.lean(x,v)){int w=u-t+v;if(D[w]>D[u]){D[w]=D[u];P[w]=u;q.push_front(w);}}}else if(S.lean(x,t)){int w=u-t;if(D[w]>D[u]){D[w]=D[u];P[w]=u;q.push_front(w);}}}
    for(int i=0;i<m;i++)for(int e=-1;e<=1;e+=2){int keep=x[i];bool first=true;while(true){int y=x[i]+e;if(y<1||y>W-1)break;if(!S.slide(x,i,e,t))break;x[i]=y;if(first&&t==0){ed++;first=false;}int w=enc(x)*S.T+t;if(D[w]>D[u]+1){D[w]=D[u]+1;P[w]=u;q.push_back(w);}if(y==W-1)break;}x[i]=keep;}}
  r.reach=cnt;r.deg=cnt?(double)ed/cnt:0;if(g<0)return r;r.d=D[g];if(verb){V p;for(int v=g;v>=0;v=P[v])p.push_back(v);reverse(p.begin(),p.end());V last(m,0),pr;for(int v:p){V y(m);dec(v/S.T,y);if(!pr.empty())for(int i=0;i<m;i++)if(y[i]!=pr[i]){int e=y[i]-pr[i];r.steps+=abs(e);if(last[i]*e<0)r.rev++;last[i]=e;r.p+=string(1,'A'+i)+(e>0?"+":"")+to_string(e)+" ";}pr=y;r.seq.push_back(y);}}
  return r;}
// component size from the start with no exit allowed, unit-step graph; aimless player who does not undo the last step unless stuck
struct C{int size;double walk;int forced;};
C study(const G&g,int runs){Sys S(g.k);int m=g.k.size();bool T=TILT;TILT=false;auto nb=[&](const V&x){vector<V>o;for(int i=0;i<m;i++)for(int e=-1;e<=1;e+=2){int y=x[i]+e;if(y<1||y>L+1||!S.slide(x,i,e,0))continue;V z=x;z[i]=y;o.push_back(z);}return o;};C c;set<V>seen={g.s};vector<V>q={g.s};for(size_t h=0;h<q.size();h++){for(auto&v:nb(q[h])){bool out=false;for(int z:v)if(z==L+1)out=true;if(!out&&seen.insert(v).second)q.push_back(v);}}c.size=q.size();double tot=0;for(int k=0;k<runs;k++){V u=g.s,pr;long st=0;while(st<300000){auto o=nb(u);vector<V>f;for(auto&v:o)if(v!=pr)f.push_back(v);V v=f.empty()?pr:f[rng()%f.size()];pr=u;u=v;st++;bool out=false;for(int z:u)if(z==L+1)out=true;if(out)break;}tot+=st;}c.walk=runs?tot/runs:0;TILT=T;return c;}
bool fine(const I&a){for(int s=0;s+1<L;s++)if(max(a.lo[s],a.lo[s+1])>min(a.hi[s],a.hi[s+1]))return false;return true;}
I rkey(){I a;a.lo.resize(L);a.hi.resize(L);do{for(int s=0;s<L;s++){int p=rng()%H,q=rng()%H;a.lo[s]=min(p,q);a.hi[s]=max(p,q);}}while(!fine(a));return a;}
void show(const G&g){for(size_t i=0;i<g.k.size();i++){printf("   %c:",(char)('A'+i));for(int k=0;k<L;k++)printf(k+1==g.s[i]?"(%d-%d)":" %d-%d ",g.k[i].lo[k],g.k[i].hi[k]);puts("");}}
#ifndef LIB
int main(int c,char**v){n=atoi(v[1]);L=atoi(v[2]);H=atoi(v[3]);double secs=atof(v[4]);rng.seed(atoi(v[5]));TILT=atoi(v[6]);if(c>7)WT=atof(v[7]);if(c>8)CAP=atoi(v[8]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  G b,gb;double bs=-1,gs=-1,last=0;long ev=0;auto init=[&]{b.k.resize(n);b.s.resize(n);for(auto&x:b.k)x=rkey();for(auto&x:b.s)x=1;bs=-1;};init();
  while(el()<secs){G q=b;int m=1+rng()%3;while(m--){if(0);else{int i=rng()%n,k=rng()%L,p=rng()%H,w=rng()%H;q.k[i].lo[k]=min(p,w);q.k[i].hi[k]=max(p,w);}}bool good=true;for(auto&x:q.k)good&=fine(x);if(!good)continue;R r=solve(q.k,q.s,-1,false);ev++;if(r.d<0)continue;double sc=r.d+WT*min(r.reach,CAP);if(sc>=bs){if(sc>bs)last=el();bs=sc;b=q;if(bs>gs){gs=bs;gb=q;}}if(el()-last>1.5){init();last=el();}}
  R r=solve(gb.k,gb.s,-1,true);C st=study(gb,200);printf("keys %d stations %d levels %d lean=%d: evals %ld, shortest %d slides, %d station steps, %d turns back, component %d states, ways on %.2f, aimless player %.0f steps\n",n,L,H,(int)TILT,ev,r.d,r.steps,r.rev,st.size,r.deg,st.walk);show(gb);printf("   %s\n",r.p.c_str());
  for(int g=0;g<n;g++){R a=solve(gb.k,gb.s,g,false);printf("   key %c first: %d;",(char)('A'+g),a.d);}bool T=TILT;TILT=false;R z=solve(gb.k,gb.s,-1,false);printf(" without leaning: %d;",z.d);TILT=T;for(int g=0;g<n;g++){vector<I>k;V s;for(int i=0;i<n;i++)if(i!=g){k.push_back(gb.k[i]);s.push_back(gb.s[i]);}if(k.size()){R a=solve(k,s,-1,false);printf(" without key %c: %d;",(char)('A'+g),a.d);}}puts("");}
#endif
