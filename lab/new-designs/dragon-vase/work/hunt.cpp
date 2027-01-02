// Random cuts of a round wall (C columns, S levels). Looks for a set of shards with two fillings that both carry the channel, one of which cannot be built.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef pair<int,int> P; typedef vector<P> Sh;
int C,S; U FULL; static U bitof(int s,int i){return 1ULL<<(s*C+((i%C)+C)%C);}
bool lane(int s,int i){return (((i-s)%C)+C)%C==0;}
struct Piece{Sh sh; set<P> fl; bool operator<(const Piece&o)const{return tie(sh,fl)<tie(o.sh,o.fl);} bool operator==(const Piece&o)const{return sh==o.sh&&fl==o.fl;}};
Sh norm(const Sh&c,int&s0,int&i0){s0=1e9;for(auto&x:c)s0=min(s0,x.first);i0=1e9;for(auto&x:c)if(x.first==s0)i0=min(i0,x.second);Sh r;for(auto&x:c)r.push_back({x.first-s0,x.second-i0});sort(r.begin(),r.end());return r;}
int span(const Sh&h){int a=1e9,b=-1e9;for(auto&x:h){int t=2*x.second-x.first;a=min(a,t);b=max(b,t);}return b-a+2;}
bool printable(const Sh&h){set<P>q(h.begin(),h.end());set<int>a,b;for(auto&x:h){int s=x.first,i=x.second;if(!q.count({s-1,i-1})&&!q.count({s-1,i}))a.insert(s);if(!q.count({s+1,i+1})&&!q.count({s+1,i}))b.insert(s);}return a.size()==1||b.size()==1;}
struct Pl{U m;int q,s,i;};
struct Til{vector<Pl>p;};
void tilings(const vector<Piece>&kinds,vector<int>cnt,bool flags,vector<Til>&res,size_t cap){
  vector<vector<Pl>> by(C*S);
  for(int q=0;q<(int)kinds.size();q++){auto&k=kinds[q];int H=0;for(auto&x:k.sh)H=max(H,x.first);
    for(int s0=0;s0+H<S;s0++)for(int i0=0;i0<C;i0++){U m=0;bool ok=true;for(auto&x:k.sh){U b=bitof(x.first+s0,x.second+i0);if(m&b){ok=false;break;}m|=b;if(flags&&lane(x.first+s0,x.second+i0)!=(bool)k.fl.count(x)){ok=false;break;}}
      if(ok)by[__builtin_ctzll(m)].push_back({m,q,s0,i0});}}
  Til cur;function<void(U)>rec=[&](U m){if(res.size()>=cap)return;if(m==FULL){res.push_back(cur);return;}int low=__builtin_ctzll(~m);for(auto&p:by[low])if(cnt[p.q]&&!(p.m&m)){cnt[p.q]--;cur.p.push_back(p);rec(m|p.m);cur.p.pop_back();cnt[p.q]++;}};rec(0);}
bool fits(const Sh&h,int a,int b,U occ){for(auto&x:h){int t=x.first+a;if(t<0)return false;if(t<S&&(occ&bitof(t,x.second+b)))return false;}return true;}
bool leaves(const Sh&h,int s0,int i0,U occ){vector<P>q={{s0,i0}};set<P>seen={{s0,i0}};for(size_t k=0;k<q.size();k++){auto [a,b]=q[k];if(a>=S)return true;int D[4][2]={{1,1},{1,0},{-1,-1},{-1,0}};for(auto&d:D){P n={a+d[0],b+d[1]};if(!seen.count(n)&&fits(h,n.first,n.second,occ)){seen.insert(n);q.push_back(n);}}}return false;}
U peel(const Til&t,const vector<Piece>&K){int n=t.p.size();U left=(1ULL<<n)-1;bool go=true;while(left&&go){go=false;for(int k=0;k<n;k++)if(left>>k&1){U occ=0;for(int j=0;j<n;j++)if(j!=k&&(left>>j&1))occ|=t.p[j].m;if(leaves(K[t.p[k].q].sh,t.p[k].s,t.p[k].i,occ)){left&=~(1ULL<<k);go=true;}}}return left;}
// any group of shards moving as one or several at once: explore joint positions
bool grouplocked(const Til&t0,const vector<Piece>&K,U left,size_t cap=3000){Til t;for(size_t j=0;j<t0.p.size();j++)if(left>>j&1)t.p.push_back(t0.p[j]);int n=t.p.size();typedef vector<P>St;St s0;for(auto&p:t.p)s0.push_back({p.s,p.i});set<St>seen={s0};vector<St>q={s0};int D[4][2]={{1,1},{1,0},{-1,-1},{-1,0}};
  for(size_t k=0;k<q.size();k++){if(q.size()>cap)return false;St s=q[k];for(int sub=1;sub<(1<<n)-0;sub++)for(auto&d:D){St r=s;for(int j=0;j<n;j++)if(sub>>j&1){r[j].first+=d[0];r[j].second+=d[1];}
      if(seen.count(r))continue;U occ=0;bool ok=true;map<P,int>high;for(int j=0;j<n&&ok;j++)for(auto&x:K[t.p[j].q].sh){int a=x.first+r[j].first,b=x.second+r[j].second;if(a<0){ok=false;break;}P c={a,((b%C)+C)%C};if(high.count(c)){ok=false;break;}high[c]=1;}
      if(!ok)continue;bool out=false;for(int j=0;j<n;j++)if(r[j].first>=S)out=true;if(out)return false;seen.insert(r);q.push_back(r);}}
  return true;}
int main(int c,char**v){C=atoi(v[1]);S=atoi(v[2]);FULL=C*S==64?~0ULL:(1ULL<<(C*S))-1;vector<int>z;{stringstream ss(v[3]);string x;while(getline(ss,x,','))z.push_back(stoi(x));}double T=atof(v[4]);int ms=atoi(v[5]);mt19937 g(atoi(v[6]));int mode=atoi(v[7]);
  auto t0=chrono::steady_clock::now();set<vector<Piece>>seen;long n=0,hit=0;map<array<int,2>,long>stat;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){
    shuffle(z.begin(),z.end(),g);U m=0;bool ok=true;vector<Piece>ps;
    for(int sz:z){int low=__builtin_ctzll(~m);Sh h={{low/C,low%C}};m|=1ULL<<low;while((int)h.size()<sz){vector<P>cd;for(auto&x:h){int s=x.first,i=x.second;P N[4]={{s+1,i+1},{s+1,i},{s-1,i-1},{s-1,i}};for(auto&d:N)if(d.first>=0&&d.first<S&&!(m&bitof(d.first,d.second)))cd.push_back(d);}if(cd.empty()){ok=false;break;}P d=cd[g()%cd.size()];h.push_back(d);m|=bitof(d.first,d.second);}
      if(!ok)break;int s0,i0;Sh r=norm(h,s0,i0);if(span(r)>ms||!printable(r)){ok=false;break;}Piece p;p.sh=r;for(auto&x:r)if(lane(x.first+s0,x.second+i0))p.fl.insert(x);ps.push_back(p);}
    if(!ok)continue;sort(ps.begin(),ps.end());if(!seen.insert(ps).second)continue;n++;
    vector<Piece>K;vector<int>cnt;for(auto&p:ps){if(K.empty()||!(K.back()==p)){K.push_back(p);cnt.push_back(1);}else cnt.back()++;}
    vector<Til>r;tilings(K,cnt,mode!=2,r,60);int good=0,lock=0;vector<U>L;for(auto&t:r){U l=peel(t,K);L.push_back(l);if(l)lock++;else good++;}
    stat[{(int)r.size(),good}]++;
    bool want = mode==1 ? (good==1&&lock>=1) : mode==2 ? (good==C&&lock>=C) : (good==1);
    if(!want)continue;
    bool gl=true;for(size_t k=0;k<r.size();k++)if(L[k]&&!grouplocked(r[k],K,L[k]))gl=false;
    // without the channel
    vector<Piece>K2;vector<int>c2;{vector<Sh>s;for(auto&p:ps)s.push_back(p.sh);sort(s.begin(),s.end());for(auto&x:s){if(K2.empty()||!(K2.back().sh==x)){K2.push_back({x,{}});c2.push_back(1);}else c2.back()++;}}
    vector<Til>a;tilings(K2,c2,false,a,4000);int b=0;for(auto&t:a)if(!peel(t,K2))b++;
    if(mode==3&&!(K2.size()>=ps.size()-1&&a.size()>=3*C&&b>=2*C&&b<(int)a.size()))continue;
    hit++;printf("HIT ch=%zu good=%d grouplocked=%d all=%g build=%g | ",r.size(),good,gl,a.size()/(double)C,b/(double)C);for(auto&p:ps){for(auto&x:p.sh)printf("%d.%d%s ",x.first,x.second,p.fl.count(x)?"*":"");printf("/ ");}puts("");fflush(stdout);}
  printf("cuts %ld hits %ld\n",n,hit);for(auto&x:stat)printf("(%d,%d):%ld ",x.first[0],x.first[1],x.second);puts("");}
