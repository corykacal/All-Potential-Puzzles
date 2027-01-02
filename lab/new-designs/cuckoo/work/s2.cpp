// clock with release: pendulum left lifts the pawl. Win at first arrival at 12. Score boards for interplay and few marks.
#include <bits/stdc++.h>
using namespace std; int kL[4]={0,6,7,7},kR[4]={0,4,4,3};
struct C{int a,p,b;}; vector<C> cf; vector<vector<int>> nb; int n; unsigned M[4];
bool ok(int a,int p,int b){ if(p==0) return a==3; if(p==2) return b==3; return a>=2&&b>=2; }
int md(int k){return ((k%12)+12)%12;}
bool pass(int h,int c){ auto&x=cf[c]; return !(M[x.a]>>md(kL[x.a]-h)&1) && !(M[x.b]>>md(kR[x.b]-h)&1); }
typedef vector<vector<pair<int,int>>> G; // (target, kind) kind 1 = back run, 2 fwd, 0 other
void graph(int rel,bool through,G&o){ o.assign(12*n,{}); for(int s=0;s<12*n;s++){int h=s/n,c=s%n; if(!through&&h==0) continue; for(int t:nb[c]) o[s].push_back({h*n+t,0});
  for(int dir=1;dir>=-1;dir-=2){ if(dir<0&&!(rel==2||(rel==1&&cf[c].p==0))) continue; int g=h; for(int i=0;i<11;i++){int q=dir>0?g:md(g-1); if(!pass(q,c))break; g=md(g+dir); o[s].push_back({g*n+c,dir>0?2:1}); if(!through&&g==0)break;}}}}
void dist(const G&o,vector<int>&d){ vector<vector<int>> in(12*n); for(int s=0;s<12*n;s++)for(auto&t:o[s])in[t.first].push_back(s); d.assign(12*n,-1); deque<int>q; for(int c=0;c<n;c++)d[c]=0,q.push_back(c); while(q.size()){int s=q.front();q.pop_front();for(int t:in[s])if(d[t]<0)d[t]=d[s]+1,q.push_back(t);}}
struct R{double sc=-1e9;int s=-1,S=0,Sf=0,nr=0,back=0,states=0,dead=0,reset=0,ways=0;};
R eval(){ static G o,o0,o2,ot; static vector<int>d,d0,d2; graph(1,0,o);dist(o,d);graph(0,0,o0);dist(o0,d0);graph(2,0,o2);dist(o2,d2);graph(1,1,ot);
  int nm=0;for(int l=1;l<4;l++)nm+=__builtin_popcount(M[l]); R best;
  // distance from 12 (any config with pendulum centre or any) with the gate held up
  vector<int> f(12*n,-1); deque<int>q; for(int c=0;c<n;c++)f[c]=0,q.push_back(c); while(q.size()){int s=q.front();q.pop_front();for(auto&t:ot[s])if(f[t.first]<0)f[t.first]=f[s]+1,q.push_back(t.first);}
  for(int s=n;s<12*n;s++){ if(d[s]<8||d0[s]>=0) continue; if(cf[s%n].p!=1) continue;
    // min and max back runs over shortest solutions
    function<pair<int,int>(int)> bk; static vector<pair<int,int>> memo; memo.assign(12*n,{-1,0}); bk=[&](int x)->pair<int,int>{ if(d[x]==0)return{0,1}; if(memo[x].first>=0)return memo[x]; int b=99,w=0; for(auto&t:o[x]) if(d[t.first]==d[x]-1){auto r=bk(t.first); b=min(b,r.first+(t.second==1)); w+=r.second;} return memo[x]={b,w};};
    auto r=bk(s); vector<char>v(12*n);deque<int>qq{s};v[s]=1;int cnt=0,dead=0;while(qq.size()){int x=qq.front();qq.pop_front();cnt++;if(d[x]<0)dead++;for(auto&t:o[x])if(!v[t.first])v[t.first]=1,qq.push_back(t.first);}
    if(f[s]<0) continue;
    double sc=-2.0*abs(d[s]-20)+2*min(r.first,3)-0.5*max(0,d2[s]-10)-0.8*max(0,nm-13)-0.5*max(0,f[s]-6)-0.5*dead-0.1*max(0,r.second-6)+cnt*0.02;
    if(sc>best.sc) best={sc,s,d[s],d2[s],nm,r.first,cnt,dead,f[s],r.second}; }
  return best; }
int main(int c,char**v){ int secs=atoi(v[1]); mt19937 g(atoi(v[2]));
  for(int a=1;a<4;a++)for(int p=0;p<3;p++)for(int b=1;b<4;b++) if(ok(a,p,b)) cf.push_back({a,p,b});
  n=cf.size(); nb.resize(n); auto id=[&](int a,int p,int b){for(int i=0;i<n;i++) if(cf[i].a==a&&cf[i].p==p&&cf[i].b==b) return i; return -1;};
  for(int i=0;i<n;i++){auto x=cf[i]; int j; for(int s=-1;s<2;s+=2){ for(int a=x.a+s;a>0&&a<4&&(j=id(a,x.p,x.b))>=0;a+=s) nb[i].push_back(j); for(int b=x.b+s;b>0&&b<4&&(j=id(x.a,x.p,b))>=0;b+=s) nb[i].push_back(j); for(int p=x.p+s;p>=0&&p<3&&(j=id(x.a,p,x.b))>=0;p+=s) nb[i].push_back(j);} }
  double T=time(0)+secs; multimap<double,string> all;
  auto clean=[&](){M[2]&=~1u;M[1]&=~((1u<<0)|(1u<<11));};
  while(time(0)<T){ for(int l=1;l<4;l++){ M[l]=0; for(int k=0;k<12;k++) if(g()%100<35) M[l]|=1u<<k; } clean();
    R cur=eval(); int stall=0;
    while(stall<500&&time(0)<T){ unsigned S[4]; memcpy(S,M,sizeof M); int m=1+g()%3; while(m--){int l=1+g()%3; M[l]^=1u<<(g()%12);} clean(); R r=eval();
      if(r.sc>=cur.sc){ if(r.sc>cur.sc) stall=0; cur=r; } else memcpy(M,S,sizeof M); stall++; }
    if(cur.s<0) continue; auto x=cf[cur.s%n]; char b[300]; sprintf(b,"sc %.1f S %d free %d marks %d back %d states %d dead %d reset %d ways %d start h%d %d%c%d M %03x %03x %03x",cur.sc,cur.S,cur.Sf,cur.nr,cur.back,cur.states,cur.dead,cur.reset,cur.ways,cur.s/n,x.a,"LCR"[x.p],x.b,M[1],M[2],M[3]); all.insert({-cur.sc,b}); }
  int i=0; for(auto&x:all) if(i++<14) puts(x.second.c_str());
}
