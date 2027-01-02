// abstract search. mode A: cyclic one-way, win = at 12 with config in goalset. mode B: release when P==L, win at first arrival at 12
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int mode; int kL[4],kR[4];
struct C{int a,p,b;}; vector<C> cf; vector<vector<int>> nb; // macro neighbours
bool ok(int a,int p,int b){ if(p==0) return a==3; if(p==2) return b==3; return a>=2&&b>=2; }
int bd(bool right,int lane,int h){ int k=right?kR[lane]-h:kL[lane]-h; return ((k%12)+12)%12; }
unsigned M[4];
bool pass(int h,int c){ auto&x=cf[c]; return !(M[x.a]>>bd(0,x.a,h)&1) && !(M[x.b]>>bd(1,x.b,h)&1); }
struct R{int best,s,states,dead,free_,clicks,noRel; double br;};
bool rel(int c,int relmode){ if(relmode==2) return true; if(relmode==0) return false; return cf[c].p==0; }
// dist to goal from all states by reverse BFS on macro graph
void dist(int relmode,bool cyc,int goalP,vector<int>&d,vector<vector<int>>&out){
  int n=cf.size(); out.assign(12*n,{}); auto goal=[&](int s){int h=s/n,c=s%n; return h==0&&(goalP<0||cf[c].p==goalP);};
  for(int s=0;s<12*n;s++){ if(goal(s)) continue; int h=s/n,c=s%n; if(!cyc&&h==0) continue;
    for(int t:nb[c]) out[s].push_back(h*n+t);
    for(int dir=1;dir>=-1;dir-=2){ if(dir<0&&!rel(c,relmode)) continue; int g=h;
      for(int i=0;i<23;i++){ int q=dir>0?g:(g+11)%12; if(!pass(q,c)) break; g=(g+dir+12)%12; if(g==h) break; out[s].push_back(g*n+c); if(goal(g*n+c)) break; } } }
  vector<vector<int>> in(12*n); for(int s=0;s<12*n;s++) for(int t:out[s]) in[t].push_back(s);
  d.assign(12*n,-1); deque<int> q; for(int s=0;s<12*n;s++) if(goal(s)) d[s]=0,q.push_back(s);
  while(q.size()){int s=q.front();q.pop_front(); for(int t:in[s]) if(d[t]<0) d[t]=d[s]+1,q.push_back(t);} }
R eval(int relmode,bool cyc,int goalP){ vector<int> d,d2; vector<vector<int>> o,o2; dist(relmode,cyc,goalP,d,o); int n=cf.size(); R r{0,-1,0,0,0,0,0,0};
  for(int s=0;s<12*n;s++){ if(s/n==0) continue; if(d[s]<=r.best) continue;
    // reachable set dead?
    vector<char> v(12*n); deque<int> q{s}; v[s]=1; int cnt=0,dead=0; while(q.size()){int x=q.front();q.pop_front();cnt++; if(d[x]<0)dead++; for(int t:o[x]) if(!v[t]) v[t]=1,q.push_back(t);} 
    if(dead>0) continue; r.best=d[s]; r.s=s; r.states=cnt; r.dead=dead; }
  if(r.s>=0){ dist(2,cyc,goalP,d2,o2); r.noRel=d2[r.s]; }
  return r; }
int main(int c,char**v){ mode=atoi(v[1]); int relmode=atoi(v[2]); bool cyc=atoi(v[3]); int goalP=atoi(v[4]); int secs=atoi(v[5]); mt19937 g(atoi(v[6]));
  kL[1]=6;kR[1]=4;kL[2]=7;kR[2]=4;kL[3]=7;kR[3]=3;
  for(int a=1;a<4;a++)for(int p=0;p<3;p++)for(int b=1;b<4;b++) if(ok(a,p,b)) cf.push_back({a,p,b});
  int n=cf.size(); nb.resize(n); auto id=[&](int a,int p,int b){for(int i=0;i<n;i++) if(cf[i].a==a&&cf[i].p==p&&cf[i].b==b) return i; return -1;};
  for(int i=0;i<n;i++){auto x=cf[i]; int j; for(int s=-1;s<2;s+=2){ for(int a=x.a+s;a>0&&a<4&&(j=id(a,x.p,x.b))>=0;a+=s) nb[i].push_back(j); for(int b=x.b+s;b>0&&b<4&&(j=id(x.a,x.p,b))>=0;b+=s) nb[i].push_back(j); for(int p=x.p+s;p>=0&&p<3&&(j=id(x.a,p,x.b))>=0;p+=s) nb[i].push_back(j);} }
  double T=time(0)+secs; int top=0; 
  while(time(0)<T){ for(int l=1;l<4;l++){ M[l]=0; for(int k=0;k<12;k++) if(g()%100<35) M[l]|=1u<<k; }
    R cur=eval(relmode,cyc,goalP); int stall=0;
    while(stall<400){ unsigned S[4]; memcpy(S,M,sizeof M); int m=1+g()%3; while(m--){int l=1+g()%3; M[l]^=1u<<(g()%12);} M[2]&=~1u; R r=eval(relmode,cyc,goalP);
      if(r.best>=cur.best){ if(r.best>cur.best) stall=0; cur=r; } else memcpy(M,S,sizeof M); stall++; }
    if(cur.best>top){ top=cur.best; auto x=cf[cur.s%n]; printf("best %d free-back %d states %d start h%d a%d p%d b%d marks %03x %03x %03x n=%d\n",cur.best,cur.noRel,cur.states,cur.s/n,x.a,x.p,x.b,M[1],M[2],M[3],__builtin_popcount(M[1])+__builtin_popcount(M[2])+__builtin_popcount(M[3])); fflush(stdout);} }
}
