// variants: heights H, thresholds, release position. goal: first arrival at 12 (from either side). args: secs seed variant
#include <bits/stdc++.h>
using namespace std; int kL[5]={0,6,7,7,8},kR[5]={0,4,4,3,2};
struct C{int a,p,b;}; vector<C> cf; vector<vector<int>> nb; int n,H=3,var; unsigned M[7]; /*5,6: ring walls*/ int qL[3]={0,7,7},qR[3]={0,5,4};
bool ok(int a,int p,int b){ switch(var){
 case 0: return p==0?a==3:p==2?b==3:(a>=2&&b>=2);
 case 1: return p==0?a>=2:p==2?b>=2:true;            // small bob
 case 2: return p==0?a==3:p==2?b==3:true;
 case 3: return p==0?a>=3:p==2?b>=3:(a>=2&&b>=2);    // H=4
 case 4: return p==0?a==4:p==2?b==4:(a>=2&&b>=2);
 case 5: return p==0?a!=2:p==2?b!=2:true; }          // bob between two shelves: crossing blocked
 return 0;}
int relp,TG=24; bool rel(int c){auto&x=cf[c]; return relp==0?x.p==0: relp==1?x.p==1: relp==2?x.b==1: relp==3? x.b==H : relp==4? x.p==2 : x.a==1;}
int md(int k){return ((k%12)+12)%12;}
bool pass(int h,int c){ auto&x=cf[c]; return !(M[x.a]>>md(kL[x.a]-h)&1) && !(M[x.b]>>md(kR[x.b]-h)&1); }
bool wall(bool r,int l,int h){return M[4+l]>>md((r?qR[l]:qL[l])-h)&1;}
bool sl(int h,int c,int t){auto&x=cf[c];auto&y=cf[t]; for(int l=min(x.a,y.a);l<max(x.a,y.a);l++) if(wall(0,l,h))return false; for(int l=min(x.b,y.b);l<max(x.b,y.b);l++) if(wall(1,l,h))return false; return true;}
typedef vector<vector<pair<int,int>>> G;
void graph(int r,G&o){ o.assign(12*n,{}); for(int s=n;s<12*n;s++){int h=s/n,c=s%n; for(int t:nb[c]) if(sl(h,c,t)) o[s].push_back({h*n+t,0});
  for(int dir=1;dir>=-1;dir-=2){ if(dir<0&&!(r==2||(r==1&&rel(c)))) continue; int g=h; for(int i=0;i<11;i++){int q=dir>0?g:md(g-1); if(!pass(q,c)||(dir<0&&g==1))break; g=md(g+dir); o[s].push_back({g*n+c,dir>0?2:1}); if(g==0)break;}}}}
void dist(const G&o,vector<int>&d){ vector<vector<int>> in(12*n); for(int s=0;s<12*n;s++)for(auto&t:o[s])in[t.first].push_back(s); d.assign(12*n,-1); deque<int>q; for(int c=0;c<n;c++)d[c]=0,q.push_back(c); while(q.size()){int s=q.front();q.pop_front();for(int t:in[s])if(d[t]<0)d[t]=d[s]+1,q.push_back(t);}}
struct R{double sc=-1e9;int s=-1,S=0,Sf=0,nr=0,back=0,states=0,dead=0;};
R eval(){ static G o,o0,o2; static vector<int>d,d0,d2; graph(1,o);dist(o,d);graph(0,o0);dist(o0,d0);graph(2,o2);dist(o2,d2);
  int nm=0;for(int l=1;l<7;l++)nm+=__builtin_popcount(M[l]); R best;
  vector<int> bk(12*n,99); vector<int> ord; for(int s=0;s<12*n;s++)if(d[s]>=0)ord.push_back(s); sort(ord.begin(),ord.end(),[&](int a,int b){return d[a]<d[b];});
  for(int s:ord){ if(!d[s]){bk[s]=0;continue;} for(auto&t:o[s]) if(d[t.first]==d[s]-1) bk[s]=min(bk[s],bk[t.first]+(t.second==1)); }
  for(int s=n;s<12*n;s++){ if(d[s]<8||d0[s]>=0) continue;
    double sc=-abs(d[s]-TG)+1.0*min(bk[s],4)+0.7*min(d[s]-d2[s],TG/2)-0.5*max(0,nm-12)-(cf[s%n].p==1?0:1)-0.4*max(0,s/n-6); if(sc<=best.sc) continue;
    vector<char>v(12*n);deque<int>qq{s};v[s]=1;int cnt=0,dead=0;while(qq.size()){int x=qq.front();qq.pop_front();cnt++;if(d[x]<0)dead++;for(auto&t:o[x])if(!v[t.first])v[t.first]=1,qq.push_back(t.first);}
    sc-=0.05*dead; if(sc>best.sc) best={sc,s,d[s],d2[s],nm,bk[s],cnt,dead}; }
  return best; }
int main(int c,char**v){ double secs=atof(v[1]); var=atoi(v[3]); relp=atoi(v[4]); if(var==3||var==4)H=4; mt19937 g(atoi(v[2]));
  for(int a=1;a<=H;a++)for(int p=0;p<3;p++)for(int b=1;b<=H;b++) if(ok(a,p,b)) cf.push_back({a,p,b});
  n=cf.size(); nb.resize(n); auto id=[&](int a,int p,int b){for(int i=0;i<n;i++) if(cf[i].a==a&&cf[i].p==p&&cf[i].b==b) return i; return -1;};
  for(int i=0;i<n;i++){auto x=cf[i]; int j; for(int s=-1;s<2;s+=2){ for(int a=x.a+s;a>0&&a<=H&&(j=id(a,x.p,x.b))>=0;a+=s) nb[i].push_back(j); for(int b=x.b+s;b>0&&b<=H&&(j=id(x.a,x.p,b))>=0;b+=s) nb[i].push_back(j); for(int p=x.p+s;p>=0&&p<3&&(j=id(x.a,p,x.b))>=0;p+=s) nb[i].push_back(j);} }
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; multimap<double,string> all;
  auto clean=[&](){M[2]&=~1u;M[1]&=~((1u<<0)|(1u<<11));M[5]&=~1u;M[4]=0;};
  while(el()<secs){ int pc=20+g()%35; for(int l=1;l<7;l++){ M[l]=0; for(int k=0;k<12;k++) if((int)(g()%100)<pc) M[l]|=1u<<k; } clean();
    R cur=eval(); int stall=0;
    while(stall<900&&el()<secs){ unsigned S[7]; memcpy(S,M,sizeof M); int m=1+g()%4; while(m--){int l=1+g()%6; M[l]^=1u<<(g()%12);} clean(); R r=eval();
      if(r.sc>=cur.sc){ if(r.sc>cur.sc) stall=0; cur=r; } else memcpy(M,S,sizeof M); stall++; }
    if(cur.s<0) continue; auto x=cf[cur.s%n]; char b[300]; sprintf(b,"v%d r%d S %d free %d marks %d back %d states %d dead %d start h%d %d%c%d M %03x %03x %03x rings %03x %03x",var,relp,cur.S,cur.Sf,cur.nr,cur.back,cur.states,cur.dead,cur.s/n,x.a,"LCR"[x.p],x.b,M[1],M[2],M[3],M[5],M[6]); all.insert({-cur.sc,b}); }
  int i=0; for(auto&x:all) if(i++<8) puts(x.second.c_str());
}
