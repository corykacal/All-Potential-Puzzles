// gravity board search. layer NX x NZ, pocket behind. pieces: x bars, z bars, pins (pocket/back<->layer), coin (1 cell)
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
int NX=5,NZ=4; 
struct Pc{int type,lane,len;}; // type 0 xbar(lane=row) 1 zbar(lane=col) 2 pin(lane=cell) 3 coin 
enum{PX,MX,PZ,MZ,F,B}; // gravity directions. F: window down, pins come into the layer. B: window up, pins go to pockets
struct Board{ vector<Pc> p; u32 wall; int exitc; bool coinfree; };
u32 cellm(int x,int z){return 1u<<(x+NX*z);}
struct St{ uint8_t v[12]; };
inline u64 enc(const St&s,int n){u64 r=0;for(int i=0;i<n;i++)r=r*32+s.v[i];return r;}
u32 maskOf(const Board&b,const St&s,int i){const Pc&q=b.p[i];u32 m=0;
 if(q.type==0){for(int k=0;k<q.len;k++)m|=cellm(s.v[i]+k,q.lane);}
 else if(q.type==1){for(int k=0;k<q.len;k++)m|=cellm(q.lane,s.v[i]+k);}
 else if(q.type==2||q.type==4){m=s.v[i]?(1u<<q.lane):0;}
 else m=(s.v[i]==31)?0:(1u<<s.v[i]); return m;}
const int OUT=31;
// unit step; returns false if blocked
bool step(const Board&b,const St&s,int i,int g,u32 occ,St&t){const Pc&q=b.p[i];u32 me=maskOf(b,s,i),o=occ&~me;t=s;
 if(q.type==0){ if(g==PX){ if(s.v[i]+q.len>=NX)return false;t.v[i]++;} else if(g==MX){ if(!s.v[i])return false;t.v[i]--;} else return false;}
 else if(q.type==1){ if(g==PZ){ if(s.v[i]+q.len>=NZ)return false;t.v[i]++;} else if(g==MZ){ if(!s.v[i])return false;t.v[i]--;} else return false;}
 else if(q.type==2){ if(g==F){if(s.v[i])return false;t.v[i]=1;} else if(g==B){if(!s.v[i])return false;t.v[i]=0;} else return false;}
 else if(q.type==4){ if(g==B){if(s.v[i])return false;t.v[i]=1;} else if(g==F){if(!s.v[i])return false;t.v[i]=0;} else return false;}
 else { if(s.v[i]==OUT)return false; int x=s.v[i]%NX,z=s.v[i]/NX;
   if(g==PZ){ if(z==NZ-1){ if(x==b.exitc){t.v[i]=OUT;return true;} return false;} z++; }
   else if(g==MZ){ if(!z)return false; z--; }
   else if(!b.coinfree) return false;
   else if(g==PX){ if(x==NX-1)return false; x++; } else if(g==MX){ if(!x)return false; x--; } else return false;
   t.v[i]=x+NX*z; }
 return !(maskOf(b,t,i)&o); }
u32 occ(const Board&b,const St&s){u32 o=b.wall;for(size_t i=0;i<b.p.size();i++)o|=maskOf(b,s,i);return o;}
// all outcomes. strict: any state where nothing moves along g2. returns count (capped 2), out=first
int turn(const Board&b,const St&s,int g1,int g2,bool strict,St&out){int n=b.p.size();
 static vector<St> st; static vector<u64> seen; st.clear();seen.clear();st.push_back(s);seen.push_back(enc(s,n));int cnt=0;u64 fe=0;
 for(size_t h=0;h<st.size();h++){ St c=st[h];u32 o=occ(b,c);bool m2=false,m1=false;St t;
  for(int i=0;i<n;i++)for(int k=0;k<2;k++){int g=k?g2:g1; if(g<0)continue; if(step(b,c,i,g,o,t)){(k?m2:m1)=true;u64 e=enc(t,n);if(find(seen.begin(),seen.end(),e)==seen.end()){seen.push_back(e);st.push_back(t);}}}
  if(!m2&&(strict||!m1)){u64 e=enc(c,n);if(!cnt){cnt=1;fe=e;out=c;}else if(e!=fe)return 2;}
  if(st.size()>3000)return 2; }
 return cnt; }
struct Res{St hs;int hard=-1;int states=0,best=-1,dead=0,unclean=0,nbest=0;double branch=0;vector<int> route;};
Res solve(const Board&b,const St&s0,bool strict,int lim,bool needclean){Res r;int n=b.p.size(),ci=n-1;
 unordered_map<u64,int> id;vector<pair<St,int>> q;vector<int> d,par,pg;vector<vector<int>> rev;
 auto add=[&](const St&s,int g,int D,int P)->int{u64 e=enc(s,n)*8+g;auto it=id.find(e);if(it!=id.end())return it->second;int k=q.size();id[e]=k;q.push_back({s,g});d.push_back(D);par.push_back(P);pg.push_back(g);rev.emplace_back();return k;};
 add(s0,MZ,0,-1);vector<int> wins;long edges=0;
 for(size_t h=0;h<q.size();h++){St s=q[h].first;int g=q[h].second;
  if(s.v[ci]==OUT){if(r.best<0){r.best=d[h];for(int k=h;par[k]>=0;k=par[k])r.route.push_back(pg[k]);reverse(r.route.begin(),r.route.end());}if(d[h]==r.best)r.nbest++;wins.push_back(h);continue;}
  set<int> dst;
  for(int g2=0;g2<6;g2++){if(g2/2==g/2)continue;St t;int c=turn(b,s,g,g2,strict,t);if(c!=1){r.unclean++;if(needclean)return r;continue;}
   int k=add(t,g2,d[h]+1,h);rev[k].push_back(h);edges++;}
  if((int)q.size()>lim){r.states=-1;return r;} }
 r.states=q.size();r.branch=double(edges)/q.size();vector<char> ok(q.size(),0);vector<int> w=wins;for(int k:w)ok[k]=1;
 while(w.size()){int k=w.back();w.pop_back();for(int j:rev[k])if(!ok[j]){ok[j]=1;w.push_back(j);}}
 for(char c:ok)r.dead+=!c;
 vector<int> D(q.size(),-1);deque<int> dq;for(int k:wins){D[k]=0;dq.push_back(k);}while(dq.size()){int k=dq.front();dq.pop_front();for(int j:rev[k])if(D[j]<0){D[j]=D[k]+1;dq.push_back(j);}}
 for(size_t k=0;k<q.size();k++)if(q[k].second==MZ&&D[k]>r.hard){r.hard=D[k];r.hs=q[k].first;}
 return r;}
double careless(const Board&b,const St&s0,bool strict,int cap,int tries,mt19937&R){int n=b.p.size(),w=0;
 for(int t=0;t<tries;t++){St s=s0;int g=MZ;for(int k=0;k<cap;k++){int g2;do g2=R()%6;while(g2/2==g/2);St o;if(turn(b,s,g,g2,strict,o)!=1)continue;s=o;g=g2;if(s.v[n-1]==OUT){w++;break;}}}
 return double(w)/tries;}
string show(const Board&b,const St&s){string a;const char*nm="ABCDEFGH";for(int z=NZ-1;z>=0;z--){for(int x=0;x<NX;x++){char c=(b.wall>>(x+NX*z)&1)?'#':'.';for(size_t i=0;i<b.p.size();i++){if(b.p[i].lane==x+NX*z&&!s.v[i]){if(b.p[i].type==2)c='o';if(b.p[i].type==4)c='q';}}
  for(size_t i=0;i<b.p.size();i++)if(maskOf(b,s,i)>>(x+NX*z)&1)c=b.p[i].type==3?'$':b.p[i].type==2?'@':b.p[i].type==4?'Q':b.p[i].type==0?"ABCDEFG"[i]:"abcdefg"[i];a+=c;}a+=(z==NZ-1?"  exit col "+to_string(b.exitc):"")+"\n";}return a;}
#ifndef LIB
int main(int c,char**v){ // seed secs NX NZ nx nz np nwall coinfree strict
 int seed=atoi(v[1]);double secs=atof(v[2]);NX=atoi(v[3]);NZ=atoi(v[4]);int ax=atoi(v[5]),az=atoi(v[6]),ap=atoi(v[7]),aw=atoi(v[8]);bool cf=atoi(v[9]),strict=atoi(v[10]);int show_=c>11?atoi(v[11]):8;
 mt19937 R(seed);auto t0=chrono::steady_clock::now();long tried=0,clean=0,solv=0;map<int,int> hist;int best=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){Board b;b.wall=0;b.coinfree=cf;St s{};u32 o=0;bool ok=true;b.exitc=R()%NX;
  for(int i=0;i<aw;i++)b.wall|=1u<<(R()%(NX*NZ));o=b.wall;
  auto put=[&](int type,int lane,int len,int pos){b.p.push_back({type,lane,len});int i=b.p.size()-1;s.v[i]=pos;u32 m=maskOf(b,s,i);if(m&o)ok=false;o|=m;};
  for(int i=0;i<ax&&ok;i++){int len=2+(R()%3==0);if(len>=NX)len=NX-1;put(0,R()%NZ,len,R()%(NX-len+1));}
  for(int i=0;i<az&&ok;i++){int len=2+(R()%4==0);if(R()%5==0)len=1;if(len>=NZ)len=NZ-1;put(1,R()%NX,len,R()%(NZ-len+1));}
  set<int> pc;for(int i=0;i<ap&&ok;i++){int ce=R()%(NX*NZ);if(pc.count(ce)||(b.wall>>ce&1)){ok=false;break;}pc.insert(ce);put(R()%2?2:4,ce,1,R()%2);}
  if(!ok)continue;
  // coin dropped through the slot on an upright pig
  int cc=b.exitc+NX*(NZ-1);if(o>>cc&1)continue;put(3,0,1,cc);
  St t;if(turn(b,s,-1,MZ,true,t)!=1)continue;s=t;tried++;
  Res r=solve(b,s,strict,20000,getenv("NC")?false:true);if(r.unclean&&!getenv("NC"))continue;clean++;if(r.best<0)continue;if(r.hard>r.best){s=r.hs;r=solve(b,s,strict,20000,false);}solv++;hist[r.best]++;
  if(r.best>=show_&&r.best>=best-1){best=max(best,r.best);double ca=careless(b,s,strict,100,400,R);
   printf("== best %d states %d dead %d nshort %d careless100 %.3f unclean %d route ",r.best,r.states,r.dead,r.nbest,ca,r.unclean);for(int g:r.route)printf("%s ",(const char*[]){"+x","-x","+z","-z","F","B"}[g]);puts("");fputs(show(b,s).c_str(),stdout);fflush(stdout);}
 }
 printf("tried %ld clean %ld solvable %ld hist ",tried,clean,solv);for(auto&h:hist)printf("%d:%d ",h.first,h.second);puts("");}
#endif
