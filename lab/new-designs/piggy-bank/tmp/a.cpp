#define LIB
#include "s.cpp"
struct G{bool bad=false;int n=0,hard=-1,dead=0,strictbad=0;double p60=1,p1000=1;St hs;double f=-1e9;int period=0;};
G eval(const Board&b,const St&s0,int lim){G r;int n=b.p.size(),ci=n-1;static unordered_map<u64,int> id;id.clear();static vector<pair<St,int>> q;q.clear();static vector<array<int,4>> E;E.clear();static vector<vector<int>> rev;rev.clear();
 auto add=[&](const St&s,int g){u64 e=enc(s,n)*8+g;auto it=id.find(e);if(it!=id.end())return it->second;int k=q.size();id[e]=k;q.push_back({s,g});E.push_back({-1,-1,-1,-1});rev.emplace_back();return k;};
 add(s0,MZ);vector<int> wins;
 for(size_t h=0;h<q.size();h++){St s=q[h].first;int g=q[h].second;if(s.v[ci]==OUT){wins.push_back(h);continue;}int j=0;
  for(int g2=0;g2<6;g2++){if(g2/2==g/2)continue;St t;if(turn(b,s,g,g2,false,t)!=1){r.bad=true;return r;}{St t2;if(turn(b,s,g,g2,true,t2)!=1)r.strictbad++;}int k=add(t,g2);E[h][j++]=k;rev[k].push_back(h);}
  if((int)q.size()>lim){r.bad=true;return r;}}
 r.n=q.size();vector<int> D(r.n,-1);deque<int> dq;for(int k:wins){D[k]=0;dq.push_back(k);}while(dq.size()){int k=dq.front();dq.pop_front();for(int j:rev[k])if(D[j]<0){D[j]=D[k]+1;dq.push_back(j);}}
 int hk=-1;for(int k=0;k<r.n;k++){if(D[k]<0)r.dead++;if(q[k].second==MZ&&D[k]>r.hard){r.hard=D[k];r.hs=q[k].first;hk=k;}}
 if(hk<0)return r;
 // random walk, never straight back is ignored. exact probability of a win within 60 quarter turns
 vector<double> P(r.n,0),Q;P[hk]=1;for(int t=0;t<60;t++){Q.assign(r.n,0);for(int k=0;k<r.n;k++)if(P[k]>0){if(E[k][0]<0){Q[k]+=P[k];continue;}for(int j=0;j<4;j++)Q[E[k][j]]+=P[k]/4;}P.swap(Q);}
 r.p60=0;for(int k:wins)r.p60+=P[k];
 return r;}
int main(int c,char**v){ // seed secs NX NZ nx nz np nw coinfree deadpen minshow
 int seed=atoi(v[1]);double secs=atof(v[2]);NX=atoi(v[3]);NZ=atoi(v[4]);int ax=atoi(v[5]),az=atoi(v[6]),ap=atoi(v[7]),aw=atoi(v[8]);bool cf=atoi(v[9]);double dp=atof(v[10]);int ms=atoi(v[11]);int lim=c>12?atoi(v[12]):3000;
 mt19937 R(seed);auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
 uniform_real_distribution<double> U(0,1);
 struct Cfg{vector<Pc> p;vector<int> pos;vector<int> wall;int e;};
 auto rndp=[&](int type){Pc q;q.type=type;if(type==0){q.len=1+(R()%4>0)+(R()%3==0);if(q.len>=NX)q.len=NX-1;q.lane=R()%NZ;}else if(type==1){q.len=1+(R()%3>0)+(R()%5==0);if(q.len>=NZ)q.len=NZ-1;q.lane=R()%NX;}else{q.len=1;q.lane=R()%(NX*NZ);q.type=R()%2?2:4;}return q;};
 auto rpos=[&](const Pc&q){return q.type==0?(int)(R()%(NX-q.len+1)):q.type==1?(int)(R()%(NZ-q.len+1)):(int)(R()%2);};
 auto build=[&](const Cfg&g,Board&b,St&s)->bool{b.p=g.p;b.p.push_back({3,0,1});b.wall=0;for(int w:g.wall)b.wall|=1u<<w;b.coinfree=cf;b.exitc=g.e;s=St{};u32 o=b.wall;int n=g.p.size();
  set<int> pc;for(int i=0;i<n;i++){s.v[i]=g.pos[i];u32 m=maskOf(b,s,i);if(m&o)return false;o|=m;if(b.p[i].type==2||b.p[i].type==4){if(!pc.insert(b.p[i].lane).second)return false;if(b.wall>>b.p[i].lane&1)return false;}}
  int cc=b.exitc+NX*(NZ-1);if(o>>cc&1)return false;s.v[n]=cc;St t;if(turn(b,s,-1,MZ,true,t)!=1)return false;if(t.v[n]==cc)return false;s=t;return true;};
 double gb=-1e9;long ev=0;set<string> seen;
 while(el()<secs){Cfg g;Board b;St s;G r;do{g.p.clear();g.pos.clear();g.wall.clear();for(int i=0;i<ax;i++)g.p.push_back(rndp(0));for(int i=0;i<az;i++)g.p.push_back(rndp(1));for(int i=0;i<ap;i++)g.p.push_back(rndp(2));for(auto&q:g.p)g.pos.push_back(rpos(q));for(int i=0;i<aw;i++)g.wall.push_back(R()%(NX*NZ));g.e=R()%NX;}while(!build(g,b,s));
  auto score=[&](const Board&b,const St&s,G&r){r=eval(b,s,lim);ev++;if(r.bad||r.hard<0)return r.f=-5.0;double d=double(r.dead)/r.n;return r.f=r.hard+4*min(3.0,-log10(r.p60+1e-9))-dp*d-6.0*r.strictbad/(4.0*r.n)-(r.hs.v[b.p.size()-1]>=NX?1.5:0);};
  double f=score(b,s,r),Tm=1.2;Cfg bestg=g;double bf=f;int N=2500;
  for(int it=0;it<N&&el()<secs;it++){Tm=1.5*(1-double(it)/N)+.05;Cfg h=g;int k=R()%10;int i=R()%h.p.size();
   if(k<4)h.pos[i]=rpos(h.p[i]);else if(k<7){int ty=h.p[i].type;h.p[i]=rndp(ty==4?2:ty);h.pos[i]=rpos(h.p[i]);}else if(k<8)h.e=R()%NX;else if(k<9&&aw){h.wall[R()%aw]=R()%(NX*NZ);}else{swap(h.p[i].lane,h.p[R()%h.p.size()].lane);for(size_t j=0;j<h.p.size();j++){auto&q=h.p[j];if(q.type==0)q.lane%=NZ;if(q.type==1)q.lane%=NX;}}
   Board b2;St s2;if(!build(h,b2,s2))continue;G r2;double f2=score(b2,s2,r2);if(f2>=f||U(R)<exp((f2-f)/Tm)){g=h;f=f2;if(f2>bf){bf=f2;bestg=h;}}}
  build(bestg,b,s);score(b,s,r);if(r.hard>=ms&&(r.f>gb-1.0)){gb=max(gb,r.f);string S=show(b,r.hs);if(seen.insert(S).second){Res q=solve(b,r.hs,false,lim,false);printf("== f %.2f hard %d states %d dead %d p60 %.4f nshort %d strictbad %d t%.0f route ",r.f,r.hard,r.n,r.dead,r.p60,q.nbest,r.strictbad,el());for(int g:q.route)printf("%s ",(const char*[]){"+x","-x","+z","-z","F","B"}[g]);puts("");fputs(S.c_str(),stdout);puts("-- at the slot");fputs(show(b,s).c_str(),stdout);fflush(stdout);}}
 }
 printf("evals %ld best %.2f\n",ev,gb);}
