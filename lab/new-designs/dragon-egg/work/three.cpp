// search for a jointed dragon whose curl in the egg needs detours
#include <bits/stdc++.h>
using namespace std; typedef float F; typedef vector<array<F,3>> Discs;
static const int NP=7; // body neck head tail1 tail2 leg wing
static const int par_[NP]={-1,0,1,0,3,0,0};
static const int R_[NP]={0,90,90,90,90,90,90}; // range each side, degrees, 30 steps
int NJ[NP]; // fine count at 15
struct Design{ F p[40]; };
enum{HX,HY,BL,BR,CR,BC,NL,NR,HL,HR,T1L,T1R,T2L,T2R,LL,LR,WL,WR,NA,TA,LX,WX,EW,EU,ED,CY,SP,NV};
F lo[NV]={-25,-40,36,16,13,-14, 24,9,26,11, 24,9.5,24,6, 18,8.5,28,8, -40,-50,-8,16, 54,70,50,-22, 9};
F hi[NV]={ 25,0,50,21,17, 14, 42,11,38,14, 42,11.5,46,8, 34,11,58,12, 40, 50, 14,44, 66,92,70,8, 12};
struct Geo{ Discs d[NP]; F ax[NP],ay[NP],base[NP]; vector<array<F,2>> in; vector<array<F,2>> wall; F W,U,D,cy,hx,hy; vector<array<F,3>> yolk; };
void seg(Discs&v,F x0,F y0,F r0,F x1,F y1,F r1,int n){for(int i=0;i<=n;i++){F t=(F)i/n;v.push_back({x0+(x1-x0)*t,y0+(y1-y0)*t,r0+(r1-r0)*t});}}
void build(const Design&D,Geo&g){const F*p=D.p; for(int i=0;i<NP;i++)g.d[i].clear();
 F cx=p[BL],cyb=p[BC]; 
 seg(g.d[0],0,0,p[BR],cx*.5,cyb*.15,(p[BR]+p[CR])/2+1,3); seg(g.d[0],cx*.5,cyb*.15,(p[BR]+p[CR])/2+1,cx,cyb,p[CR],3);
 seg(g.d[1],0,0,p[NR],p[NL],0,p[NR]-1,6);
 F r=p[HR],L=p[HL]; seg(g.d[2],0,0,p[NR]-1,10,1,r,2); seg(g.d[2],10,1,r,L,-1,7,4); g.d[2].push_back({-5,12,3.5}); g.d[2].push_back({-9,16,2});
 seg(g.d[3],0,0,p[T1R],p[T1L],0,p[T2R]+1,6);
 seg(g.d[4],0,0,p[T2R]+1,p[T2L],0,4.5,6); g.d[4].push_back({p[T2L]+5,0,p[SP]-2}); g.d[4].push_back({p[T2L]+3,p[SP]-3,3.5}); g.d[4].push_back({p[T2L]+3,-p[SP]+3,3.5}); g.d[4].push_back({p[T2L]+p[SP]+3,0,2.5});
 seg(g.d[5],0,0,p[LR],p[LL],0,p[LR]-2.5,4); seg(g.d[5],p[LL],0,p[LR]-2.5,p[LL]+4,11,5,2);
 F w=p[WL]; seg(g.d[6],0,0,7.5,w*.35,0,p[WR],2); seg(g.d[6],w*.35,0,p[WR],w*.7,-1,p[WR]*.8,3); seg(g.d[6],w*.7,-1,p[WR]*.8,w,2,3,3);
 // attachments in the parent's frame
 F a=atan2(cyb,cx)+p[NA]*M_PI/180; auto set=[&](int i,F x,F y,F b){g.ax[i]=x;g.ay[i]=y;g.base[i]=b;};
 set(1,cx+(p[CR]-5)*cos(a),cyb+(p[CR]-5)*sin(a),round(p[NA]/15)*15);
 set(2,p[NL],0,0);
 F ta=M_PI+p[TA]*M_PI/180; set(3,(p[BR]-5)*cos(ta),(p[BR]-5)*sin(ta),180+round(p[TA]/15)*15); set(4,p[T1L],0,0);
 set(5,p[LX],-(p[BR]-5),-90); F wx=p[WX]; F t=min((F)1,wx/cx); F by=cyb*t*t; set(6,wx,by+(p[CR]+1)*1.0f-4+ (1-t)*2,90);
 g.W=p[EW];g.U=p[EU];g.D=p[ED];g.cy=p[CY];g.hx=p[HX];g.hy=p[HY]; g.in.clear();g.wall.clear();
 for(int k=0;k<160;k++){F u=2*M_PI*k/160,c=cos(u),s=sin(u);F h=s>0?g.U:g.D;F x=g.W*c,y=h*s;g.in.push_back({x,y});F nx=c/g.W,ny=s/h,n=hypot(nx,ny);if(y<g.cy-2)g.wall.push_back({x+nx/n*4,y+ny/n*4});}
 // wall tip at the crack
}
struct Pose{F x,y;int a;}; // a in 15 deg
static int N=48; static F C[96],S[96]; 
inline Pose mul(const Pose&P,F ax,F ay,int a){return {P.x+C[P.a]*ax-S[P.a]*ay,P.y+S[P.a]*ax+C[P.a]*ay,((P.a+a)%N+N)%N};}
struct Tab{vector<int> js; vector<uint8_t> bad;};
static F CL=1.0;
bool dd(const Discs&A,const Pose&p,const Discs&B,const Pose&q,int adj){ // adj: joint piece B child of A at q
 for(auto&a:A){F ax=p.x+C[p.a]*a[0]-S[p.a]*a[1],ay=p.y+S[p.a]*a[0]+C[p.a]*a[1];
  if(adj&&hypot(ax-q.x,ay-q.y)<14+ (a[2]>12?a[2]-9:0)) continue;
  for(auto&b:B){ if(adj&&hypot(b[0],b[1])<13)continue; F bx=q.x+C[q.a]*b[0]-S[q.a]*b[1],by=q.y+S[q.a]*b[0]+C[q.a]*b[1];F r=a[2]+b[2]+CL;if((ax-bx)*(ax-bx)+(ay-by)*(ay-by)<r*r)return true;}}
 return false;}
struct Solver{ Geo g; int base[NP]; 
 vector<uint8_t> pt[NP][NP]; vector<int> pj[NP][NP]; vector<uint8_t> low[NP],cls[NP]; vector<int> sj[NP];
 int cnt[NP]; // coarse counts
 void path(int i,vector<int>&v){while(i>0){v.push_back(i);i=par_[i];}reverse(v.begin(),v.end());}
 Pose rel(int i,const int*f,const Pose&B){ // pose of i given fine angles f
  if(i==0)return B; Pose P=rel(par_[i],f,B); return mul(P,g.ax[i],g.ay[i],base[i]+f[i]-NJ[i]/2);}
 bool inside(F x,F y,F r){ F h=y>0?g.U:g.D; F q=x*x/g.W/g.W+y*y/h/h; if(q>=1)return false; F m=1e9;for(auto&b:g.in){F d=(b[0]-x)*(b[0]-x)+(b[1]-y)*(b[1]-y);m=min(m,d);}return m>=(r+CL*.5)*(r+CL*.5);}
 void tables(){ for(int i=0;i<NP;i++)base[i]=((int)lround(g.base[i]*N/360)%N+N)%N;
  for(int i=0;i<NP;i++){ vector<int> v;path(i,v);sj[i]=v; int n=N;for(int j:v)n*=NJ[j]; low[i].assign(n,0);cls[i].assign(n,0);
   int f[NP]={0}; for(int k=0;k<n;k++){int q=k;int b=q%N;q/=N;for(int j:v){f[j]=q%NJ[j];q/=NJ[j];} Pose P=rel(i,f,{g.hx,g.hy,b}); bool L=false,O=false;
     for(auto&d:g.d[i]){F x=P.x+C[P.a]*d[0]-S[P.a]*d[1],y=P.y+S[P.a]*d[0]+C[P.a]*d[1]; if(!O&&!inside(x,y,d[2]))O=true; if(!L){F r=d[2]+4+CL*.5; for(auto&w:g.wall)if((w[0]-x)*(w[0]-x)+(w[1]-y)*(w[1]-y)<r*r){L=true;break;}} if(O&&L)break;}
     low[i][k]=L;cls[i][k]=O;}}
  for(int i=0;i<NP;i++)for(int j=i+1;j<NP;j++){ vector<int> a,b;path(i,a);path(j,b); vector<int> u; for(int x:a)if(find(b.begin(),b.end(),x)==b.end())u.push_back(x); for(int x:b)if(find(a.begin(),a.end(),x)==a.end())u.push_back(x);
   pj[i][j]=u;int n=1;for(int x:u)n*=NJ[x];pt[i][j].assign(n,0);int f[NP];for(int x=0;x<NP;x++)f[x]=NJ[x]/2; int adj=par_[j]==i;
   for(int k=0;k<n;k++){int q=k;for(int x:u){f[x]=q%NJ[x];q/=NJ[x];} Pose B={0,0,0}; pt[i][j][k]=dd(g.d[i],rel(i,f,B),g.d[j],rel(j,f,B),adj);} } }
 inline bool ok(const int*f,int b){ for(int i=0;i<NP;i++){int k=0;for(int q=(int)sj[i].size()-1;q>=0;q--)k=k*NJ[sj[i][q]]+f[sj[i][q]]; if(low[i][k*N+b])return false;} return self(f);}
 inline bool self(const int*f){ for(int i=0;i<NP;i++)for(int j=i+1;j<NP;j++){auto&u=pj[i][j];int k=0;for(int q=(int)u.size()-1;q>=0;q--)k=k*NJ[u[q]]+f[u[q]];if(pt[i][j][k])return false;}return true;}
 bool closed(const int*f,int b){for(int i=0;i<NP;i++){int k=0;for(int q=(int)sj[i].size()-1;q>=0;q--)k=k*NJ[sj[i][q]]+f[sj[i][q]]; if(cls[i][k*N+b])return false;} return true;}
 // coarse state code: b(12) then joints
 int code(const int*c){int k=0;for(int i=NP-1;i>=1;i--)k=k*cnt[i]+c[i];return k*(N/2)+c[0];}
 void dec(int k,int*c){c[0]=k%(N/2);k/=(N/2);for(int i=1;i<NP;i++){c[i]=k%cnt[i];k/=cnt[i];}}
 bool okc(const int*c,int j=-1,int h=0){int f[NP];for(int i=1;i<NP;i++)f[i]=2*c[i];int b=2*c[0];if(j==0)b=(b+h+N)%N;else if(j>0)f[j]+=h;return ok(f,b);}
 vector<int> closings(){ vector<int> out; for(int i=1;i<NP;i++)cnt[i]=(NJ[i]+1)/2; 
   // order: body, then each piece with pruning
   int c[NP],f[NP]; function<void(int)> go=[&](int i){ if(i==NP){if(closed(f,2*c[0])&&self(f))out.push_back(code(c));return;}
     for(c[i]=0;c[i]<cnt[i];c[i]++){f[i]=2*c[i]; int k=0;for(int q=(int)sj[i].size()-1;q>=0;q--)k=k*NJ[sj[i][q]]+f[sj[i][q]]; if(cls[i][k*N+2*c[0]])continue; bool bad=false; for(int a=0;a<i&&!bad;a++){auto&u=pj[a][i];int z=0;for(int q=(int)u.size()-1;q>=0;q--)z=z*NJ[u[q]]+f[u[q]];bad=pt[a][i][z];} if(!bad)go(i+1);} };
   for(c[0]=0;c[0]<N/2;c[0]++){ if(cls[0][2*c[0]])continue; go(1);} return out; }
 int total(){int n=N/2;for(int i=1;i<NP;i++)n*=cnt[i];return n;}
 // swings from s: one joint any number of clicks
 template<class T> void nb(int s,T fn){int c[NP];dec(s,c); for(int j=0;j<NP;j++)for(int d=-1;d<=1;d+=2){int q[NP];memcpy(q,c,sizeof q); for(int k=0;k<(j?cnt[j]:N/2-1);k++){ if(j&&(q[j]+d<0||q[j]+d>=cnt[j]))break; if(!okc(q,j,d))break; q[j]+=d; if(j==0)q[0]=(q[0]+N/2)%(N/2); else if(q[j]<0||q[j]>=cnt[j])break; if(!okc(q))break; fn(code(q),j,d*(k+1)); }}}
 vector<int>& bfs(const vector<int>&src,vector<int>*order=0){ static vector<int> A[2],Q[2];static int w=0;w^=1;auto&dist=A[w];auto&q=Q[w]; if((int)dist.size()!=total())dist.assign(total(),-1);for(int x:q)dist[x]=-1;q.clear();for(int s:src){dist[s]=0;q.push_back(s);}for(size_t h=0;h<q.size();h++){int s=q[h];nb(s,[&](int t,int,int){if(dist[t]<0){dist[t]=dist[s]+1;q.push_back(t);}});} if(order)*order=q;return dist;}
};
void setN(int n){N=n;for(int i=0;i<N;i++){C[i]=cos(i*2*M_PI/N);S[i]=sin(i*2*M_PI/N);} for(int i=0;i<NP;i++)NJ[i]=2*R_[i]*N/360+1;}
// swings at 15 degree steps from a start given in 30 degree steps; 0 = no win inside the cap
int fineSwings(const Design&D,const int*c0,size_t cap,int&ns){ setN(48); Solver S; build(D,S.g);S.tables(); for(int i=1;i<NP;i++)S.cnt[i]=(NJ[i]+1)/2; int c[NP],f[NP];for(int i=0;i<NP;i++)c[i]=2*c0[i]; int st=S.code(c),res=0; unordered_map<int,int> seen;seen.reserve(1<<16);seen[st]=0;vector<int>q={st};
  for(size_t h=0;h<q.size()&&q.size()<cap;h++){int s=q[h];S.dec(s,c);for(int i=1;i<NP;i++)f[i]=2*c[i];int ds=seen[s]; if(S.closed(f,2*c[0])){res=ds;break;} S.nb(s,[&](int t,int,int){if(seen.emplace(t,ds+1).second)q.push_back(t);});}
  ns=q.size(); setN(24); return res;}
int main(int ac,char**av){ N=24; if(getenv("TURN"))N=atoi(getenv("TURN")); for(int i=0;i<N;i++){C[i]=cos(i*2*M_PI/N);S[i]=sin(i*2*M_PI/N);} for(int i=0;i<NP;i++)NJ[i]=2*R_[i]*N/360+1;
 int seed=atoi(av[1]); double tlim=ac>2?atof(av[2]):1; if(getenv("TURN")){} mt19937 rng(seed); auto U=[&](){return uniform_real_distribution<F>(0,1)(rng);};
 auto t0=chrono::steady_clock::now(); auto el=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 auto eval=[&](const Design&D,bool print,Solver&S)->double{ build(D,S.g);S.tables(); auto cl=S.closings(); if(getenv("DBG"))fprintf(stderr,"%zu ",cl.size()); if(cl.empty())return -4; if(cl.size()>60)return -3-(double)cl.size()/1000; 
   // exclude closings that are not valid with lower shell (same) ; BFS from closings
   vector<int> ord; auto&d=S.bfs(cl,&ord); if(getenv("DBG")&&cl.size()<8){fprintf(stderr,"P ");for(int i=0;i<NV;i++)fprintf(stderr,"%.2f ",D.p[i]);}if(getenv("DBG")){int mx=0;for(int s:ord)mx=max(mx,d[s]);fprintf(stderr,"[%zu %d] ",ord.size(),mx);}
   // start: sprawled states
   int best=-1,bd=-1,mxo=0,any=0; double bs=-1e9; int c[NP],f[NP];
   for(int s:ord){ S.dec(s,c); double sp=0; for(int i=1;i<NP;i++){f[i]=2*c[i];} int out=0,om=0; for(int i:{2,4,6}){ int k=0;for(int q=(int)S.sj[i].size()-1;q>=0;q--)k=k*NJ[S.sj[i][q]]+f[S.sj[i][q]]; Pose P=S.rel(i,f,{S.g.hx,S.g.hy,2*c[0]}); auto&e=S.g.d[i].back(); F y=P.y+::S[P.a]*e[0]+C[P.a]*e[1],x=P.x+C[P.a]*e[0]-::S[P.a]*e[1]; F q2=x*x/S.g.W/S.g.W+y*y/(y>0?S.g.U*S.g.U:S.g.D*S.g.D); if(q2>1.35){out++;om|=1<<(i/2-1);} sp+=min(q2,(F)4);} mxo=max(mxo,out); any|=om; if((om&3)!=3)continue; for(int i:{1,2,3,4})sp-=abs(c[i]-3)*.25; if(d[s]*.7+sp>bs){bs=sp;best=s;bd=d[s];} }
   if(getenv("DBG"))fprintf(stderr,"{%d %d}",mxo,any); if(best<0)return -3+log10((double)ord.size())*.3+mxo*.3; 
   // from that start: shortest to a closing, hamming gap
   auto&e=S.bfs({best}); int m=1e9,g=-1;for(int s:cl)if(e[s]>=0&&e[s]<m){m=e[s];g=s;} int reach=0;for(int s:cl)reach+=e[s]>=0; if(g<0)return -1; int a[NP],b2[NP];S.dec(best,a);S.dec(g,b2);int ham=0;for(int i=0;i<NP;i++)ham+=a[i]!=b2[i];
   int far=0;for(int s:ord)far=max(far,d[s]);
   double score=m+1.5*(m-ham)+0.1*far-0.05*cl.size();
   int ns=0,m2=0; if(score>8){ m2=fineSwings(D,a,250000,ns); score=m2*4+m*.5+(m2?0:-1)+min(30000,ns)*3e-5; } {double sh=(D.p[EU]+D.p[ED])/(2*D.p[EW]),as=D.p[EU]/D.p[ED]; score-=60*max(0.,1.2-sh)+20*max(0.,1.15-as);}
   if(print){printf("fine %d in %d start %d %d %d %d %d %d %d ",m2,ns,a[0],a[1],a[2],a[3],a[4],a[5],a[6]);printf("score %.2f shortest %d ham %d far %d closings %zu reach %d states %zu start %d goal %d\nP",score,m,ham,far,cl.size(),reach,ord.size(),best,g);for(int i=0;i<NV;i++)printf(" %.2f",D.p[i]);puts("");fflush(stdout);}
   return score;};
 if(ac>3&&string(av[1])=="dump"){ Design D; for(int i=0;i<NV;i++)D.p[i]=atof(av[3+i]); Solver S; build(D,S.g);S.tables(); vector<int> st; if(ac>3+NV){for(int i=3+NV;i<ac;i++)st.push_back(atoi(av[i]));for(int i=1;i<NP;i++)S.cnt[i]=(NJ[i]+1)/2;} else st=S.closings();
   printf("E %f %f %f %f\n",S.g.W,S.g.U,S.g.D,S.g.cy); for(int s:st){int c[NP],f[NP];S.dec(s,c);for(int i=1;i<NP;i++)f[i]=2*c[i]; printf("S %d",s);for(int i=0;i<NP;i++)printf(" %d",c[i]);puts(""); int nn[NP]={0};S.nb(s,[&](int,int j,int){nn[j]++;});printf("N");for(int i=0;i<NP;i++)printf(" %d",nn[i]);puts(""); for(int i=0;i<NP;i++){Pose P=S.rel(i,f,{S.g.hx,S.g.hy,2*c[0]});printf("J %d %f %f %d\n",i,P.x,P.y,P.a*360/N);for(auto&d:S.g.d[i])printf("D %d %f %f %f\n",i,P.x+C[P.a]*d[0]-::S[P.a]*d[1],P.y+::S[P.a]*d[0]+C[P.a]*d[1],d[2]);}} return 0;}
 if(ac>3&&string(av[1])=="check"){ // start given as 30 degree indices b c1..c6
   Design D; for(int i=0;i<NV;i++)D.p[i]=atof(av[3+i]); Solver S; build(D,S.g);S.tables(); for(int i=1;i<NP;i++)S.cnt[i]=(NJ[i]+1)/2; int c[NP],f[NP]; int m=N/24; for(int i=0;i<NP;i++)c[i]=atoi(av[3+NV+i])*m; 
   int st=S.code(c); unordered_map<int,pair<int,int>> seen; seen[st]={-1,0}; vector<int> q={st}; int win=-1,nc=0; size_t cap=atof(av[2]);
   for(size_t h=0;h<q.size()&&q.size()<cap;h++){int s=q[h];S.dec(s,c);for(int i=1;i<NP;i++)f[i]=2*c[i]; if(S.closed(f,2*c[0])){nc++;if(win<0){win=s;printf("win at %d swings after %zu states\n",seen[s].second,h);if(!getenv("ALL"))break;}} int ds=seen[s].second; S.nb(s,[&](int t,int,int){if(!seen.count(t)){seen[t]={s,ds+1};q.push_back(t);}});}
   printf("states %zu closed %d\n",q.size(),nc); vector<int> r; for(int s=win;s>=0;s=seen[s].first)r.push_back(s); reverse(r.begin(),r.end()); for(int s:r){S.dec(s,c);for(int i=0;i<NP;i++)printf("%g ",c[i]/(double)m);puts("");} return 0;}
 if(ac>3&&string(av[1])=="route"){ Design D; for(int i=0;i<NV;i++)D.p[i]=atof(av[3+i]); Solver S; build(D,S.g);S.tables(); auto cl=S.closings(); int st=atoi(av[3+NV]); auto&d=S.bfs(cl); int s=st; printf("%d",s); while(d[s]>0){int t=-1;S.nb(s,[&](int u,int,int){if(t<0&&d[u]==d[s]-1)t=u;});s=t;printf(" %d",s);}puts("");return 0;}
 Solver S; Design cur; const int LIM=ac>3?100000:100; double cs=-1e9,best=-1e9; int n=0,stall=0;
 if(ac>3){for(int i=0;i<NV;i++)cur.p[i]=atof(av[3+i]);cs=eval(cur,true,S);}
 while(el()<tlim){ Design D; if(cs<-3.5||stall>LIM){ for(int i=0;i<NV;i++)D.p[i]=lo[i]+(hi[i]-lo[i])*U(); if(stall>LIM){cs=-1e9;stall=0;} } else {D=cur;int k=1+rng()%4;while(k--){int i=rng()%NV;D.p[i]+=(U()-.5)*(hi[i]-lo[i])*.4;D.p[i]=min(hi[i],max(lo[i],D.p[i]));}}
   double s=eval(D,false,S); n++; if(s>=cs){ if(s>cs)stall=0; cs=s;cur=D; if(s>best+.3){best=s;eval(D,true,S);} } else stall++; }
 printf("evals %d\n",n);
}
