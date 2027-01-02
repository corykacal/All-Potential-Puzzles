// Random layouts of ring grooves, random arm lengths, hardest start for each. Used once to find the board.
#include <bits/stdc++.h>
using namespace std; typedef double D; const D PI=M_PI;
mt19937 rg; D U(D a,D b){return a+(b-a)*uniform_real_distribution<D>(0,1)(rg);}
D MA=48; D DX=0,DY=0,YT=34; const D Rb=104,W=10,WS=15; D HX=0,HY=68,HR=21; D LS=46;
struct Ring{D x,y,R;}; struct Arm{D L; vector<D> arch;}; // L length in deg, arch centre offset from head in mm (<0 none)
struct X{int i,j;D a,b,hi,hj;}; // crossing: angle on i, angle on j (deg), half widths in deg.  j==N: channel, b = y in mm
D md(D a){a=fmod(a,360);return a<0?a+360:a;}
bool cross(const vector<Ring>&r,vector<X>&xs,D sep,D minang){ int N=r.size(); xs.clear(); vector<pair<D,D>> P;
 D sa=sin(minang*PI/180);
 for(int i=0;i<N;i++){ if(hypot(r[i].x-DX,r[i].y-DY)+r[i].R+W/2+2.5>Rb) return false;
  D dh=hypot(r[i].x-HX,r[i].y-HY); if(fabs(dh-r[i].R)<HR+W/2+1) return false;
  for(int j=i+1;j<N;j++){ D dx=r[j].x-r[i].x,dy=r[j].y-r[i].y,d=hypot(dx,dy); if(d>r[i].R+r[j].R+W+2) continue; if(d<fabs(r[i].R-r[j].R)-W-2) continue;
   if(d>=r[i].R+r[j].R||d<=fabs(r[i].R-r[j].R)) return false;
   D a=(d*d+r[i].R*r[i].R-r[j].R*r[j].R)/(2*d),h=sqrt(r[i].R*r[i].R-a*a);
   for(int s=-1;s<=1;s+=2){ D px=r[i].x+a*dx/d-s*h*dy/d,py=r[i].y+a*dy/d+s*h*dx/d; P.push_back({px,py});
     D ai=atan2(py-r[i].y,px-r[i].x),aj=atan2(py-r[j].y,px-r[j].x); D sn=fabs(sin(ai-aj)),cs=fabs(cos(ai-aj)); if(sn<sa) return false;
     D hw=(W/2+W/2*cs)/sn; xs.push_back({i,j,md(ai*180/PI),md(aj*180/PI),hw/r[i].R*180/PI,hw/r[j].R*180/PI}); } }
  // channel x=0, from y=40 down
  D ytop=YT;  if(fabs(r[i].x)<r[i].R){ D h=sqrt(r[i].R*r[i].R-r[i].x*r[i].x); for(int s=-1;s<=1;s+=2){ D py=r[i].y+s*h; if(py>ytop+W/2+1) continue; 
     D ai=atan2(py-r[i].y,-r[i].x); D sn=fabs(cos(ai)),cs=fabs(sin(ai)); if(sn<sa) return false; P.push_back({0,py});
     xs.push_back({i,N,md(ai*180/PI),py,(WS/2+W/2*cs)/sn/r[i].R*180/PI,(W/2+WS/2*cs)/sn}); } }
  else if(fabs(r[i].x)<r[i].R+WS/2+W/2+1) return false; }
 for(size_t a=0;a<P.size();a++)for(size_t b=0;b<a;b++) if(hypot(P[a].first-P[b].first,P[a].second-P[b].second)<sep) return false;
 return true;}
// status of arm at a crossing when head is at angle t (arm covers t-L..t): 0 none 1 low 2 tall 3 arch
const D HEAD=11, CLR=10.5, RAMP=8; // mm: head length, half clear span of arch, ramp length
int stat(const Arm&a,D R,D t,D al,D h){ D k=PI/180*R; // distance along arm from head, in mm
 D s=md(t-al)*k, H=h*k, full=360*k, L=a.L*k; // crossing centre at s behind head; zone s-H..s+H, cyclic
 auto hit=[&](D p,D q){ for(int c=-1;c<=1;c++) if(s+c*full+H>p && s+c*full-H<q) return true; return false;};
 if(!hit(0,L)) return 0; 
 bool tall=hit(0,HEAD); for(D r:a.arch){ for(int c=-1;c<=1;c++) if(s+c*full-H>=r-CLR-1e-9&&s+c*full+H<=r+CLR+1e-9) return 3; if(hit(r-CLR-RAMP,r+CLR+RAMP)) tall=true; }
 return tall?2:1; }
struct Sol{int best; vector<int> st; long states; };
struct Model{ vector<vector<vector<vector<int>>>> via; int N; vector<vector<vector<int>>> cs; vector<vector<D>> mid; vector<vector<D>> lo,hi; vector<X> xs; int nc[9]; };
void build(Model&m,const vector<Ring>&r,const vector<Arm>&a,const vector<X>&xs){ int N=r.size(); m.N=N; m.xs=xs; m.cs.assign(N+1,{}); m.mid.assign(N+1,{}); m.lo=m.hi=m.mid;
 for(int i=0;i<=N;i++){ vector<D> ev; if(i<N){ D k=PI/180*r[i].R; for(auto&x:xs){ D al,h; if(x.i==i){al=x.a;h=x.hi;} else if(x.j==i){al=x.b;h=x.hj;} else continue;
      vector<D> off={-h,h+a[i].L,HEAD/k+h}; for(D q:a[i].arch) for(D o:{q-CLR-RAMP,q-CLR,q+CLR,q+CLR+RAMP}) for(int s=-1;s<=1;s+=2) off.push_back(o/k+s*h);
      for(D o:off) ev.push_back(md(al+o)); }
     sort(ev.begin(),ev.end()); if(ev.empty()) ev={0}; int E=ev.size();
     for(int e=0;e<E;e++){ D lo=ev[e],hi=e+1<E?ev[e+1]:ev[0]+360; if(hi-lo<1e-6) continue; D t=(lo+hi)/2; vector<int> v; for(auto&x:xs) v.push_back(x.i==i?stat(a[i],r[i].R,t,x.a,x.hi):x.j==i?stat(a[i],r[i].R,t,x.b,x.hj):0);
        if(!m.cs[i].empty()&&m.cs[i].back()==v){m.hi[i].back()=hi;m.mid[i].back()=(m.lo[i].back()+hi)/2;continue;} m.cs[i].push_back(v); m.mid[i].push_back(t); m.lo[i].push_back(lo); m.hi[i].push_back(hi);}
     if(m.cs[i].size()>1&&m.cs[i].front()==m.cs[i].back()){ m.lo[i][0]=m.lo[i].back()-360; m.mid[i][0]=(m.lo[i][0]+m.hi[i][0])/2; m.cs[i].pop_back();m.mid[i].pop_back();m.lo[i].pop_back();m.hi[i].pop_back(); } }
   else { D y0=YT-LS/2, y1=DY-sqrt(Rb*Rb-DX*DX)-LS/2-4; ev={y0,y1}; for(auto&x:xs) if(x.j==N) for(D e:{x.b-x.hj-LS/2,x.b+x.hj+LS/2}) if(e<y0&&e>y1) ev.push_back(e); sort(ev.rbegin(),ev.rend());
     for(size_t e=0;e+1<ev.size();e++){ D t=(ev[e]+ev[e+1])/2; vector<int> v; for(auto&x:xs) v.push_back(x.j==N&&fabs(t-x.b)<x.hj+LS/2?2:0); m.cs[N].push_back(v); m.mid[N].push_back(t); m.lo[N].push_back(ev[e+1]); m.hi[N].push_back(ev[e]); } }
   m.nc[i]=m.cs[i].size(); } }
bool okp(int a,int b){ return !a||!b||(a==1&&b==3)||(a==3&&b==1); }
// keep only the stops no neighbour improves on; via[i][k] = cells passed between stop k and stop k+1
void reduce(Model&m){ int N=m.N; m.via.assign(N+1,{}); for(int i=0;i<=N;i++){ auto C=m.cs[i]; int n=C.size(); bool cyc=i<N; auto le=[&](const vector<int>&a,const vector<int>&b){ for(size_t x=0;x<a.size();x++) if(!(a[x]==b[x]||a[x]==0||b[x]==2)) return false; return true; };
  vector<int> keep; for(int k=0;k<n;k++){ bool dom=false; for(int d=-1;d<=1;d+=2){ int q=k+d; if(cyc) q=(q+n)%n; else if(q<0||q>=n) continue; if(q!=k&&le(C[q],C[k])&&!(le(C[k],C[q])&&q>k)) dom=true; } if(!dom) keep.push_back(k); } if(keep.empty()) keep.push_back(0);
  if(!cyc){ if(keep[0]!=0) keep.insert(keep.begin(),0); if(keep.back()!=n-1) keep.push_back(n-1); }
  int K=keep.size(); vector<vector<int>> cs; vector<D> mid,lo,hi; for(int z=0;z<K;z++){ int k=keep[z]; cs.push_back(C[k]); mid.push_back(m.mid[i][k]); lo.push_back(m.lo[i][k]); hi.push_back(m.hi[i][k]); vector<vector<int>> v; if(cyc||z+1<K) for(int q=(k+1)%n;q!=keep[(z+1)%K];q=(q+1)%n) v.push_back(C[q]); m.via[i].push_back(v); }
  m.cs[i]=cs;m.mid[i]=mid;m.lo[i]=lo;m.hi[i]=hi;m.nc[i]=K; } }
bool solve(Model&m,Sol&s,vector<short>*keep=nullptr,long cap=3000000){ int N=m.N; long tot=1; static long mul[9]; for(int i=0;i<=N;i++){mul[i]=tot; tot*=m.nc[i];} if(tot>cap) return false; size_t NX=m.xs.size();
 vector<vector<vector<char>>> ok(N+1,vector<vector<char>>(N+1)),oe=ok; for(int i=0;i<=N;i++)for(int j=0;j<=N;j++) if(i!=j){ int ni=m.nc[i],nj=m.nc[j]; ok[i][j].assign(ni*nj,1); oe[i][j].assign(ni*nj,1); vector<int> sh; for(size_t x=0;x<NX;x++) if((m.xs[x].i==i&&m.xs[x].j==j)||(m.xs[x].i==j&&m.xs[x].j==i)) sh.push_back(x);
   for(int p=0;p<ni;p++)for(int q=0;q<nj;q++) for(int x:sh){ if(!okp(m.cs[i][p][x],m.cs[j][q][x])) ok[i][j][p*nj+q]=0; for(auto&w:m.via[i][p]) if(!okp(w[x],m.cs[j][q][x])) oe[i][j][p*nj+q]=0; } }
 vector<short> dist(tot,-1); vector<int> q; int c[9]; 
 function<void(int,long)> rec=[&](int i,long idx){ if(i==N){ for(int k=0;k<N;k++) if(!ok[k][N][c[k]*m.nc[N]+c[N]]) return; dist[idx]=0; q.push_back(idx); return;} for(c[i]=0;c[i]<m.nc[i];c[i]++){ bool g=true; for(int k=0;k<i&&g;k++) g=ok[k][i][c[k]*m.nc[i]+c[i]]; if(g) rec(i+1,idx+c[i]*mul[i]); } };
 c[N]=m.nc[N]-1; rec(0,c[N]*mul[N]);
 s.best=-1; long bi=-1; for(size_t h=0;h<q.size();h++){ long x=q[h]; int d=dist[x]; long y=x; for(int i=0;i<=N;i++){c[i]=y%m.nc[i]; y/=m.nc[i];}
   if(c[N]==0&&d>s.best){s.best=d;bi=x;}
   for(int i=0;i<=N;i++) for(int dir=-1;dir<=1;dir+=2){ int p=c[i],n=m.nc[i]; for(int st=1;st<n;st++){ int e; if(i<N){ e=dir>0?p:(p+n-1)%n; p=(p+dir+n)%n; } else { e=dir>0?p:p-1; p+=dir; if(p<0||p>=n) break; } bool g=true; for(int k=0;k<=N&&g;k++) if(k!=i) g=oe[i][k][e*m.nc[k]+c[k]]&&ok[i][k][p*m.nc[k]+c[k]]; if(!g) break; long z=x+(long)(p-c[i])*mul[i]; if(dist[z]<0){dist[z]=d+1;q.push_back(z);} } } }
 s.states=q.size(); if(bi>=0){ s.st.assign(N+1,0); long y=bi; for(int i=0;i<=N;i++){s.st[i]=y%m.nc[i]; y/=m.nc[i];} } if(keep) *keep=dist; return bi>=0; }
int main(int c,char**v){ int N=atoi(v[1]); int archmode=atoi(v[2]); D T=atof(v[3]); rg.seed(atoi(v[4])); int minb=atoi(v[5]); D sep=c>6?atof(v[6]):19; D Rlo=c>7?atof(v[7]):28,Rhi=c>8?atof(v[8]):44; D Llo=c>9?atof(v[9]):80,Lhi=c>10?atof(v[10]):210; int amax=c>11?atoi(v[11]):1; MA=c>12?atof(v[12]):48;
 auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();}; long nl=0,ns=0; int best=0; map<int,int> hist;

 int arch0=archmode; auto mkarm=[&](D R){ Arm b; b.L=U(Llo,Lhi); return b; };
 auto addarch=[&](Arm&b,D R){ D Lm=b.L*PI/180*R; if(Lm<HEAD+2*(CLR+RAMP)+10) return; D q=U(HEAD+CLR+RAMP+1,Lm-CLR-RAMP-5); for(D o:b.arch) if(fabs(o-q)<2*(CLR+RAMP)) return; if((int)b.arch.size()<amax) b.arch.push_back(q); };
 auto fix=[&](Arm&b,D R){ D Lm=b.L*PI/180*R; vector<D> k; for(D q:b.arch) if(q<Lm-CLR-RAMP-4) k.push_back(q); b.arch=k; };
 auto show=[&](const vector<Ring>&r,const vector<Arm>&a,Model&m,Sol&s){ printf("best %d states %ld | ",s.best,s.states); for(int i=0;i<N;i++) {printf("%.2f %.2f %.2f %.1f %.1f",r[i].x,r[i].y,r[i].R,a[i].L,m.mid[i][s.st[i]]); for(D q:a[i].arch) printf(" %.1f",q); printf(" ; ");} printf(" t=%.0f\n",el()); fflush(stdout); };

 struct P{D d,R,psi,x0,yt;}; int tmpl=atoi(getenv("TMPL")?getenv("TMPL"):"0"); HR=atof(getenv("HRAD")?getenv("HRAD"):"17");
 auto lay=[&](P p,vector<Ring>&r){ r.clear(); D ps=p.psi*PI/180; for(int i=0;i<N;i++){ D a=ps+2*PI*i/N; r.push_back({p.d*cos(a)-p.x0,p.d*sin(a),p.R}); } DX=-p.x0;DY=0; YT=p.yt; if(tmpl==0){HX=DX;HY=0; if(fabs(p.x0)<HR+WS/2+2) return false;} else {HX=0;HY=9999;} return true; };
 int RUNS=getenv("RUNS")?atoi(getenv("RUNS")):4; D per=T/RUNS; int gmax=0;
 for(int run=0;run<RUNS;run++){ vector<Ring> r; vector<X> xs; vector<Arm> a; D tend=per*(run+1); D cur=-1; Sol s; Model m; P p;
  auto score=[&](Sol&s){ return s.best+0.35*log2((D)max(1L,s.states)/2000.0)*(s.states<2000); };
  while(cur<0&&el()<tend){ p.R=U(Rlo,Rhi); p.d=U(p.R*1.05,Rb-p.R-W/2-2.6); if(p.d<p.R) continue; p.psi=U(0,360.0/N); p.x0=U(-60,60); p.yt=U(-10,70); if(!lay(p,r)) continue; if(!cross(r,xs,sep,MA)) continue; int nch=0; for(auto&x:xs) nch+=x.j==N; if(nch<3) continue; a.clear(); for(int i=0;i<N;i++){ a.push_back(mkarm(r[i].R)); for(int z=0;z<amax;z++) if(U(0,1)<arch0/10.0) addarch(a[i],r[i].R);} build(m,r,a,xs); reduce(m); if(solve(m,s)) cur=score(s); }
  D rb=cur; while(el()<tend){ D fr=(el()-per*run)/per; D Te=0.7*(1-fr)+0.05; auto p2=p; auto a2=a; int k=rg()%N; D u=U(0,1); if(u<.3){ D z=U(0,1)<.3?3:1; D w=U(0,1); if(w<.2) p2.R+=U(-z,z); else if(w<.4) p2.d+=U(-z,z); else if(w<.6) p2.psi+=U(-3*z,3*z); else if(w<.8) p2.x0+=U(-3*z,3*z); else p2.yt+=U(-5*z,5*z); if(p2.R<Rlo||p2.R>Rhi||p2.yt>80||p2.yt<-15) continue; } else if(u<.7||!amax){ a2[k].L+=U(-30,30); if(a2[k].L<Llo||a2[k].L>Lhi) continue; } else if(u<.87){ if(a2[k].arch.size()&&U(0,1)<.5) a2[k].arch.erase(a2[k].arch.begin()+rg()%a2[k].arch.size()); else addarch(a2[k],p2.R); } else if(a2[k].arch.size()){ D&q=a2[k].arch[rg()%a2[k].arch.size()]; q+=U(-10,10); if(q<HEAD+CLR+RAMP) continue; } bool bad=false; for(auto&b:a2){ fix(b,p2.R); if(b.arch.size()==2&&fabs(b.arch[0]-b.arch[1])<2*(CLR+RAMP)) bad=true;} if(bad) continue;
    vector<X> x2; vector<Ring> r2; if(!lay(p2,r2)||!cross(r2,x2,sep,MA)) continue; int nch=0; for(auto&x:x2) nch+=x.j==N; if(nch<3) continue; nl++; Model m2; build(m2,r2,a2,x2); reduce(m2); Sol s2; if(!solve(m2,s2)) continue; ns++; hist[s2.best]++; D sc=score(s2); if(sc>=cur||U(0,1)<exp((sc-cur)/Te)){ p=p2;r=r2;a=a2;xs=x2;cur=sc; if(cur>rb){rb=cur; if(s2.best>=minb&&s2.best>=gmax){gmax=s2.best; printf("d %.2f R %.2f psi %.2f x0 %.2f yt %.2f ",p.d,p.R,p.psi,p.x0,p.yt); show(r,a,m2,s2);} } } } }
 printf("layouts %ld solved %ld hist:",nl,ns); for(auto&h:hist) printf(" %d:%d",h.first,h.second); puts(""); }
