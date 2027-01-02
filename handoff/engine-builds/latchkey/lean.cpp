// A leaning key on whole plates. Built and fed by lean.js, which explains the test.
// A pose is (x, y, z, yaw, roll, pitch) on a grid. The key is the points of its real mesh, the plate an exact solid.
// Which of the 50 walls around it a pose would touch is worked out once and kept, so later plates go faster.
#include <bits/stdc++.h>
using namespace std;
typedef float F; typedef uint64_t Mask;
double U,T,H,SL,HO,RO,TI,yawStep,leanStep,leanMax,rim[9];int off,side; const double step=.5;      // grid step for x, y and z
int DX[4]={0,1,0,-1},DY[4]={1,0,-1,0};
struct Cluster{F c[3],r;int a,b;};
vector<array<F,3>>P;vector<Cluster>C;vector<array<F,9>>R;vector<Mask*>plane_;int NA,NL,NZ,turns_;F rest=0,wide_=0;

struct Plate{
  int N,E,ed,K;vector<int>from;double half;vector<int>slot,W[2];vector<Mask>around;vector<F>slab,rimIn;vector<char>nearRim;int TN;
  double mid(int i)const{return (i-(N-1)/2.)*U;}
  bool isSlot(int x,int y)const{return x>=0&&y>=0&&x<N&&y<N&&slot[y*N+x];}
  // How far outside the opening a point lies, negative inside it.
  double opening(double x,double y)const{double best=1e9;int cx=lround(x/U+(N-1)/2.),cy=lround(y/U+(N-1)/2.);
    for(int j=cy-1;j<=cy+1;j++)for(int i=cx-1;i<=cx+1;i++)if(isSlot(i,j))for(int k=0;k<2;k++){int a=i+DX[k],b=j+DY[k];if(!isSlot(a,b))continue;
      best=min(best,max(max(mid(i)-SL-x,x-mid(a)-SL),max(mid(j)-SL-y,y-mid(b)-SL)));}
    double ex=x-mid(E%N),ey=y-mid(E/N),a=ex*DX[ed]+ey*DY[ed],s=ex*DY[ed]-ey*DX[ed];
    return min(best,min(hypot(a,s)-RO,max(max(-a,a-TI),fabs(s)-HO)));}
  bool beside(int p)const{int x=p%N,y=p/N;return min(max(abs(x-E%N),abs(y-E/N)),max(abs(x-K%N),abs(y-K/N)))<=1;}
  void read(){int n;cin>>N>>half>>E>>ed>>K>>n;from.resize(n);for(auto&x:from)cin>>x;slot.resize(N*N);for(auto&x:slot)cin>>x;for(auto&w:W){w.resize(N*N);for(auto&x:w)cin>>x;}}
  // How deep a point lies inside the raised rim, seen from above. The rim is a round head and a foot that widens, less the
  // room inside it and the gate where the slot comes in. 0.25 mm is taken off all round for its rounded corners.
  double rimDepth(double x,double y)const{double ex=x-mid(E%N),ey=y-mid(E/N),a=ex*DX[ed]+ey*DY[ed],s=ex*DY[ed]-ey*DX[ed],as=fabs(s);
    double head=rim[0],room=rim[1],half_=rim[2],end=rim[3],a0=rim[4],s0=rim[5],a1=rim[6],s1=rim[7],k=(s1-s0)/(a1-a0);
    double out=max(head-hypot(a,s),min(min(a-a0,a1-a),(s0+k*(a-a0)-as)/sqrt(1+k*k))),in=max(room-hypot(a,s),min(min(a,end-a),half_-as));
    for(int d=0;d<4;d++)if(d!=ed&&isSlot(E%N+DX[d],E/N+DY[d])){double t=ex*DX[d]+ey*DY[d],c=fabs(ex*DY[d]-ey*DX[d]);in=max(in,min(t,half_-c));}
    return min(out,-in)-.25;}
  void prepare(){
    // The rim is tested by itself, so its squares are not walls here.
    nearRim.assign(N*N,0);for(int y=0;y<N;y++)for(int x=0;x<N;x++){int a=(x-E%N)*DX[ed]+(y-E/N)*DY[ed],s=abs((x-E%N)*DY[ed]-(y-E/N)*DX[ed]);if(a>=-1&&a<=2&&s<=1)W[1][y*N+x]=0;if(a>=-3&&a<=4&&s<=3)nearRim[y*N+x]=1;}
    around.assign(N*N,0);for(int y=0;y<N;y++)for(int x=0;x<N;x++)for(int f=0;f<2;f++)for(int j=-2;j<=2;j++)for(int i=-2;i<=2;i++){int a=x+i,b=y+j;if(a>=0&&b>=0&&a<N&&b<N&&W[f][b*N+a])around[y*N+x]|=Mask(1)<<(f*25+(j+2)*5+i+2);}
    TN=ceil(2*half*10);slab.resize((size_t)TN*TN);for(int j=0;j<TN;j++)for(int i=0;i<TN;i++){double x=-half+(i+.5)*.1,y=-half+(j+.5)*.1,cx=max(fabs(x)-half+6,0.),cy=max(fabs(y)-half+6,0.);slab[(size_t)j*TN+i]=hypot(cx,cy)>6?-1:opening(x,y);}
    rimIn.resize((size_t)TN*TN);for(int j=0;j<TN;j++)for(int i=0;i<TN;i++)rimIn[(size_t)j*TN+i]=rimDepth(-half+(i+.5)*.1,-half+(j+.5)*.1);}
  bool inRim(F x,F y,F k)const{int i=(x+half)*10,j=(y+half)*10;if(x<-half||y<-half||i>=TN||j>=TN)return false;return rimIn[(size_t)j*TN+i]>max(0.,k-(H-.8));}
  // Is a point inside the plate itself? Its edges carry a 0.4 mm chamfer.
  bool inside(F x,F y,F z)const{int i=(x+half)*10,j=(y+half)*10;if(x<-half||y<-half||i>=TN||j>=TN)return false;return slab[(size_t)j*TN+i]>max(0.,fabs(z)-T+.4);}
};
// One bit for each wall, front and back, five squares by five. Gives the first wall of `need` that the key touches, or 0.
// Every wall is taken alone, so the slit between two neighbours counts as open.
Mask touching(int ox,int oy,int z,int rot,Mask need){
  const auto&m=R[rot];F x=ox*step,y=oy*step,h=(z-NZ/2+.5)*step;
  for(auto&c:C){F cz=m[6]*c.c[0]+m[7]*c.c[1]+m[8]*c.c[2]+h,az=fabsf(cz);if(az-c.r>=T+H||az+c.r<=T)continue;
    F cx=m[0]*c.c[0]+m[1]*c.c[1]+m[2]*c.c[2]+x,cy=m[3]*c.c[0]+m[4]*c.c[1]+m[5]*c.c[2]+y;
    int i0=max(-2L,lroundf((cx-c.r)/U)),i1=min(2L,lroundf((cx+c.r)/U)),j0=max(-2L,lroundf((cy-c.r)/U)),j1=min(2L,lroundf((cy+c.r)/U));Mask over=0;
    for(int j=j0;j<=j1;j++)for(int i=i0;i<=i1;i++)over|=Mask(1)<<((j+2)*5+i+2);
    if(!(((cz+c.r>T?over<<25:0)|(cz-c.r<-T?over:0))&need))continue;
    for(int i=c.a;i<c.b;i++){auto&p=P[i];F d=m[6]*p[0]+m[7]*p[1]+m[8]*p[2]+h,k=fabsf(d)-T;if(k<0||k>=H)continue;
      F a=m[0]*p[0]+m[1]*p[1]+m[2]*p[2]+x,b=m[3]*p[0]+m[4]*p[1]+m[5]*p[2]+y;int u=lroundf(a/U),v=lroundf(b/U);if(abs(u)>2||abs(v)>2)continue;
      Mask bit=Mask(1)<<((d>0?25:0)+(v+2)*5+u+2);if(!(need&bit))continue;
      F cut=max(0.,k-(H-.8)),e=U/2-.2-cut,rr=max(.01,1.7-cut),q=e-rr;a=fabsf(a-u*(F)U);b=fabsf(b-v*(F)U);if(a>=e||b>=e||(a>q&&b>q&&hypotf(a-q,b-q)>=rr))continue;
      return bit;}}
  return 0;}
void run(Plate&B,double budget){
  const int N=B.N;auto t0=chrono::steady_clock::now();auto seconds=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  // places for the shaft's middle
  vector<array<int,2>>XY;int S=ceil(B.half/step)*2+2;vector<int>look(S*S,-1);auto X=[&](int i){return (i-S/2)*step;};
  double keep=0;for(auto&p:P)if(fabs(p[2])<2)keep=max(keep,(double)p[1]);
  for(int j=0;j<S;j++)for(int i=0;i<S;i++)if(B.opening(X(i),X(j))<-(keep-.6)){look[j*S+i]=XY.size();XY.push_back({i,j});}
  size_t total=XY.size()*(size_t)NZ*turns_;vector<bool>known(total);long tests=0,freeN=0,out=0;
  auto sq=[&](double x){return (int)lround(x/U+(N-1)/2.);};
  auto hit=[&](int q,int z,int rot){tests++;double wx=X(XY[q][0]),wy=X(XY[q][1]);int sx=sq(wx),sy=sq(wy),ox=lround((wx-B.mid(sx))/step)+off,oy=lround((wy-B.mid(sy))/step)+off;
    Mask*&pl=plane_[((size_t)oy*side+ox)*NZ+z];if(!pl)pl=(Mask*)calloc(2*turns_,sizeof(Mask));
    // Two words for each pose: walls it is known to touch, and walls it is known to miss.
    Mask&touch=pl[2*rot],&miss=pl[2*rot+1],near=B.around[sy*N+sx];if(touch&near)return true;
    const auto&m=R[rot];F x=wx,y=wy,h=(z-NZ/2+.5)*step;
    // Clusters are sorted by their height on the shaft. Past this height none can dip into the plate at this tilt.
    F far_=(T+rest+fabsf(h)+wide_*sqrtf(max(0.f,1-m[8]*m[8])))/m[8];
    for(auto&c:C){if(fabsf(c.c[2])>far_)break;F cz=m[6]*c.c[0]+m[7]*c.c[1]+m[8]*c.c[2]+h;if(fabsf(cz)-c.r>=T)continue;
      for(int i=c.a;i<c.b;i++){auto&p=P[i];F d=m[6]*p[0]+m[7]*p[1]+m[8]*p[2]+h;if(fabsf(d)>=T)continue;if(B.inside(m[0]*p[0]+m[1]*p[1]+m[2]*p[2]+x,m[3]*p[0]+m[4]*p[1]+m[5]*p[2]+y,d))return true;}}
    if(B.nearRim[sy*N+sx])for(auto&c:C){F cz=m[6]*c.c[0]+m[7]*c.c[1]+m[8]*c.c[2]+h;if(cz-c.r>=T+H||cz+c.r<=T)continue;
      for(int i=c.a;i<c.b;i++){auto&p=P[i];F k=m[6]*p[0]+m[7]*p[1]+m[8]*p[2]+h-T;if(k<0||k>=H)continue;if(B.inRim(m[0]*p[0]+m[1]*p[1]+m[2]*p[2]+x,m[3]*p[0]+m[4]*p[1]+m[5]*p[2]+y,k))return true;}}
    Mask need=near&~miss;if(!need)return false;Mask bit=touching(ox-off,oy-off,z,rot,need);if(bit)touch|=bit;else miss|=need;
    return bit!=0;};
  auto id=[&](int q,int z,int a,int r,int p){return ((((size_t)q*NZ+z)*NA+a)*NL+r)*NL+p;};int quarter=NA/4,L=NL/2;
  // In or out is told by the height of the middle of the arm, because a tilted key can have its arm up and its middle down.
  auto cell=[&](int q,int z,int a,int r,int p){return ((sq(X(XY[q][1]))*N+sq(X(XY[q][0])))*4+((a+quarter/2)/quarter)%4)*2+((z-NZ/2+.5)*step+U*R[(a*NL+r)*NL+p][6]<0?1:0);};
  // It starts at the keyhole. Every small step can be undone, so the steps from there to a stop are the steps from that stop to the keyhole.
  deque<pair<size_t,int>>Q;double lean=0;map<int,array<double,3>>far;map<int,int>first;bool cut=false;
  for(int st:B.from){int sx=(st>>3)%N,sy=(st>>3)/N,q0=look[(int)lround(B.mid(sy)/step+S/2)*S+(int)lround(B.mid(sx)/step+S/2)],z0=(st&1)?NZ/2-1-(int)(H/2/step):NZ/2+(int)(H/2/step),a0=(st>>1&3)*quarter;
    if(q0<0||hit(q0,z0,(a0*NL+L)*NL+L)){puts("{\"error\":\"the start is blocked\"}");fflush(stdout);return;}Q.push_back({id(q0,z0,a0,L,L),0});}
  while(!Q.empty()){auto[u,n]=Q.front();Q.pop_front();bool settled=n<0;if(settled)n=-n-1;else{if(known[u])continue;known[u]=true;}
    size_t w=u;int p=w%NL;w/=NL;int r=w%NL;w/=NL;int a=w%NA;w/=NA;int z=w%NZ,q=w/NZ;if(hit(q,z,(a*NL+r)*NL+p))continue;
    freeN++;int c=cell(q,z,a,r,p),sqr=c>>3;double l=leanStep*max(abs(r-L),abs(p-L)),h=(z-NZ/2+.5)*step;lean=max(lean,l);
    // Once it is lifted out through the keyhole the key has won, so it stops there. A key that tips its nose up can be
    // fished out while its middle is still over a square next to the keyhole, which skips no more than the last slide.
    if(h>H/2+2.5&&B.beside(sqr)){out++;continue;}
    auto&f=far[sqr];f[0]=max(f[0],h);f[1]=max(f[1],-h);f[2]=max(f[2],l);
    if((freeN&65535)==0&&seconds()>budget){cut=true;break;}
    // standing nearly upright at a stop
    if(abs(r-L)<=1&&abs(p-L)<=1&&(a%quarter<=1||a%quarter>=quarter-1)&&fabs(X(XY[q][0])-B.mid(sqr%N))<1&&fabs(X(XY[q][1])-B.mid(sqr/N))<1&&fabs(h)>1.5&&!first.count(c))first[c]=n;
    auto go=[&](int q,int z,int a,int r,int p){if(q<0||z<0||z>=NZ||r<0||r>=NL||p<0||p>=NL)return;size_t v=id(q,z,a,r,p);if(known[v])return;if(cell(q,z,a,r,p)==c){known[v]=true;Q.push_front({v,-n-1});}else Q.push_back({v,n+1});};
    int i=XY[q][0],j=XY[q][1];if(i>0)go(look[j*S+i-1],z,a,r,p);if(i<S-1)go(look[j*S+i+1],z,a,r,p);if(j>0)go(look[(j-1)*S+i],z,a,r,p);if(j<S-1)go(look[(j+1)*S+i],z,a,r,p);
    go(q,z-1,a,r,p);go(q,z+1,a,r,p);go(q,z,(a+1)%NA,r,p);go(q,z,(a+NA-1)%NA,r,p);go(q,z,a,r-1,p);go(q,z,a,r+1,p);go(q,z,a,r,p-1);go(q,z,a,r,p+1);}
  printf("{\"finished\":%s,\"lean\":%.0f,\"poses\":%ld,\"tests\":%ld,\"points\":%zu,\"seconds\":%.1f,\"stops\":{",cut?"false":"true",lean,freeN,tests,P.size(),seconds());
  bool f=true;for(auto&[c,n]:first){printf("%s\"%d\":%d",f?"":",",c,n);f=false;}printf("},\"range\":{");f=true;for(auto&[q,h]:far){printf("%s\"%d\":[%.1f,%.1f,%.0f]",f?"":",",q,h[0],h[1],h[2]);f=false;}puts("}}");fflush(stdout);}
int main(){
  int np;double budget;cin>>U>>T>>H>>SL>>HO>>RO>>TI;for(int i=0;i<8;i++)cin>>rim[i];off=lround(U/2/step);side=2*off+1;cin>>yawStep>>leanStep>>leanMax>>budget>>np;P.resize(np);for(auto&p:P)cin>>p[0]>>p[1]>>p[2];
  // points in clusters of 5 mm
  {map<array<int,3>,vector<array<F,3>>>m;for(auto&p:P)m[{(int)floor(p[0]/5),(int)floor(p[1]/5),(int)floor(p[2]/5)}].push_back(p);P.clear();
    for(auto&[k,v]:m){Cluster c;c.a=P.size();c.r=0;for(int i=0;i<3;i++){F lo=1e9,hi=-1e9;for(auto&p:v)lo=min(lo,p[i]),hi=max(hi,p[i]);c.c[i]=(lo+hi)/2;}for(auto&p:v){c.r=max(c.r,(F)hypot(hypot(p[0]-c.c[0],p[1]-c.c[1]),p[2]-c.c[2]));P.push_back(p);}c.b=P.size();C.push_back(c);rest=max(rest,c.r);wide_=max(wide_,(F)hypot(c.c[0],c.c[1]));}
    sort(C.begin(),C.end(),[](auto&a,auto&b){return fabs(a.c[2])<fabs(b.c[2]);});}
  NA=lround(360/yawStep);NL=2*(int)floor(leanMax/leanStep)+1;NZ=2*(int)ceil((2*T+H+2.25)/step);turns_=NA*NL*NL;R.resize(turns_);plane_.assign((size_t)side*side*NZ,nullptr);const double D=M_PI/180;
  for(int a=0;a<NA;a++)for(int r=0;r<NL;r++)for(int p=0;p<NL;p++){double t=a*yawStep*D,ro=(r-NL/2)*leanStep*D,pi=(p-NL/2)*leanStep*D,ct=sin(t),sn=cos(t);   // yaw 0 points up the board, clockwise
    // axes: along the arm, across, up. Roll about the arm, pitch about across.
    double cr=cos(ro),sr=sin(ro),cp=cos(pi),sp=sin(pi),A[3][3]={{cp,sp*sr,sp*cr},{0,cr,-sr},{-sp,cp*sr,cp*cr}},B[3][3]={{ct,sn,0},{sn,-ct,0},{0,0,1}};
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){double s=0;for(int k=0;k<3;k++)s+=B[i][k]*A[k][j];R[(a*NL+r)*NL+p][i*3+j]=s;}}
  int count;cin>>count;while(count--){Plate B;B.read();B.prepare();run(B,budget);}}
