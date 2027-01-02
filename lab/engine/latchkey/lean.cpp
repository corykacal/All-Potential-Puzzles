// A leaning key on a whole plate. Built and fed by lean.js, which explains the test.
// A pose is (x, y, z, yaw, roll, pitch) on a grid. The key is the points of its real mesh, the plate an exact solid.
#include <bits/stdc++.h>
using namespace std;
typedef float F; int N,E,ed,K,st; double U,T,H,SL,HO,RO,TI,half_; vector<int> slotv,W[2]; double yawStep,leanStep,leanMax,xyStep=.5,zStep=.5;
int DX[4]={0,1,0,-1},DY[4]={1,0,-1,0};
double mid(int i){return (i-(N-1)/2.)*U;}
bool isSlot(int x,int y){return x>=0&&y>=0&&x<N&&y<N&&slotv[y*N+x];}
// Distance a point would have to move outward from the opening, negative inside it.
double opening(double x,double y){double best=1e9;int cx=lround(x/U+(N-1)/2.),cy=lround(y/U+(N-1)/2.);
  for(int j=cy-1;j<=cy+1;j++)for(int i=cx-1;i<=cx+1;i++)if(isSlot(i,j))for(int k=0;k<2;k++){int a=i+DX[k],b=j+DY[k];if(!isSlot(a,b))continue;double x0=mid(i)-SL,x1=mid(a)+SL,y0=mid(j)-SL,y1=mid(b)+SL;best=min(best,max(max(x0-x,x-x1),max(y0-y,y-y1)));}
  double ex=x-mid(E%N),ey=y-mid(E/N),a=ex*DX[ed]+ey*DY[ed],s=ex*DY[ed]-ey*DX[ed];best=min(best,hypot(a,s)-RO);best=min(best,max(max(-a,a-TI),fabs(s)-HO));return best;}
bool wallAt(int f,int x,int y){return x>=0&&y>=0&&x<N&&y<N&&W[f][y*N+x];}
bool solid(double x,double y,double z){double h=fabs(z);
  if(h<T){if(fabs(x)>half_||fabs(y)>half_)return false;double cx=max(fabs(x)-half_+6,0.),cy=max(fabs(y)-half_+6,0.);if(hypot(cx,cy)>6)return false;return opening(x,y)>max(0.,h-T+.4);}
  h-=T;if(h>=H)return false;int f=z>0,i=lround(x/U+(N-1)/2.),j=lround(y/U+(N-1)/2.);if(!wallAt(f,i,j))return false;
  double u=x-mid(i),v=y-mid(j);int su=u>0?1:-1,sv=v>0?1:-1;double k=max(0.,h-(H-.8)),e=4.8-k;bool nu=wallAt(f,i+su,j),nv=wallAt(f,i,j+sv);u=fabs(u);v=fabs(v);
  if(!nu&&u>=e)return false;if(!nv&&v>=e)return false;if(!nu&&!nv){double R=max(.01,1.7-k),q=e-R;if(u>q&&v>q&&hypot(u-q,v-q)>=R)return false;}return true;}
// The same solid from tables 0.1 mm apart: how far inside plate or wall a point lies.
vector<float>slab,wall[2];int TN;double tx;inline bool inside(F x,F y,F z){F h=fabsf(z);if(h>=T+H)return false;int i=(x-tx)*10,j=(y-tx)*10;if(x<tx||y<tx||i>=TN||j>=TN)return false;size_t k=(size_t)j*TN+i;if(h<T)return slab[k]>max(0.,h-T+.4);return wall[z>0][k]>max(0.,h-T-(H-.8));}
void tables(){tx=-half_;TN=ceil(2*half_*10);slab.resize((size_t)TN*TN);for(int f=0;f<2;f++)wall[f].assign((size_t)TN*TN,-1);for(int j=0;j<TN;j++)for(int i=0;i<TN;i++){double x=tx+(i+.5)*.1,y=tx+(j+.5)*.1;double cx=max(fabs(x)-half_+6,0.),cy=max(fabs(y)-half_+6,0.);slab[(size_t)j*TN+i]=hypot(cx,cy)>6?-1:opening(x,y);
  for(int f=0;f<2;f++){int lo=-1;if(solid(x,y,(f?1:-1)*(T+.01))){lo=0;for(int k=1;k<=8;k++)if(solid(x,y,(f?1:-1)*(T+H-.8+k*.1-1e-6)))lo=k;else break;wall[f][(size_t)j*TN+i]=lo>=8?9:lo*.1+1e-4;}}}}
struct Cl{F c[3],r;int a,b;};vector<array<F,3>>P;vector<Cl>C;
// How far the nearest plastic is, on a 0.5 mm grid, so that far points need no exact test.
const double G=.5;int GX,GZ;vector<unsigned char>dist;double ox,oz;
void field(){ox=-half_-3;oz=-9;GX=ceil((2*half_+6)/G);GZ=ceil(18/G);vector<float>d((size_t)GX*GX*GZ);auto id=[&](int i,int j,int k){return((size_t)k*GX+j)*GX+i;};
  for(int k=0;k<GZ;k++)for(int j=0;j<GX;j++)for(int i=0;i<GX;i++)d[id(i,j,k)]=solid(ox+(i+.5)*G,ox+(j+.5)*G,oz+(k+.5)*G)?0:1e6;
  auto pass=[&](int n,function<float&(int)>f){static vector<float>g;static vector<int>v;static vector<double>z;g.resize(n);v.resize(n);z.resize(n+1);for(int i=0;i<n;i++)g[i]=f(i);int k=0;v[0]=0;z[0]=-1e20;z[1]=1e20;for(int q=1;q<n;q++){double s;while(true){int p=v[k];s=((g[q]+(double)q*q)-(g[p]+(double)p*p))/(2.*q-2*p);if(s<=z[k]&&k>0)k--;else break;}k++;v[k]=q;z[k]=s;z[k+1]=1e20;}k=0;for(int q=0;q<n;q++){while(z[k+1]<q)k++;int p=v[k];f(q)=(double)(q-p)*(q-p)+g[p];}};
  for(int k=0;k<GZ;k++)for(int j=0;j<GX;j++)pass(GX,[&](int i)->float&{return d[id(i,j,k)];});for(int k=0;k<GZ;k++)for(int i=0;i<GX;i++)pass(GX,[&](int j)->float&{return d[id(i,j,k)];});for(int j=0;j<GX;j++)for(int i=0;i<GX;i++)pass(GZ,[&](int k)->float&{return d[id(i,j,k)];});
  dist.resize(d.size());for(size_t i=0;i<d.size();i++)dist[i]=min(255.,sqrt(d[i])*G*10);}
inline double near(F x,F y,F z){int i=(x-ox)/G,j=(y-ox)/G,k=(z-oz)/G;if(x<ox||y<ox||z<oz||i>=GX||j>=GX||k>=GZ)return 1;return dist[((size_t)k*GX+j)*GX+i]*.1-.87;}
int main(){cin>>N>>U>>T>>H>>SL>>HO>>RO>>TI>>half_>>E>>ed>>K>>st>>yawStep>>leanStep>>leanMax;slotv.resize(N*N);for(auto&x:slotv)cin>>x;for(int f=0;f<2;f++){W[f].resize(N*N);for(auto&x:W[f])cin>>x;}slotv[K]=slotv[K];
  int np;cin>>np;P.resize(np);for(auto&p:P)cin>>p[0]>>p[1]>>p[2];double budget;cin>>budget;
  // points in clusters of 3 mm
  {map<array<int,3>,vector<array<F,3>>>m;for(auto&p:P)m[{(int)floor(p[0]/3),(int)floor(p[1]/3),(int)floor(p[2]/3)}].push_back(p);P.clear();vector<pair<double,Cl>>o;for(auto&[k,v]:m){Cl c;c.a=P.size();for(int i=0;i<3;i++){F lo=1e9,hi=-1e9;for(auto&p:v)lo=min(lo,p[i]),hi=max(hi,p[i]);c.c[i]=(lo+hi)/2;}c.r=0;for(auto&p:v){c.r=max(c.r,(F)hypot(hypot(p[0]-c.c[0],p[1]-c.c[1]),p[2]-c.c[2]));P.push_back(p);}c.b=P.size();o.push_back({-(c.c[0]-fabs(c.c[2])*.2),c});}sort(o.begin(),o.end(),[](auto&a,auto&b){return a.first<b.first;});for(auto&x:o)C.push_back(x.second);}
  field();tables();int NA=lround(360/yawStep),NL=2*(int)floor(leanMax/leanStep)+1,NZ=2*(int)ceil((2*T+H+2.25)/zStep);
  // places for the shaft's middle
  vector<array<int,2>>XY;int S=ceil((half_)/xyStep)*2+2;vector<int>look(S*S,-1);auto X=[&](int i){return (i-S/2)*xyStep;};double keep=-1e9;for(auto&p:P)if(fabs(p[2])<2)keep=max(keep,(double)p[1]);
  for(int j=0;j<S;j++)for(int i=0;i<S;i++)if(opening(X(i),X(j))<-(keep-.6)){look[j*S+i]=XY.size();XY.push_back({i,j});}
  size_t per=(size_t)NZ*NA*NL*NL,total=XY.size()*per;vector<bool>known(total);vector<array<F,9>>M(NA*NL*NL);double D=M_PI/180;
  for(int a=0;a<NA;a++)for(int r=0;r<NL;r++)for(int p=0;p<NL;p++){double t=a*yawStep*D,ro=(r-NL/2)*leanStep*D,pi=(p-NL/2)*leanStep*D,ct=sin(t),sn=cos(t);/* yaw 0 points up the board, clockwise */
    // axes: along the arm, across, up. roll about the arm, pitch about across.
    double cr=cos(ro),sr=sin(ro),cp=cos(pi),sp=sin(pi);double R[3][3]={{cp,sp*sr,sp*cr},{0,cr,-sr},{-sp,cp*sr,cp*cr}};double B[3][3]={{ct,sn,0},{sn,-ct,0},{0,0,1}};auto&m=M[(a*NL+r)*NL+p];for(int i=0;i<3;i++)for(int j=0;j<3;j++){double s=0;for(int k=0;k<3;k++)s+=B[i][k]*R[k][j];m[i*3+j]=s;}}
  long tests=0,freeN=0,out=0;auto hit=[&](int q,int z,int rot){tests++;const auto&m=M[rot];F x=X(XY[q][0]),y=X(XY[q][1]),h=(z-NZ/2+.5)*zStep;for(auto&c:C){F cx=m[0]*c.c[0]+m[1]*c.c[1]+m[2]*c.c[2]+x,cy=m[3]*c.c[0]+m[4]*c.c[1]+m[5]*c.c[2]+y,cz=m[6]*c.c[0]+m[7]*c.c[1]+m[8]*c.c[2]+h;if(near(cx,cy,cz)>c.r)continue;
      for(int i=c.a;i<c.b;i++){auto&p=P[i];F a=m[0]*p[0]+m[1]*p[1]+m[2]*p[2]+x,b=m[3]*p[0]+m[4]*p[1]+m[5]*p[2]+y,d=m[6]*p[0]+m[7]*p[1]+m[8]*p[2]+h;if(inside(a,b,d))return true;}}return false;};
  auto id=[&](int q,int z,int a,int r,int p){return ((((size_t)q*NZ+z)*NA+a)*NL+r)*NL+p;};
  auto sq=[&](double x){return (int)lround(x/U+(N-1)/2.);};int quarter=NA/4;
  // In or out is told by the height of the middle of the arm, because a tilted key can have its arm up and its middle down.
  auto cell=[&](int q,int z,int a,int r,int p){return (((sq(X(XY[q][1]))*N+sq(X(XY[q][0])))*4+((a+quarter/2)/quarter)%4)*2+((z-NZ/2+.5)*zStep+U*M[(a*NL+r)*NL+p][6]<0?1:0));};
  auto pl=[&](int s){int i=lround(mid((s>>3)%N)/xyStep+S/2),j=lround(mid((s>>3)/N)/xyStep+S/2);return look[j*S+i];};
  int q0=pl(st);if(q0<0){printf("no start\n");return 1;}int z0=(st&1)?NZ/2-1-(int)(H/2/zStep):NZ/2+(int)(H/2/zStep),a0=(st>>1&3)*quarter,L=NL/2;if(hit(q0,z0,(a0*NL+L)*NL+L)){printf("the start is blocked\n");return 1;}
  deque<pair<size_t,int>>Q;Q.push_back({id(q0,z0,a0,L,L),0});int goal=-1;double lean=0;map<int,array<double,3>>far;map<int,int>first;auto t0=chrono::steady_clock::now();bool cut=false;
  while(!Q.empty()){auto[u,n]=Q.front();Q.pop_front();size_t w=u;int p=w%NL;w/=NL;int r=w%NL;w/=NL;int a=w%NA;w/=NA;int z=w%NZ;int q=w/NZ;
    if(known[u])continue;known[u]=true;if(hit(q,z,(a*NL+r)*NL+p))continue;freeN++;int c=cell(q,z,a,r,p);{double l=leanStep*max(abs(r-L),abs(p-L)),h=(z-NZ/2+.5)*zStep;lean=max(lean,l);/* Once it is lifted out over the keyhole the key has won, so it stops there. */if(h>H/2+2.5&&((c>>3)==E||(c>>3)==K)){out++;continue;}auto&f=far[c>>3];f[0]=max(f[0],h);f[1]=max(f[1],-h);f[2]=max(f[2],l);}
    if((freeN&65535)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>budget){cut=true;break;}
    // standing nearly upright at a stop
    if(abs(r-L)<=1&&abs(p-L)<=1&&(a%quarter<=1||a%quarter>=quarter-1)&&fabs(X(XY[q][0])-mid(sq(X(XY[q][0]))))<1&&fabs(X(XY[q][1])-mid(sq(X(XY[q][1]))))<1&&fabs(z-NZ/2+.5)*zStep>1.5){if(!first.count(c))first[c]=n;int pp=c>>3,d=c>>1&3;if(goal<0&&((pp==E&&d==ed)||(pp==K&&d==(ed+2)%4)))goal=n;}
    auto go=[&](int q,int z,int a,int r,int p){if(q<0||z<0||z>=NZ||r<0||r>=NL||p<0||p>=NL)return;size_t v=id(q,z,a,r,p);if(known[v])return;int m=cell(q,z,a,r,p)==c?0:1;if(m)Q.push_back({v,n+1});else Q.push_front({v,n});};
    int i=XY[q][0],j=XY[q][1];if(i>0)go(look[j*S+i-1],z,a,r,p);if(i<S-1)go(look[j*S+i+1],z,a,r,p);if(j>0)go(look[(j-1)*S+i],z,a,r,p);if(j<S-1)go(look[(j+1)*S+i],z,a,r,p);go(q,z-1,a,r,p);go(q,z+1,a,r,p);go(q,z,(a+1)%NA,r,p);go(q,z,(a+NA-1)%NA,r,p);go(q,z,a,r-1,p);go(q,z,a,r+1,p);go(q,z,a,r,p-1);go(q,z,a,r,p+1);}
  printf("{\"finished\":%s,\"steps\":%d,\"lean\":%.0f,\"poses\":%ld,\"tests\":%ld,\"points\":%d,\"seconds\":%.1f,\"stops\":{",cut?"false":"true",goal,lean,freeN,tests,np,chrono::duration<double>(chrono::steady_clock::now()-t0).count());bool f=true;for(auto&[c,n]:first){printf("%s\"%d\":%d",f?"":",",c,n);f=false;}printf("},\"range\":{");f=true;for(auto&[q,h]:far){printf("%s\"%d\":[%.1f,%.1f,%.0f]",f?"":",",q,h[0],h[1],h[2]);f=false;}printf("}}\n");}
