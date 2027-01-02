// Three's a Crowd. Moves of one gear kit with real tooth outlines. Run: three_crowd_gears 000101100011001 100111111111111 100101010110101 0.3,0  (three tooth masks, backlash and extra distance)
// GAP TEETH with real tooth outlines. Three gears (N=15, module m) on a triangle, teeth missing by mask.
// A hand turns one gear in 0.5 degree steps; neighbours are pushed by contact; click springs pull untouched gears to the nearest rest.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <map>
#include <string>
#include <algorithm>
#include <ctime>
#include <cstdint>
using namespace std;
const double PI=acos(-1.0);
int N=15;double mod=2.4,back=0.35,add=1.0,ded=1.2,pa=25,cextra=0.2;
int SUB;double DEG=0.5;const int RNG=90;// +-45deg in half degrees
vector<uint8_t> tab; // [a+RNG][b+RNG]
double Rp,Ra,Rf,Rb,CD;
double half(double r){double phi=pa*PI/180;double inv=tan(phi)-phi;double t=(PI*mod/2-back)/2/Rp;double c=r<=Rb?1:Rb/r;double ph=acos(min(1.0,c));return t+inv-(tan(ph)-ph);}
bool inT(double x,double y){double r=hypot(x,y);if(r<Rf||r>Ra)return false;return fabs(atan2(y,x))<=half(r);}
void build(){Rp=mod*N/2;Ra=Rp+add*mod;Rf=Rp-ded*mod;Rb=Rp*cos(pa*PI/180);CD=2*Rp+cextra;
  vector<pair<double,double>> o;for(int s:{-1,1})for(double r=Rf;r<=Ra+1e-9;r+=0.15){double h=half(r);if(h<0)h=0;o.push_back({r*cos(s*h),r*sin(s*h)});}double h=half(Ra);if(h<0)h=0;for(int i=-4;i<=4;i++)o.push_back({Ra*cos(h*i/4),Ra*sin(h*i/4)});
  int W=2*RNG+1;tab.assign(W*W,0);for(int a=-RNG;a<=RNG;a++)for(int b=-RNG;b<=RNG;b++){double A=a*DEG*PI/180,B=b*DEG*PI/180;bool hit=false;
    // gear i at origin, tooth at angle A. gear j at (CD,0), tooth at angle PI + B.
    for(auto&p:o){double x=p.first*cos(A)-p.second*sin(A),y=p.first*sin(A)+p.second*cos(A);double X=x-CD,Y=y;double T=-(PI+B);double u=X*cos(T)-Y*sin(T),v=X*sin(T)+Y*cos(T);if(inT(u,v)){hit=true;break;}}
    if(!hit)for(auto&p:o){double T=PI+B;double x=p.first*cos(T)-p.second*sin(T)+CD,y=p.first*sin(T)+p.second*cos(T);double u=x*cos(-A)-y*sin(-A),v=x*sin(-A)+y*cos(-A);if(inT(u,v)){hit=true;break;}}
    tab[(a+RNG)*W+b+RNG]=hit;}}
struct Kit{vector<char> a[3];};
int TOT;// positions per turn
inline int wrap(int x){x%=TOT;if(x<0)x+=TOT;return x;}
bool hitpair(const Kit&K,int i,int ti,int j,int tj){// j=i+1 ; gear angles in half degrees; tooth k of gear at (k*24deg + t) measured from direction "next"; "prev" direction is +60deg
  int W=2*RNG+1;int P=SUB;int off=(int)lround(60/DEG);
  for(int k=0;k<N;k++)if(K.a[i][k]){int A=wrap(k*P+ti);if(A>TOT/2)A-=TOT;if(A<-RNG||A>RNG)continue;for(int l=0;l<N;l++)if(K.a[j][l]){int B=wrap(l*P+tj-off);if(B>TOT/2)B-=TOT;if(B<-RNG||B>RNG)continue;if(tab[(A+RNG)*W+B+RNG])return true;}}
  return false;}
struct Fast{vector<uint8_t> h[3];};
void mk(const Kit&K,Fast&F){ // full TOT x TOT pair tables via tooth convolution
  int W=2*RNG+1,off=(int)lround(60/DEG);for(int i=0;i<3;i++){int j=(i+1)%3;F.h[i].assign(TOT*TOT,0);
    for(int A=-RNG;A<=RNG;A++)for(int B=-RNG;B<=RNG;B++)if(tab[(A+RNG)*W+B+RNG]){for(int k=0;k<N;k++)if(K.a[i][k]){int ti=wrap(A-k*SUB);for(int l=0;l<N;l++)if(K.a[j][l]){int tj=wrap(B+off-l*SUB);F.h[i][ti*TOT+tj]=1;}}}}}
inline bool bad(const Fast&F,const int t[3],int x,int y){if((x+1)%3==y)return F.h[x][t[x]*TOT+t[y]];return F.h[y][t[y]*TOT+t[x]];}
int ambiguous;long frac[11];
// turn gear g by one full rest step in direction d from rest state p; out = new rest state; return 0 jam,1 ok
int step(const Fast&F,const int p[3],int g,int d,int out[3]){int t[3];for(int i=0;i<3;i++)t[i]=p[i]*SUB;int o1=(g+1)%3,o2=(g+2)%3;
  for(int s=0;s<SUB;s++){t[g]=wrap(t[g]+d);// push
    for(int it=0;it<40;it++){bool any=false;for(int o:{o1,o2}){if(bad(F,t,g,o)){t[o]=wrap(t[o]-d);any=true;}}
      if(bad(F,t,o1,o2)){ // neighbours clash with each other: the one being pushed passes it on: try moving either in the sense that frees it
        int sv1=t[o1],sv2=t[o2];bool fixed=false;for(int w=1;w<=3&&!fixed;w++)for(int q=0;q<4&&!fixed;q++){t[o1]=sv1;t[o2]=sv2;int o=q<2?o1:o2;int e=q&1?1:-1;t[o]=wrap(t[o]+e*w);if(!bad(F,t,o1,o2)&&!bad(F,t,g,o))fixed=true;}
        if(!fixed)return 0;any=true;}
      if(!any)break;if(it==39)return 0;}
    // springs
    for(int o:{o1,o2})for(int r=0;r<SUB;r++){int f=t[o]%SUB;if(f==0)break;if(f*2==SUB){int sv0=t[o];bool fb=true,ff=true;t[o]=wrap(sv0-1);if(bad(F,t,g,o)||bad(F,t,o1,o2))fb=false;t[o]=wrap(sv0+1);if(bad(F,t,g,o)||bad(F,t,o1,o2))ff=false;t[o]=sv0;if(fb&&ff)ambiguous++;break;}int e=f*2<SUB?-1:1;int sv=t[o];t[o]=wrap(t[o]+e);if(bad(F,t,g,o)||bad(F,t,o1,o2)){t[o]=sv;break;}}
  }
  for(int i=0;i<3;i++){int f=t[i]%SUB;if(f==0){out[i]=t[i]/SUB;continue;}double q=(double)f/SUB;frac[(int)(q*10)]++;if(q>0.35&&q<0.65){ambiguous++;}out[i]=(q<0.5?t[i]/SUB:t[i]/SUB+1)%N;
    }
  int z[3]={out[0]*SUB,out[1]*SUB,out[2]*SUB};if(bad(F,z,0,1)||bad(F,z,1,2)||bad(F,z,2,0))return 0;return 1;}

int main(int c,char**a){ // three masks then list of backlash,centre-extra pairs
  Kit K;for(int i=0;i<3;i++){K.a[i].clear();for(char*p=a[1+i];*p;p++)K.a[i].push_back(*p=='1');}
  SUB=48;TOT=N*SUB;vector<vector<int>> T;int S=N*N*N;
  double cfg[][4]={{0.35,0.2,1.0,25},{0.2,0.1,1.0,25},{0.5,0.2,1.0,25},{0.5,0.4,1.0,25},{0.7,0.3,1.0,25},{0.35,0.2,0.9,25},{0.35,0.2,1.0,20}};
  for(auto&q:cfg){back=q[0];cextra=q[1];add=q[2];pa=q[3];build();Fast F;mk(K,F);vector<int> nx(S*6,-2);vector<char> fw(S,0);vector<int> Q{0};fw[0]=1;int o[3];ambiguous=0;long leg=0;
    for(size_t i=0;i<Q.size();i++){int s=Q[i];int p[3]={s%N,s/N%N,s/N/N};for(int k=0;k<6;k++){nx[s*6+k]=-1;if(step(F,p,k/2,k&1?-1:1,o)){int v=o[0]+N*(o[1]+N*o[2]);nx[s*6+k]=v;leg++;if(!fw[v]){fw[v]=1;Q.push_back(v);}}}}
    vector<vector<pair<int,int>>> rv(S);for(int s:Q)for(int k=0;k<6;k++)if(nx[s*6+k]>=0)rv[nx[s*6+k]].push_back({s,k});
    vector<int> dist(S,-1);dist[0]=0;vector<int> cur{0},nxt;int L=0,far=0,fs=0,both=0;while(!cur.empty()){nxt.clear();L++;for(int k=0;k<6;k++){vector<int> st=cur;for(size_t i=0;i<st.size();i++)for(auto&r:rv[st[i]])if(r.second==k&&dist[r.first]<0){dist[r.first]=L;nxt.push_back(r.first);st.push_back(r.first);}}cur=nxt;}
    map<int,int> hist;for(int s:Q)if(dist[s]>=0){both++;hist[dist[s]]++;if(dist[s]>far){far=dist[s];fs=s;}}
    int diff=0;if(!T.empty())for(int z=0;z<S*6;z++)if(T[0][z]!=nx[z])diff++;T.push_back(nx);
    printf("backlash %.2f centre +%.2f addendum %.1f angle %.0f: states %d, farthest %d turns, legal clicks/state %.2f, stalls %d, table entries that differ from first %d\n",back,cextra,add,pa,both,far,(double)leg/Q.size(),ambiguous,diff);
    if(T.size()==1){printf("  turns histogram:");for(auto&h:hist)printf(" %d:%d",h.first,h.second);printf("\n");
      // print one shortest solution from the farthest state and how many gears move in each turn
      int s=fs;printf("  from (%d,%d,%d):",s%N,s/N%N,s/N/N);int pairs=0,turns=0;while(dist[s]>0){int bk=-1,be=0;int best=1e9;for(int k=0;k<6;k++){int v=s;for(int n=1;n<=N*2;n++){v=nx[v*6+k];if(v<0)break;if(dist[v]==dist[s]-1){if(n<best){best=n;bk=k;be=v;}break;}}}if(bk<0){printf(" ?");break;}int mv=0;for(int w=0,x=s,y=be;w<3;w++,x/=N,y/=N)if(x%N!=y%N)mv++;if(mv>1)pairs++;turns++;printf(" %c%c%d%s","ABC"[bk/2],bk&1?'-':'+',best,mv==1?"":mv==2?"*":"**");s=be;}printf("   (* = a neighbour came along) turns %d, with company %d\n",turns,pairs);}
  }}
