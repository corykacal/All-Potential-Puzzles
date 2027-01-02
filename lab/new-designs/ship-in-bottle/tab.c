#include <math.h>
#include <string.h>
#include "bfs.c"
/* bottle q: neck, hn, H, end, shoulder, k, then k waists (m, half, low) */
static double cap(const double*q,double X){ if(X<0)return 1e3; if(X>q[3])return -1e3; double t=(X-q[0])/q[4]; t=t<0?0:t>1?1:t; double c=q[1]+(q[2]-q[1])*sin(t*M_PI/2),e=(X-(q[3]-14))/14; if(e>0)c-=14*(1-sqrt(fmax(0,1-e*e)));
  for(int k=0;k<(int)q[5];k++){const double*d=q+6+3*k; double u=fabs(X-d[0])/d[1]; if(u<1)c-=(c-d[2])*(1+cos(M_PI*u))/2;} return c; }
static double ps(double x,double y,double ax,double ay,double bx,double by){double t=((x-ax)*(bx-ax)+(y-ay)*(by-ay))/((bx-ax)*(bx-ax)+(by-ay)*(by-ay)); t=t<0?0:t>1?1:t; return hypot(x-ax-t*(bx-ax),y-ay-t*(by-ay));}
static int cross(double ax,double ay,double bx,double by,double cx,double cy,double dx,double dy){
  double o1=(bx-ax)*(cy-ay)-(by-ay)*(cx-ax),o2=(bx-ax)*(dy-ay)-(by-ay)*(dx-ax),o3=(dx-cx)*(ay-cy)-(dy-cy)*(ax-cx),o4=(dx-cx)*(by-cy)-(dy-cy)*(bx-cx); return o1*o2<0&&o3*o4<0;}
/* the sail is a long oval: every point within w of the middle line from w to L-w. below it the bare pole, half width 2.5 */
double oval_gap(double pi,double Li,double wi,double ai,double pj,double Lj,double wj,double aj){
  double c=cos(ai),s=sin(ai),C=cos(aj),S=sin(aj),best=1e9; double r[2][3]={{wi+2,Li-wi,wi},{0,wi+2,2.5}},R[2][3]={{wj+2,Lj-wj,wj},{0,wj+2,2.5}};
  for(int u=0;u<2;u++)for(int v=0;v<2;v++){ double ax=pi+r[u][0]*c,ay=r[u][0]*s,bx=pi+r[u][1]*c,by=r[u][1]*s,cx=pj+R[v][0]*C,cy=R[v][0]*S,dx=pj+R[v][1]*C,dy=R[v][1]*S;
    double d=cross(ax,ay,bx,by,cx,cy,dx,dy)?0:fmin(fmin(ps(ax,ay,cx,cy,dx,dy),ps(bx,by,cx,cy,dx,dy)),fmin(ps(cx,cy,ax,ay,bx,by),ps(dx,dy,ax,ay,bx,by))); d-=r[u][2]+R[v][2]; if(d<best)best=d;} return best;}
double cap_(const double*q,double X){return cap(q,X);}
int tables(int n,const double*p,const double*L,const double*w,const int*pl,double S,const double*q,int X,double x0,double dx,int T,double clr,double gap,u8*wall,u8*hit){
  for(int i=0;i<n;i++)for(int x=0;x<X;x++)for(int a=0;a<T;a++){ double th=M_PI*a/(T-1),c=cos(th),s=sin(th),P=x0+x*dx+p[i]; int bad=(x0+x*dx+S>q[3]-1);
      for(int k=0;k<=8&&!bad;k++){double r=w[i]+2+(L[i]-2*w[i]-2)*k/8; if(r*s+w[i]+clr>1e9)break; 
        for(int m=0;m<=6&&!bad;m++){double f=M_PI*m/6; if(k<8&&m!=3&&m!=0&&m!=6)continue; double ox=w[i]*cos(f),oy=w[i]*sin(f); if(r*s+oy+clr>cap(q,P+r*c+ox))bad=1;} }
      wall[(i*X+x)*T+a]=bad; }
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int a=0;a<T;a++)for(int b=0;b<T;b++) hit[((i*n+j)*T+a)*T+b]= i!=j&&pl[i]==pl[j]&&oval_gap(p[i],L[i],w[i],M_PI*a/(T-1),p[j],L[j],w[j],M_PI*b/(T-1))<gap; return 0;}
