// Overhand. Knot test and clearances used by overhand.c. Run: included, not run
// Chain of S orthogonal arms; each arm has a 2-position swivel (0/180). Ends meet in middle of arm 0.
// Find length lists whose only closures are knotted, then BFS tie-ability with swept capsule collisions.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
#define MAXS 18
static uint64_t rs=88172645463325252ULL; static inline uint64_t rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static int S; static int ax[MAXS], len[MAXS], sg[MAXS];
typedef struct{double x[3];}V;
static double segd(V p1,V q1,V p2,V q2){ double d1[3],d2[3],r[3],a=0,e=0,f=0,c=0,b=0; for(int i=0;i<3;i++){d1[i]=q1.x[i]-p1.x[i];d2[i]=q2.x[i]-p2.x[i];r[i]=p1.x[i]-p2.x[i];} for(int i=0;i<3;i++){a+=d1[i]*d1[i];e+=d2[i]*d2[i];f+=d2[i]*r[i];c+=d1[i]*r[i];b+=d1[i]*d2[i];}
  double s,t,den=a*e-b*b; if(den>1e-9){s=(b*f-c*e)/den; if(s<0)s=0; if(s>1)s=1;} else s=0; t=(b*s+f)/e; if(t<0){t=0;s=-c/a;if(s<0)s=0;if(s>1)s=1;} else if(t>1){t=1;s=(b-c)/a;if(s<0)s=0;if(s>1)s=1;}
  double dd=0; for(int i=0;i<3;i++){double w=(p1.x[i]+d1[i]*s)-(p2.x[i]+d2[i]*t); dd+=w*w;} return sqrt(dd);}
// knot determinant via Fox colouring matrix
static int knotdet(V*v,int n){ // generic projection
  double R[3][3]={{0.8137,0.4698,-0.3420},{-0.4410,0.8826,0.1632},{0.3785,0.0180,0.9254}}; double P[64][3]; for(int i=0;i<n;i++)for(int k=0;k<3;k++){P[i][k]=0;for(int j=0;j<3;j++)P[i][k]+=R[k][j]*v[i].x[j];}
  typedef struct{int over,under;double tu,to;}C; C c[200];int m=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ if(j==i+1||(i==0&&j==n-1))continue; double*a=P[i],*b=P[(i+1)%n],*p=P[j],*q=P[(j+1)%n]; double ux=b[0]-a[0],uy=b[1]-a[1],wx=q[0]-p[0],wy=q[1]-p[1]; double den=ux*wy-uy*wx; if(fabs(den)<1e-12)continue; double s=((p[0]-a[0])*wy-(p[1]-a[1])*wx)/den,t=((p[0]-a[0])*uy-(p[1]-a[1])*ux)/den; if(s<=0||s>=1||t<=0||t>=1)continue; double zi=a[2]+s*(b[2]-a[2]),zj=p[2]+t*(q[2]-p[2]); if(zi>zj){c[m].over=i;c[m].to=s;c[m].under=j;c[m].tu=t;}else{c[m].over=j;c[m].to=t;c[m].under=i;c[m].tu=s;} m++; if(m>=100) return -1;}
  if(m<3) return 1; // arcs: sort undercrossings along knot
  double key[200]; int ord[200]; for(int i=0;i<m;i++){key[i]=c[i].under+c[i].tu;ord[i]=i;} for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(key[ord[j]]<key[ord[i]]){int t=ord[i];ord[i]=ord[j];ord[j]=t;}
  static double M[100][100]; memset(M,0,sizeof M); for(int r=0;r<m;r++){int i=ord[r]; int in=r, out=(r+1)%m; double ko=c[i].over+c[i].to; int arc=0; while(arc<m&&key[ord[arc]]<ko)arc++; arc%=m; M[r][in]+=1;M[r][out]+=1;M[r][arc]-=2;}
  int k=m-1; double det=1; for(int i=0;i<k;i++){int p=i;for(int j=i+1;j<k;j++)if(fabs(M[j][i])>fabs(M[p][i]))p=j; if(fabs(M[p][i])<1e-9)return 0; if(p!=i){for(int q=0;q<k;q++){double t=M[i][q];M[i][q]=M[p][q];M[p][q]=t;}det=-det;} det*=M[i][i]; for(int j=i+1;j<k;j++){double f=M[j][i]/M[i][i]; if(f!=0)for(int q=i;q<k;q++)M[j][q]-=f*M[i][q];}} return (int)lround(fabs(det)); }
static int signcount(int axis){ int L[MAXS],k=0; for(int i=0;i<S;i++)if(ax[i]==axis)L[k++]=len[i]; int c=0; for(int m=0;m<(1<<k);m++){int s=0;for(int i=0;i<k;i++)s+=(m>>i&1)?L[i]:-L[i]; if(!s)c++;} return c; }
static double RAD=0.85; // capsule radius in units (bar thickness ~1.6 units)
// chain state: bits flip for joints in arms 1..S-1 ; points: start mid arm0 -> ... -> end mid arm0
static void build(int st,V*p){ // p[0]=head, p[1..S]=corners, p[S+1]=tail ; signs from state bits: bit i-1 => sign of arm i relative to solved sign flips of following arms
  int s[MAXS]; for(int i=0;i<S;i++)s[i]=sg[i]; // flipping joint i reverses later arms perpendicular to arm i
  int endsg=sg[0]; for(int i=1;i<S;i++) if(st>>(i-1)&1){ for(int j=i+1;j<S;j++) if(ax[j]!=ax[i]) s[j]=-s[j]; if(ax[0]!=ax[i]) endsg=-endsg; }
  V c={{0,0,0}}; p[0]=c; double h=len[0]/2.0; c.x[ax[0]]+=s[0]*h; p[1]=c; for(int i=1;i<S;i++){c.x[ax[i]]+=s[i]*len[i]; p[i+1]=c;} c.x[ax[0]]+=endsg*h; p[S+1]=c; }
static int freeS(V*p){ for(int i=0;i<=S;i++)for(int j=i+2;j<=S;j++) { double d=segd(p[i],p[i+1],p[j],p[j+1]); if(i==0&&j==S){ if(d<1e-6) continue; /* ends touching = closed */ } if(d<2*RAD-1e-9) return 0;} return 1; }
static int sweep(V*p,int j,int dir){ // rotate points after joint in arm j about arm axis by 180
  V o=p[j]; double u[3],L=0; for(int k=0;k<3;k++){u[k]=p[j+1].x[k]-p[j].x[k];L+=fabs(u[k]);} for(int k=0;k<3;k++)u[k]/=L; V q[MAXS+2];
  for(int st=1;st<30;st++){ double th=dir*M_PI*st/30,c=cos(th),s=sin(th); for(int i=j+1;i<=S+1;i++){ double r[3],d=0; for(int k=0;k<3;k++){r[k]=p[i].x[k]-o.x[k];d+=r[k]*u[k];} double cr[3]={u[1]*r[2]-u[2]*r[1],u[2]*r[0]-u[0]*r[2],u[0]*r[1]-u[1]*r[0]}; for(int k=0;k<3;k++)q[i].x[k]=o.x[k]+r[k]*c+cr[k]*s+u[k]*d*(1-c);} 
    for(int i=0;i<j;i++)for(int m=j+1;m<=S;m++){ if(segd(p[i],p[i+1],q[m],q[m+1])<2*RAD-0.05) return 0; } 
    // arm j itself against moving parts beyond its neighbour, and fixed parts vs arm j are static
    for(int m=j+2;m<=S;m++) if(segd(p[j],p[j+1],q[m],q[m+1])<2*RAD-0.05) return 0; }
  return 1; }
int main(int argc,char**argv){ S=argc>1?atoi(argv[1]):12; int want=argc>2?atoi(argv[2]):3; int lo=2,hi=argc>3?atoi(argv[3]):7; double tmax=argc>4?atof(argv[4]):20; if(argc>5) rs^=strtoull(argv[5],0,10)*0x9E3779B97F4A7C15ULL; clock_t t0=clock(); long tries=0,simple=0; int found=0; long knots=0, uniqpart=0; int bestshow=0;
  while((double)(clock()-t0)/CLOCKS_PER_SEC<tmax && found<6){ tries++; // axis sequence
    int cnt[3]; int per=S/3, ex=S%3; int t=0; for(int k=0;k<3;k++)cnt[k]=per; for(int k=0;k<ex;k++)cnt[k]++; int ok=1; for(int i=0;i<S;i++){int a,g=0; do{a=rn()%3; if(++g>40){ok=0;break;}}while(cnt[a]==0||(i&&ax[i-1]==a)||(i==S-1&&ax[0]==a)); if(!ok)break; ax[i]=a;cnt[a]--; } if(!ok)continue;
    for(int k=0;k<3&&ok;k++){int idx[MAXS],m=0; for(int i=0;i<S;i++)if(ax[i]==k)idx[m++]=i; int s=0; for(int i=0;i<m-1;i++){len[idx[i]]=lo+rn()%(hi-lo+1); sg[idx[i]]=(rn()&1)?1:-1; s+=sg[idx[i]]*len[idx[i]];} int l=abs(s); if(l<lo||l>hi){ok=0;break;} len[idx[m-1]]=l; sg[idx[m-1]]=s>0?-1:1; } if(!ok)continue;
    if(len[0]<4) continue; V p[MAXS+2]; build(0,p); V v[MAXS]; for(int i=0;i<S;i++)v[i]=p[i+1]; // closed polygon vertices
    for(int i=0;i<S&&ok;i++)for(int j=i+2;j<S;j++){ if(i==0&&j==S-1)continue; if(segd(v[i],v[(i+1)%S],v[j],v[(j+1)%S])<2-1e-9){ok=0;break;} } if(!ok)continue; simple++;
    int d=knotdet(v,S); if(d!=want) continue; knots++; if(signcount(0)!=2||signcount(1)!=2||signcount(2)!=2) continue; uniqpart++;
    // BFS over flips
    int NS=1<<(S-1); static uint8_t fr[1<<17]; static int dist[1<<17]; static int q[1<<17]; int nf=0; for(int s=0;s<NS;s++){V z[MAXS+2];build(s,z);fr[s]=freeS(z);nf+=fr[s];dist[s]=-1;} int a=0,b=0; q[b++]=0;dist[0]=0; int closed=0; while(a<b){int s=q[a++]; V z[MAXS+2];build(s,z); for(int j=1;j<S;j++){int s2=s^(1<<(j-1)); if(!fr[s2]||dist[s2]>=0)continue; if(sweep(z,j,1)||sweep(z,j,-1)){dist[s2]=dist[s]+1;q[b++]=s2;}}}
    int far=0,farS=0; double ext=0; int extS=0; for(int s=0;s<NS;s++)if(dist[s]>=0){ if(dist[s]>far){far=dist[s];farS=s;} V z[MAXS+2];build(s,z); double e=0;for(int k=0;k<3;k++)e+=pow(z[S+1].x[k]-z[0].x[k],2); if(e>ext){ext=e;extS=s;} }
    // closures among all states
    int clos=0,closfree=0; for(int s=0;s<NS;s++){V z[MAXS+2];build(s,z); double e=0;for(int k=0;k<3;k++)e+=fabs(z[S+1].x[k]-z[0].x[k]); double dir=(z[1].x[ax[0]]-z[0].x[ax[0]])*(z[S+1].x[ax[0]]-z[S].x[ax[0]]); if(e<1e-6&&dir>0){clos++; closfree+=fr[s];}}
    if(b<100) { if(bestshow<3){bestshow++; printf("  (knot found but only %d states reachable from it)\n",b);} continue; }
    found++; double tot=0; int mn[3]={99,99,99},mx[3]={-99,-99,-99}; for(int i=0;i<S;i++){tot+=len[i]; for(int k=0;k<3;k++){if(v[i].x[k]<mn[k])mn[k]=v[i].x[k]; if(v[i].x[k]>mx[k])mx[k]=v[i].x[k];}} printf("det %d arms",d); for(int i=0;i<S;i++)printf(" %c%c%d",sg[i]>0?'+':'-',"xyz"[ax[i]],len[i]); printf("\n   total %g units, box %dx%dx%d | states %d, self-avoiding %d, reachable from knot %d, closures %d (free %d) | flips from knot to straightest shape %d, farthest %d\n",tot,mx[0]-mn[0],mx[1]-mn[1],mx[2]-mn[2],NS,nf,b,clos,closfree,dist[extS],far); }
  printf("S=%d want det %d: tries %ld simple %ld knots %ld with unique partitions %ld, shown %d (%.1fs)\n",S,want,tries,simple,knots,uniqpart,found,(double)(clock()-t0)/CLOCKS_PER_SEC); }
