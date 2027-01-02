// Turncoat. Sweeps every swing with the two-pivot link, studs and chamfers. Run: turncoat_swing "4 8 10 11 9 5 1 3 7 6 2 0" 11110130113 02220220202 1 15  (cells, hinges, goal, studs, seconds)
// TURNCOAT with the joint that would be printed: captive link, two pivots 7 mm apart (3.5 mm in from both faces),
// 22 mm cubes inset 0.175 mm per face, 3.5 mm 45-degree chamfers, 3 mm 45-degree studs (11 mm base) and pits with 0.3 mm clearance.
// Weighted A* over hinge settings {shut, first pivot open, second pivot open, flipped}; every quarter swing is swept in 3-degree steps.
// args: "cells" "hinges" "goal" studs(0/1) seconds
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define N 12
typedef struct{double m[3][3],t[3];}T;
static double H=12,INS=0.175,CH=3.5,PV=3.5,SH=3.0,SB=4.0,CL=0.3; static double h;
static double C[N][3],PA[N][3],PB[N][3]; static int hax[N],hdir[N],goal[N]; static T J[N][4],Ji[N][4];
static T mulT(const T*a,const T*b){T r;for(int i=0;i<3;i++){r.t[i]=a->t[i];for(int k=0;k<3;k++)r.t[i]+=a->m[i][k]*b->t[k];for(int j=0;j<3;j++){r.m[i][j]=0;for(int k=0;k<3;k++)r.m[i][j]+=a->m[i][k]*b->m[k][j];}}return r;}
static T inv(const T*a){T r;for(int i=0;i<3;i++){r.t[i]=0;for(int j=0;j<3;j++){r.m[i][j]=a->m[j][i];r.t[i]-=a->m[j][i]*a->t[j];}}return r;}
static T rot(const double*p,int e,double th){T r;memset(&r,0,sizeof r);int b=(e+1)%3,c=(e+2)%3;double co=cos(th),si=sin(th);r.m[e][e]=1;r.m[b][b]=co;r.m[b][c]=-si;r.m[c][b]=si;r.m[c][c]=co;for(int i=0;i<3;i++){r.t[i]=p[i];for(int k=0;k<3;k++)r.t[i]-=r.m[i][k]*p[k];}return r;}
static T joint(int i,double fa,double fb){T a=rot(PA[i],hax[i],hdir[i]*fa),b=rot(PB[i],hax[i],hdir[i]*fb);return mulT(&a,&b);}
static T tr[N]; static double pos[N][3]; static void apply(const T*a,const double*x,double*y){for(int i=0;i<3;i++){y[i]=a->t[i];for(int k=0;k<3;k++)y[i]+=a->m[i][k]*x[k];}}
static void place(int s){memset(&tr[0],0,sizeof(T));for(int i=0;i<3;i++)tr[0].m[i][i]=1;for(int i=1;i<N;i++)tr[i]=mulT(&tr[i-1],&J[i][s>>(2*(i-1))&3]);for(int i=0;i<N;i++)apply(&tr[i],C[i],pos[i]);}
static double sup(double u){u=fabs(fmod(u,M_PI/2));if(u>M_PI/4)u=M_PI/2-u;return h*cos(u)+(h-CH)*sin(u);}
static int octs(double dx,double dy,double th){for(int k=0;k<4;k++){double a=k*M_PI/4;if(fabs(dx*cos(a)+dy*sin(a))>=sup(a)+sup(a-th)-1e-7)return 0;a+=th;if(fabs(dx*cos(a)+dy*sin(a))>=sup(a)+sup(a-th)-1e-7)return 0;}return 1;}
static int kind[N][6],mate[N][6]; // 1 stud, 2 pit ; face 2k+(neg)
static double SP[400][3];static int nsp; // stud samples in face frame (u,v,height above face)
static int inbody(int j,const double*q){ // q in cube-centred frame
 double a=fabs(q[0]),b=fabs(q[1]),c=fabs(q[2]); if(a<h&&b<h&&c<h&&a+b<2*h-CH&&b+c<2*h-CH&&a+c<2*h-CH){ for(int f=0;f<6;f++)if(kind[j][f]==2){int k=f/2;double w=f&1?-q[k]:q[k];double dp=h-w;if(dp<SH+CL){double hw=SB+CL*1.4142-dp;if(fabs(q[(k+1)%3])<hw&&fabs(q[(k+2)%3])<hw)return 0;}} return 1; }
 for(int f=0;f<6;f++)if(kind[j][f]==1){int k=f/2;double w=(f&1?-q[k]:q[k])-h;if(w>=0&&w<SH){double hw=SB-w;if(fabs(q[(k+1)%3])<hw&&fabs(q[(k+2)%3])<hw)return 1;}} return 0;}
static int studhit(int i,const T*Ti,const double*pi,int j,const T*Tj,const double*pj){ // studs of i against solid j
 for(int f=0;f<6;f++)if(kind[i][f]==1){int k=f/2;double sg=f&1?-1:1;double fc[3];double d2=0;for(int r=0;r<3;r++){fc[r]=pi[r]+Ti->m[r][k]*sg*(h+1.5);double d=fc[r]-pj[r];d2+=d*d;}if(d2>(H*1.7321+7.2+SH)*(H*1.7321+7.2+SH))continue;
  for(int q=0;q<nsp;q++){double l[3];l[k]=sg*(h+SP[q][2]);l[(k+1)%3]=SP[q][0];l[(k+2)%3]=SP[q][1];double w[3],z[3];for(int r=0;r<3;r++)w[r]=pi[r]-pj[r]+Ti->m[r][0]*l[0]+Ti->m[r][1]*l[1]+Ti->m[r][2]*l[2];for(int r=0;r<3;r++)z[r]=Tj->m[0][r]*w[0]+Tj->m[1][r]*w[1]+Tj->m[2][r]*w[2];if(inbody(j,z))return 1;}} return 0;}
static int useStuds; static long nsweep; static int why[3];
static const double FA[4]={0,M_PI/2,0,M_PI/2},FB[4]={0,0,M_PI/2,M_PI/2};
static int sweep(int s,int d,int b){ // hinge d from its state to b, others fixed. returns 1 if free
 nsweep++; int a=s>>(2*(d-1))&3;int ax=-1;double sgn=0;for(int i=0;i<3;i++)if(fabs(tr[d-1].m[i][hax[d]])>.5){ax=i;sgn=tr[d-1].m[i][hax[d]];} int B=(ax+1)%3,Cc=(ax+2)%3;T iv=mulT(&tr[d-1],&J[d][a]);iv=inv(&iv);int K=30;
 static T G[40];static double th[40];for(int k=0;k<=K;k++){double u=(double)k/K,fa=FA[a]+(FA[b]-FA[a])*u,fb=FB[a]+(FB[b]-FB[a])*u;T j=joint(d,fa,fb);j=mulT(&tr[d-1],&j);G[k]=mulT(&j,&iv);th[k]=sgn*hdir[d]*(fa+fb-FA[a]-FB[a]);}
 for(int k=1;k<=K;k++)for(int i=d;i<N;i++){double p[3];apply(&G[k],pos[i],p);for(int j=0;j<d;j++){if(fabs(p[ax]-pos[j][ax])>=2*h-1e-7)continue;if(octs(p[B]-pos[j][B],p[Cc]-pos[j][Cc],th[k])){why[0]++;return 0;}}}
 if(useStuds)for(int k=1;k<=K;k++)for(int i=d;i<N;i++){double p[3];apply(&G[k],pos[i],p);T Ti;for(int r=0;r<3;r++)for(int c=0;c<3;c++){Ti.m[r][c]=0;for(int q=0;q<3;q++)Ti.m[r][c]+=G[k].m[r][q]*tr[i].m[q][c];}for(int j=0;j<d;j++){double e=0;for(int r=0;r<3;r++)e+=(p[r]-pos[j][r])*(p[r]-pos[j][r]);if(e>3.9*H*3.9*H)continue;if(studhit(i,&Ti,p,j,&tr[j],pos[j])||studhit(j,&tr[j],pos[j],i,&Ti,p)){why[1]++;return 0;}}}
 return 1;}
static int fid(const T*t,const double*d){for(int k=0;k<3;k++){double v=0;for(int a=0;a<3;a++)v+=t->m[a][k]*d[a];if(fabs(v)>.5)return 2*k+(v<0);}return -1;}
typedef struct{float f;int s;}E;static E*hp;static int hn;static void push(E e){int i=hn++;while(i>0){int p=(i-1)/2;if(hp[p].f<=e.f)break;hp[i]=hp[p];i=p;}hp[i]=e;}static E pop(){E r=hp[0],e=hp[--hn];int i=0;while(1){int c=2*i+1;if(c>=hn)break;if(c+1<hn&&hp[c+1].f<hp[c].f)c++;if(hp[c].f>=e.f)break;hp[i]=hp[c];i=c;}hp[i]=e;return r;}
static int heur(int s){int r=0;for(int i=1;i<N;i++){int q=s>>(2*(i-1))&3;int o=q==0?0:q==3?2:1;r+=abs(o-goal[i]);}return r;}
int main(int c,char**v){if(getenv("HH"))H=atof(getenv("HH"));if(getenv("SB"))SB=atof(getenv("SB"));if(getenv("CH"))CH=atof(getenv("CH"));if(getenv("INS"))INS=atof(getenv("INS"));if(getenv("CL"))CL=atof(getenv("CL"));h=H-INS;int cell[N];{char*s=v[1];for(int i=0;i<N;i++)cell[i]=strtol(s,&s,10);}for(int i=0;i<N;i++){int j=cell[i];C[i][0]=H*(2*(j%2)+1);C[i][1]=H*(2*((j/2)%2)+1);C[i][2]=H*(2*(j/4)+1);}
 for(int i=1;i<N;i++){int w=v[2][i-1]-'0',nx=-1;goal[i]=v[3][i-1]-'0';for(int k=0;k<3;k++)if(C[i][k]!=C[i-1][k])nx=k;int e=(nx+1+(w&1))%3,f=3-nx-e;double o=(w>>1)?-1:1;double mid=(C[i][nx]+C[i-1][nx])/2;for(int k=0;k<3;k++)PA[i][k]=PB[i][k]=C[i][k];double s=C[i][nx]>mid?1:-1;PA[i][nx]=mid-s*PV;PB[i][nx]=mid+s*PV;PA[i][f]=PB[i][f]=C[i][f]+o*(H-PV);hax[i]=e;hdir[i]=1;{T t=joint(i,M_PI/2,M_PI/2);double q[3];apply(&t,C[i],q);if((q[f]-C[i][f])*o<15)hdir[i]=-1;}for(int q=0;q<4;q++)J[i][q]=joint(i,FA[q],FB[q]);}
 int SBs=0;for(int i=1;i<N;i++)SBs|=(goal[i]==2?3:0)<<(2*(i-1)); useStuds=atoi(v[4]);double tmax=atof(v[5]);
 // faces outside in A
 int out[N][6];memset(out,0,sizeof out);place(0);for(int i=0;i<N;i++)for(int f=0;f<6;f++){int k=f/2;double q[3];for(int r=0;r<3;r++)q[r]=C[i][r]+tr[i].m[r][k]*(f&1?-2*H:2*H);int occ=0;for(int j=0;j<N;j++)if(fabs(q[0]-C[j][0])+fabs(q[1]-C[j][1])+fabs(q[2]-C[j][2])<1)occ=1;out[i][f]=!occ;}
 place(SBs);int pairs=0;double mn[3]={1e9,1e9,1e9},mx[3]={-1e9,-1e9,-1e9};for(int i=0;i<N;i++)for(int k=0;k<3;k++){if(pos[i][k]<mn[k])mn[k]=pos[i][k];if(pos[i][k]>mx[k])mx[k]=pos[i][k];}printf("solved brick centres span %.1f x %.1f x %.1f mm\n",mx[0]-mn[0],mx[1]-mn[1],mx[2]-mn[2]);
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){double d[3],s=0;for(int k=0;k<3;k++){d[k]=pos[j][k]-pos[i][k];s+=fabs(d[k]);}if(fabs(s-2*H)>.01)continue;double nd[3]={-d[0],-d[1],-d[2]};int a=fid(&tr[i],d),b=fid(&tr[j],nd);if(out[i][a]&&out[j][b]){int sw=(pairs*7+i)&1;kind[i][a]=sw?1:2;kind[j][b]=sw?2:1;pairs++;}}
 for(double z=0.05;z<=SH;z+=0.59)for(int a=-5;a<=5;a++)for(int b=-5;b<=5;b++){double hw=SB-z;if(z<SH-0.1&&abs(a)<5&&abs(b)<5)continue;if(nsp<400){SP[nsp][0]=hw*a/5*.999;SP[nsp][1]=hw*b/5*.999;SP[nsp][2]=z;nsp++;}}
 {int cov=0,so=0;for(int i=0;i<N;i++)for(int f=0;f<6;f++){so+=out[i][f];cov+=kind[i][f]>0;}printf("outside faces %d, with stud or pit %d, mating pairs %d, samples per stud %d\n",so,cov,pairs,nsp);}
 int NS=1<<22;static float*g;static int*par;g=malloc(NS*4);par=malloc(NS*4);hp=malloc((size_t)NS*8*sizeof(E));for(int i=0;i<NS;i++)g[i]=1e9;static char*closed;closed=calloc(NS,1);clock_t t0=clock();g[0]=0;par[0]=-1;push((E){2.0*heur(0),0});int ex=0,ok=0;
 while(hn){E e=pop();if(closed[e.s])continue;closed[e.s]=1;ex++;if(e.s==SBs){ok=1;break;}if((ex&15)==0&&(double)(clock()-t0)/CLOCKS_PER_SEC>tmax)break;place(e.s);for(int d=1;d<N;d++){int a=e.s>>(2*(d-1))&3;for(int b=0;b<4;b++){if(b==a||(a^b)==3&&(a==0||a==3))continue;int t=e.s^((a^b)<<(2*(d-1)));double w=(a^b)==3?0.25:1;if(closed[t]||g[t]<=g[e.s]+w)continue;if(!sweep(e.s,d,b))continue;g[t]=g[e.s]+w;par[t]=e.s;push((E){g[t]+2.0*heur(t),t});}}}
 printf("%s studs: %s, expanded %d settings, %ld swings swept, %.0fs; blocked by cubes %d, by studs %d\n",useStuds?"with":"without",ok?"SOLVED":"not solved in time/exhausted",ex,nsweep,(double)(clock()-t0)/CLOCKS_PER_SEC,why[0],why[1]);
 if(ok){int seq[200],m=0;for(int s=SBs;s>=0;s=par[s])seq[m++]=s;int q90=0,roll=0;printf("moves:");for(int i=m-1;i>0;i--){int x=seq[i]^seq[i-1],d=1;while(!(x>>(2*(d-1))&3))d++;int y=x>>(2*(d-1))&3;int b=seq[i-1]>>(2*(d-1))&3;if(y==3)roll++;else q90++;printf(" %d%s",d,y==3?"~":y==1?"a":"b");(void)b;}printf("\n quarter swings %d, slides of a half-open link %d\n",q90,roll);}
}
