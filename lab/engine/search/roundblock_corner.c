// Round the Block. Every position and angle of one half-moon at a crossing. Run: roundblock_corner 16 15.2 0  (street width, radius, shut arms)
// Half-moon in a street crossing: flood fill of (x,y,angle). Which street+side states connect?
// usage: moon_se2 W R closedmask   (bits: 1 north 2 east 4 south 8 west arm closed by wall)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define NT 480
int main(int c,char**v){
  double W=atof(v[1]),R=atof(v[2]); int mask=atoi(v[3]); double h=0.25; double L=W/2+2.2*W; int N=(int)(2*L/h)+1;
  size_t tot=(size_t)N*N*NT; unsigned char*f=calloc(tot,1);
  double px[64],py[64]; int np=0; for(int i=0;i<=36;i++){double a=M_PI*i/36; px[np]=R*cos(a);py[np]=-R*sin(a);np++;} for(int i=1;i<16;i++){px[np]=-R+2*R*i/16;py[np]=0;np++;}
  // flat on y=0 facing +y at angle 0; body below
  double a=W/2; long freec=0;
  for(int t=0;t<NT;t++){ double th=2*M_PI*t/NT,cs=cos(th),sn=sin(th); double qx[64],qy[64]; for(int i=0;i<np;i++){qx[i]=cs*px[i]-sn*py[i];qy[i]=sn*px[i]+cs*py[i];}
    for(int iy=0;iy<N;iy++)for(int ix=0;ix<N;ix++){ double x=-L+ix*h,y=-L+iy*h; int ok=1;
      for(int i=0;i<np&&ok;i++){ double X=x+qx[i],Y=y+qy[i]; double ax=fabs(X),ay=fabs(Y);
        if(ax>a&&ay>a) ok=0; else if(Y>a&&(mask&1))ok=0; else if(X>a&&(mask&2))ok=0; else if(Y<-a&&(mask&4))ok=0; else if(X<-a&&(mask&8))ok=0; }
      // block corners inside the moon?
      for(int k=0;k<4&&ok;k++){ double X=(k&1?a:-a)-x,Y=(k&2?a:-a)-y; double lx=cs*X+sn*Y,ly=-sn*X+cs*Y; if(ly<-1e-9&&lx*lx+ly*ly<R*R-1e-9)ok=0; }
      if(ok){f[((size_t)t*N+iy)*N+ix]=1;freec++;} } }
  // label components
  int *st=malloc(sizeof(int)*tot); int lab=1; 
  double m=W/2+1.1*W; // parked centre
  const char*nm[8]={"N:flat W","N:flat E","E:flat N","E:flat S","S:flat W","S:flat E","W:flat N","W:flat S"};
  // direction of flat: angle 0 -> +y(N), 90deg -> -x(W),180 -> S,270 -> E
  double PX[8]={-a,a,m,m,-a,a,-m,-m},PY[8]={m,m,a,-a,-m,-m,a,-a}; int PT[8]={NT/4,3*NT/4,0,NT/2,NT/4,3*NT/4,0,NT/2}; int comp[8];
  double sl=(W-R)/2; double DX[8]={sl,-sl,0,0,sl,-sl,0,0},DY[8]={0,0,-sl,sl,0,0,-sl,sl};
  for(int s=0;s<8;s++){ comp[s]=0; int ix=(int)lround((PX[s]+DX[s]+L)/h),iy=(int)lround((PY[s]+DY[s]+L)/h); size_t id=((size_t)PT[s]*N+iy)*N+ix; int found=0; for(int d=0;d<9&&!found;d++){int jx=ix+(d%3)-1,jy=iy+(d/3)-1; size_t q=((size_t)PT[s]*N+jy)*N+jx; if(f[q]){id=q;found=1;}} if(!found){comp[s]=-1;continue;} if(f[id]>1){comp[s]=f[id];continue;}
    lab++; size_t sp=0; st[sp++]=(int)id; f[id]=lab; while(sp){ size_t u=st[--sp]; int t=u/((size_t)N*N),iy2=(u/N)%N,ix2=u%N; int nb[6][3]={{t,iy2,ix2+1},{t,iy2,ix2-1},{t,iy2+1,ix2},{t,iy2-1,ix2},{(t+1)%NT,iy2,ix2},{(t+NT-1)%NT,iy2,ix2}}; for(int k=0;k<6;k++){int T=nb[k][0],Y=nb[k][1],X=nb[k][2]; if(X<0||Y<0||X>=N||Y>=N)continue; size_t q=((size_t)T*N+Y)*N+X; if(f[q]==1){f[q]=lab;st[sp++]=(int)q;}}}
    comp[s]=lab; }
  printf("W %.2f R %.2f mask %d free %ld :",W,R,mask,freec); for(int s=0;s<8;s++) printf(" %s=%d",nm[s],comp[s]); printf("\n"); for(int s1=6;s1<7;s1++){int L=comp[s1];double mx=0;for(size_t u=0;u<tot;u++)if(f[u]==L){int t=u/((size_t)N*N);double a=t*360.0/NT;if(a>180)a-=360;if(fabs(a)>fabs(mx))mx=a;}printf("   coming from the west with the flat side north: turns at most %.1f deg\n",mx);} }
