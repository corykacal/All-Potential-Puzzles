// exhaustive search over hole-free triples in an a*b*c box (volume<=64). reports max b1 and example per b1 value
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static int a,b,c,strong;
static int holefree(unsigned m,int p,int q){ // m bits i*q+j ; complement must reach the outside. strong: 4-conn, weak: 8-conn
  int st[64],n=0; char seen[10][10]; memset(seen,0,sizeof seen);
  int cnt=0,total=0;
  for(int i=0;i<p;i++)for(int j=0;j<q;j++) if(!(m>>(i*q+j)&1)){ total++; if(i==0||j==0||i==p-1||j==q-1){seen[i][j]=1;st[n++]=i*q+j;cnt++;}}
  while(n){int s=st[--n],i=s/q,j=s%q; for(int di=-1;di<=1;di++)for(int dj=-1;dj<=1;dj++){ if(!di&&!dj)continue; if(strong&&di&&dj)continue; int k=i+di,l=j+dj; if(k<0||l<0||k>=p||l>=q)continue; if(m>>(k*q+l)&1)continue; if(seen[k][l])continue; seen[k][l]=1;cnt++;st[n++]=k*q+l;}}
  return cnt==total;
}
static u64 Mx,My,Mz; // cells which have a +x neighbour etc
static inline int pc(u64 x){return __builtin_popcountll(x);}
int main(int argc,char**argv){
  a=atoi(argv[1]);b=atoi(argv[2]);c=atoi(argv[3]);strong=argc>4?atoi(argv[4]):0;
  int dx=b*c,dy=c,dz=1;
  Mx=My=Mz=0;
  for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++){u64 t=1ull<<(x*dx+y*dy+z); if(x+1<a)Mx|=t; if(y+1<b)My|=t; if(z+1<c)Mz|=t;}
  int nxy=0,nxz=0,nyz=0; 
  u64*XY=malloc(sizeof(u64)<<(a*b)),*XZ=malloc(sizeof(u64)<<(a*c)),*YZ=malloc(sizeof(u64)<<(b*c));
  unsigned*mxy=malloc(4u<<(a*b)),*mxz=malloc(4u<<(a*c)),*myz=malloc(4u<<(b*c));
  for(unsigned m=1;m<1u<<(a*b);m++) if(holefree(m,a,b)){u64 t=0;for(int x=0;x<a;x++)for(int y=0;y<b;y++)if(m>>(x*b+y)&1)for(int z=0;z<c;z++)t|=1ull<<(x*dx+y*dy+z);mxy[nxy]=m;XY[nxy++]=t;}
  for(unsigned m=1;m<1u<<(a*c);m++) if(holefree(m,a,c)){u64 t=0;for(int x=0;x<a;x++)for(int z=0;z<c;z++)if(m>>(x*c+z)&1)for(int y=0;y<b;y++)t|=1ull<<(x*dx+y*dy+z);mxz[nxz]=m;XZ[nxz++]=t;}
  for(unsigned m=1;m<1u<<(b*c);m++) if(holefree(m,b,c)){u64 t=0;for(int y=0;y<b;y++)for(int z=0;z<c;z++)if(m>>(y*c+z)&1)for(int x=0;x<a;x++)t|=1ull<<(x*dx+y*dy+z);myz[nyz]=m;YZ[nyz++]=t;}
  printf("box %d %d %d strong %d  faces %d %d %d\n",a,b,c,strong,nxy,nxz,nyz);
  long long cnt[64]={0};int best=-1;int minV[64];for(int i=0;i<64;i++)minV[i]=1000;
  for(int i=0;i<nxy;i++)for(int j=0;j<nxz;j++){u64 Q=XY[i]&XZ[j]; if(pc(Q)<12)continue; 
    for(int k=0;k<nyz;k++){u64 P=Q&YZ[k]; int V=pc(P); if(V<12)continue;
      u64 ex=P&Mx&(P>>dx),ey=P&My&(P>>dy),ez=P&Mz&(P>>dz);
      int E=pc(ex)+pc(ey)+pc(ez); if(E<12)continue;
      u64 fxy=ex&My&(ex>>dy),fxz=ex&Mz&(ex>>dz),fyz=ey&Mz&(ey>>dz);
      int F=pc(fxy)+pc(fxz)+pc(fyz);int C=pc(fxy&Mz&(fxy>>dz));
      int chi=V-E+F-C; 
      // components
      int nc=0;u64 left=P;int bmax=0;
      
      while(left){u64 s=left&-left,o;do{o=s;s|=((s&Mx)<<dx)|((s&My)<<dy)|((s&Mz)<<dz)|((s>>dx)&Mx)|((s>>dy)&My)|((s>>dz)&Mz);s&=P;}while(s!=o);nc++;left&=~s;}
      int b1=nc-chi; if(b1>0){cnt[b1]++; if(V<minV[b1]){minV[b1]=V;printf("b1=%d V=%d  xy=%x xz=%x yz=%x comps=%d F=%d\n",b1,V,mxy[i],mxz[j],myz[k],nc,F);fflush(stdout);}}
    }}
  for(int i=1;i<64;i++)if(cnt[i])printf("b1=%d count %lld minV %d\n",i,cnt[i],minV[i]);
}
