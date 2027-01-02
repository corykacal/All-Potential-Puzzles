// box a x b x c, outer face = the YZ face (b x c) up to symmetry (reflections, and swap if b==c). prints every triple with b1>=K (first per (b1,V)) and counts.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static int a,b,c,strong,K,VT;
static int holefree(unsigned m,int p,int q){ if(getenv("THIN")) for(int i=0;i+1<p;i++)for(int j=0;j+1<q;j++) if((m>>(i*q+j)&1)&&(m>>(i*q+j+1)&1)&&(m>>((i+1)*q+j)&1)&&(m>>((i+1)*q+j+1)&1)) return 0;
  int st[64],n=0; char seen[10][10]; memset(seen,0,sizeof seen); int cnt=0,total=0;
  for(int i=0;i<p;i++)for(int j=0;j<q;j++) if(!(m>>(i*q+j)&1)){ total++; if(i==0||j==0||i==p-1||j==q-1){seen[i][j]=1;st[n++]=i*q+j;cnt++;}}
  while(n){int s=st[--n],i=s/q,j=s%q; for(int di=-1;di<=1;di++)for(int dj=-1;dj<=1;dj++){ if(!di&&!dj)continue; if(strong&&di&&dj)continue; int k=i+di,l=j+dj; if(k<0||l<0||k>=p||l>=q)continue; if(m>>(k*q+l)&1)continue; if(seen[k][l])continue; seen[k][l]=1;cnt++;st[n++]=k*q+l;}}
  return cnt==total;
}
static unsigned refl(unsigned m,int p,int q,int fi,int fj,int sw){unsigned r=0;for(int i=0;i<p;i++)for(int j=0;j<q;j++)if(m>>(i*q+j)&1){int k=fi?p-1-i:i,l=fj?q-1-j:j; if(sw){int t=k;k=l;l=t;} r|=1u<<(k*q+l);}return r;}
static u64 Mx,My,Mz; static inline int pc(u64 x){return __builtin_popcountll(x);}
int main(int argc,char**argv){
  a=atoi(argv[1]);b=atoi(argv[2]);c=atoi(argv[3]);strong=atoi(argv[4]);K=atoi(argv[5]);VT=atoi(argv[6]);
  int dx=b*c,dy=c; Mx=My=Mz=0;
  for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++){u64 t=1ull<<(x*dx+y*dy+z); if(x+1<a)Mx|=t; if(y+1<b)My|=t; if(z+1<c)Mz|=t;}
  int nxy=0,nxz=0; u64*XY=malloc(sizeof(u64)<<(a*b)),*XZ=malloc(sizeof(u64)<<(a*c)); unsigned*mxy=malloc(4u<<(a*b)),*mxz=malloc(4u<<(a*c));
  for(unsigned m=1;m<1u<<(a*b);m++) if(holefree(m,a,b)){u64 t=0;for(int x=0;x<a;x++)for(int y=0;y<b;y++)if(m>>(x*b+y)&1)for(int z=0;z<c;z++)t|=1ull<<(x*dx+y*dy+z);mxy[nxy]=m;XY[nxy++]=t;}
  for(unsigned m=1;m<1u<<(a*c);m++) if(holefree(m,a,c)){u64 t=0;for(int x=0;x<a;x++)for(int z=0;z<c;z++)if(m>>(x*c+z)&1)for(int y=0;y<b;y++)t|=1ull<<(x*dx+y*dy+z);mxz[nxz]=m;XZ[nxz++]=t;}
  long long cnt[64]={0}; static char seen[64][65]; long long reps=0,tests=0;
  for(unsigned m=1;m<1u<<(b*c);m++){ if(!holefree(m,b,c))continue;
    int ok=1; for(int s=1;s<8&&ok;s++){ if((s&4)&&b!=c)continue; if(refl(m,b,c,s&1,(s>>1)&1,(s>>2)&1)<m)ok=0;} if(!ok)continue; reps++;
    u64 D=0; for(int y=0;y<b;y++)for(int z=0;z<c;z++)if(m>>(y*c+z)&1)for(int x=0;x<a;x++)D|=1ull<<(x*dx+y*dy+z);
    if(pc(D)<VT)continue;
    for(int i=0;i<nxy;i++){u64 Q=XY[i]&D; if(pc(Q)<VT)continue;
      for(int j=0;j<nxz;j++){u64 P=Q&XZ[j]; int V=pc(P); if(V<VT)continue; tests++;
        u64 ex=P&Mx&(P>>dx),ey=P&My&(P>>dy),ez=P&Mz&(P>>1); int E=pc(ex)+pc(ey)+pc(ez); if(E<VT+K-1)continue;
        u64 fxy=ex&My&(ex>>dy),fxz=ex&Mz&(ex>>1),fyz=ey&Mz&(ey>>1); int F=pc(fxy)+pc(fxz)+pc(fyz),C=pc(fxy&Mz&(fxy>>1)); int chi=V-E+F-C;
        // quick: b1 = nc-chi >=K
        int nc=0;u64 left=P; while(left){u64 s=left&-left,o;do{o=s;s|=((s&Mx)<<dx)|((s&My)<<dy)|((s&Mz)<<1)|((s>>dx)&Mx)|((s>>dy)&My)|((s>>1)&Mz);s&=P;}while(s!=o);nc++;left&=~s;}
        int b1=nc-chi; if(b1>=K){cnt[b1]++; if(!seen[b1][V]){seen[b1][V]=1;printf("b1=%d V=%d xy=%x xz=%x yz=%x comps=%d F=%d\n",b1,V,mxy[i],mxz[j],m,nc,F);fflush(stdout);}}
      }}}
  printf("box %d %d %d strong %d K %d VT %d: reps %lld faces %d %d tests %lld\n",a,b,c,strong,K,VT,reps,nxy,nxz,tests);
  for(int i=1;i<64;i++)if(cnt[i])printf("b1=%d count(with outer face canonical) %lld\n",i,cnt[i]);
}
