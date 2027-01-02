// connected hole-free faces only (enough for one component). a x b x c, outer face YZ up to symmetry. Dumps every triple whose P has a component with b1>=K.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static int a,b,c,K,VT;
static unsigned fullm(int n){return n==32?~0u:((1u<<n)-1);}
static int good(unsigned m,int p,int q,unsigned bord,unsigned nl,unsigned nr){ // m connected (4) and complement reaches border (8)
  unsigned s=m&-m,o; do{o=s; s|=((s&nr)<<1)|((s&nl)>>1)|(s<<q)|(s>>q); s&=m;}while(s!=o); if(s!=m)return 0;
  unsigned cm=fullm(p*q)&~m; s=cm&bord; do{o=s; unsigned h=s|((s&nr)<<1)|((s&nl)>>1); s=h|(h<<q)|(h>>q); s&=cm;}while(s!=o); if(s!=cm)return 0;
  // spans all rows and columns?
  for(int i=0;i<p;i++) if(!((m>>(i*q))&((1u<<q)-1)))return 0; unsigned col=0; for(int i=0;i<p;i++)col|=(m>>(i*q))&((1u<<q)-1); return col==((1u<<q)-1);}
static unsigned*list(int p,int q,int*n){unsigned bord=0,nl=0,nr=0;for(int i=0;i<p;i++)for(int j=0;j<q;j++){unsigned t=1u<<(i*q+j);if(!i||!j||i==p-1||j==q-1)bord|=t;if(j)nl|=t;if(j<q-1)nr|=t;}
  unsigned*L=0;int cap=0;*n=0;for(unsigned m=1;m<=fullm(p*q)&&m;m++){ if(good(m,p,q,bord,nl,nr)){if(*n==cap){cap=cap?2*cap:1024;L=realloc(L,4ul*cap);}L[(*n)++]=m;}}return L;}
static unsigned refl(unsigned m,int p,int q,int fi,int fj,int sw){unsigned r=0;for(int i=0;i<p;i++)for(int j=0;j<q;j++)if(m>>(i*q+j)&1){int k=fi?p-1-i:i,l=fj?q-1-j:j; if(sw){int t=k;k=l;l=t;} r|=1u<<(k*q+l);}return r;}
static u64 Mx,My,Mz; static inline int pc(u64 x){return __builtin_popcountll(x);}
int main(int argc,char**argv){ a=atoi(argv[1]);b=atoi(argv[2]);c=atoi(argv[3]);K=atoi(argv[4]);VT=atoi(argv[5]); long maxdump=argc>6?atol(argv[6]):100000; FILE*out=argc>7?fopen(argv[7],"w"):0;
  int dx=b*c,dy=c;Mx=My=Mz=0; for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++){u64 t=1ull<<(x*dx+y*dy+z); if(x+1<a)Mx|=t; if(y+1<b)My|=t; if(z+1<c)Mz|=t;}
  int n1,n2,n3; unsigned*A=list(a,b,&n1),*B=list(a,c,&n2),*D=list(b,c,&n3); u64*XA=malloc(8l*n1),*XB=malloc(8l*n2);
  for(int i=0;i<n1;i++){u64 t=0;for(int x=0;x<a;x++)for(int y=0;y<b;y++)if(A[i]>>(x*b+y)&1)for(int z=0;z<c;z++)t|=1ull<<(x*dx+y*dy+z);XA[i]=t;}
  for(int i=0;i<n2;i++){u64 t=0;for(int x=0;x<a;x++)for(int z=0;z<c;z++)if(B[i]>>(x*c+z)&1)for(int y=0;y<b;y++)t|=1ull<<(x*dx+y*dy+z);XB[i]=t;}
  printf("box %d %d %d connected spanning hole-free faces %d %d %d\n",a,b,c,n1,n2,n3);fflush(stdout);
  long long cnt[64]={0},tests=0,reps=0,dumped=0; static char seen[64][65];
  for(int k=0;k<n3;k++){unsigned m=D[k];int ok=1;for(int s=1;s<8&&ok;s++){if((s&4)&&b!=c)continue;if(refl(m,b,c,s&1,(s>>1)&1,(s>>2)&1)<m)ok=0;}if(!ok)continue;reps++;
    u64 DD=0;for(int y=0;y<b;y++)for(int z=0;z<c;z++)if(m>>(y*c+z)&1)for(int x=0;x<a;x++)DD|=1ull<<(x*dx+y*dy+z); if(pc(DD)<VT)continue;
    for(int i=0;i<n1;i++){u64 Q=XA[i]&DD;if(pc(Q)<VT)continue;
      for(int j=0;j<n2;j++){u64 P=Q&XB[j];int V=pc(P);if(V<VT)continue;tests++;
        u64 ex=P&Mx&(P>>dx),ey=P&My&(P>>dy),ez=P&Mz&(P>>1);int E=pc(ex)+pc(ey)+pc(ez);
        u64 fxy=ex&My&(ex>>dy),fxz=ex&Mz&(ex>>1),fyz=ey&Mz&(ey>>1);int F=pc(fxy)+pc(fxz)+pc(fyz),C=pc(fxy&Mz&(fxy>>1));int chi=V-E+F-C;
        int nc=0;u64 left=P;while(left){u64 s=left&-left,o;do{o=s;s|=((s&Mx)<<dx)|((s&My)<<dy)|((s&Mz)<<1)|((s>>dx)&Mx)|((s>>dy)&My)|((s>>1)&Mz);s&=P;}while(s!=o);nc++;left&=~s;}
        int b1=nc-chi;if(b1>=K){cnt[b1]++; if(!seen[b1][V]){seen[b1][V]=1;printf("b1=%d V=%d xy=%x xz=%x yz=%x comps=%d F=%d\n",b1,V,A[i],B[j],m,nc,F);fflush(stdout);} if(out&&dumped<maxdump){dumped++;fprintf(out,"%d %x %x %x\n",b1,A[i],B[j],m);}}
      }}}
  printf("reps %lld tests %lld\n",reps,tests);for(int i=1;i<64;i++)if(cnt[i])printf("b1=%d count %lld\n",i,cnt[i]); if(out)fclose(out);}
