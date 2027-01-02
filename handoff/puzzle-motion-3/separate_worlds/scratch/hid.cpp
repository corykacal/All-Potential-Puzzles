// all machines with 3 bars of sizes a,b,c : max number of pieces, max isolated, etc.
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int main(int argc,char**argv){int a=atoi(argv[1]),b=atoi(argv[2]),c=atoi(argv[3]);
 int N=a*b*c; auto id=[&](int x,int y,int z){return (x*b+y)*c+z;};
 vector<U> nb(N,0);
 for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++){int i=id(x,y,z);
  if(x+1<a){nb[i]|=1u<<id(x+1,y,z);nb[id(x+1,y,z)]|=1u<<i;}
  if(y+1<b){nb[i]|=1u<<id(x,y+1,z);nb[id(x,y+1,z)]|=1u<<i;}
  if(z+1<c){nb[i]|=1u<<id(x,y,z+1);nb[id(x,y,z+1)]|=1u<<i;}}
 vector<U> XY(1<<(a*b)),XZ(1<<(a*c)),YZ(1<<(b*c));
 for(int m=0;m<1<<(a*b);m++){U s=0;for(int x=0;x<a;x++)for(int y=0;y<b;y++)if(m>>(x*b+y)&1)for(int z=0;z<c;z++)s|=1u<<id(x,y,z);XY[m]=s;}
 for(int m=0;m<1<<(a*c);m++){U s=0;for(int x=0;x<a;x++)for(int z=0;z<c;z++)if(m>>(x*c+z)&1)for(int y=0;y<b;y++)s|=1u<<id(x,y,z);XZ[m]=s;}
 for(int m=0;m<1<<(b*c);m++){U s=0;for(int y=0;y<b;y++)for(int z=0;z<c;z++)if(m>>(y*c+z)&1)for(int x=0;x<a;x++)s|=1u<<id(x,y,z);YZ[m]=s;}
 auto comp=[&](U S){U f=S&-S,c=f;while(f){U g=0;U t=f;while(t){int i=__builtin_ctz(t);t&=t-1;g|=nb[i];}f=g&S&~c;c|=f;}return c;};
 auto shad=[&](U S){unsigned long long h=0;while(S){int i=__builtin_ctz(S);S&=S-1;int x=i/(b*c),y=i/c%b,z=i%c;h|=1ull<<(x*b+y);h|=1ull<<(a*b+x*c+z);h|=1ull<<(a*b+a*c+y*c+z);}return h;};
 auto pr=[&](U S){for(int i=0;i<N;i++)if(S>>i&1)printf("%d%d%d ",i/(b*c),i/c%b,i%c);puts("");};
 long cnt1=0,cnt2=0; int bd=0,bo=0,be=0;
 for(size_t p=0;p<XY.size();p++)for(size_t q=0;q<XZ.size();q++){U pq=XY[p]&XZ[q];if(!pq)continue; 
  // only canonical: every allowed pair of p and q is used
  bool ok=true; for(size_t m=0;m<(size_t)a*b&&ok;m++)if(p>>m&1)if(!(pq&XY[1<<m]))ok=false;
  for(size_t m=0;m<(size_t)a*c&&ok;m++)if(q>>m&1)if(!(pq&XZ[1<<m]))ok=false; if(!ok)continue;
  for(size_t r=0;r<YZ.size();r++){U S=pq&YZ[r]; if(!S)continue; U C=comp(S); if(C==S)continue; U R=S; unsigned long long hs=shad(S); int full=0; U list[32]; int m=0; while(R){U D=comp(R);R&=~D; list[m++]=D;}
   U sh[32]; for(int i=0;i<m;i++)if(shad(list[i])==hs){full++; cnt1++; int oth=__builtin_popcount(S)-__builtin_popcount(list[i]); if(oth>bo){bo=oth;printf("hidden %d of %d, pieces %d\n",oth,__builtin_popcount(S),m);pr(list[i]);pr(S&~list[i]);}}
   if(full>=2){cnt2++; if(__builtin_popcount(S)>be){be=__builtin_popcount(S);printf("TWIN full=%d size %d m=%d\n",full,be,m);for(int i=0;i<m;i++)pr(list[i]);}}
  }}
 printf("%d %d %d: %ld %ld\n",a,b,c,cnt1,cnt2);}
