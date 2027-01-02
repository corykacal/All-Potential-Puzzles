// three bars with three places: every set of blocked pairs (27 bits). Largest distance, largest number of pieces of a limited box for a region.
#include <bits/stdc++.h>
using namespace std;typedef unsigned u32;
int main(){int D=0,pc=0;u32 all=(1u<<25)-1;u32 notlast=0,nottop=0;for(int i=0;i<25;i++){if(i%5<4)notlast|=1u<<i;if(i<20)nottop|=1u<<i;}vector<bool> seen(1u<<25);long n=0;auto nx=[&](u32 f,u32 P){return (f|(f&notlast)<<1|(f>>1)&notlast|(f&nottop)<<5|f>>5)&P;};for(u32 f0=1;f0<=all;f0++){u32 f=f0&-f0,o=0;while(f!=o){o=f;f=nx(f,f0);}if(f!=f0)continue;n++;for(u32 s=f;s;s&=s-1){u32 g=s&-s;int d=-1;u32 h=0;while(g!=h){h=g;g=nx(g,f);d++;}D=max(D,d);}}printf("5x5 regions %ld longest %d\n",n,D);return 0;}int main2(){auto id=[](int x,int y,int z){return x*9+y*3+z;};u32 kill[27]={};int t=0;
 for(int a=0;a<3;a++)for(int b=0;b<3;b++,t++)for(int c=0;c<3;c++)kill[t]|=1u<<id(a,b,c);
 for(int a=0;a<3;a++)for(int b=0;b<3;b++,t++)for(int c=0;c<3;c++)kill[t]|=1u<<id(a,c,b);
 for(int a=0;a<3;a++)for(int b=0;b<3;b++,t++)for(int c=0;c<3;c++)kill[t]|=1u<<id(c,a,b);
 u32 up[3]={};int sh[3]={9,3,1};for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int z=0;z<3;z++){if(x<2)up[0]|=1u<<id(x,y,z);if(y<2)up[1]|=1u<<id(x,y,z);if(z<2)up[2]|=1u<<id(x,y,z);}
 auto nx=[&](u32 f,u32 P){u32 r=f;for(int i=0;i<3;i++)r|=(f&up[i])<<sh[i]|(f>>sh[i])&up[i];return r&P;};
 vector<u32> A(1<<9),Bv(1<<9),C(1<<9);for(int m=1;m<512;m++){int l=__builtin_ctz(m);A[m]=A[m&(m-1)]|kill[l];Bv[m]=Bv[m&(m-1)]|kill[9+l];C[m]=C[m&(m-1)]|kill[18+l];}
 vector<u32> bx;for(int a=1;a<8;a++)for(int b=1;b<8;b++)for(int c=1;c<8;c++)if(a<7||b<7||c<7){u32 m=0;for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int z=0;z<3;z++)if(a>>x&1&&b>>y&1&&c>>z&1)m|=1u<<id(x,y,z);bx.push_back(m);}
 unordered_set<u32> seen;seen.reserve(1<<22);int D=0,pc=0;u32 all=(1u<<27)-1;
 for(int a=0;a<512;a++)for(int b=0;b<512;b++)for(int c=0;c<512;c++){u32 P=all&~(A[a]|Bv[b]|C[c]);u32 L=P;
  while(L){u32 f=L&-L,o=0;while(f!=o){o=f;f=nx(f,P);}L&=~f;if(__builtin_popcount(f)<4||!seen.insert(f).second)continue;
   for(u32 s=f;s;s&=s-1){u32 g=s&-s;int d=-1;u32 h=0;while(g!=h){h=g;g=nx(g,f);d++;}D=max(D,d);}
   for(u32 m:bx){u32 W=f&m;int k=0;while(W){u32 g=W&-W,h=0;while(g!=h){h=g;g=nx(g,W);}W&=~g;k++;}pc=max(pc,k);}}}
 printf("regions %zu longest %d most pieces %d\n",seen.size(),D,pc);}
