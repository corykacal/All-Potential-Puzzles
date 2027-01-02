#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
// all machines of three straight bars of given lengths, all cuts, all stud sets: which rules are realised exactly
int main(int c,char**v){int k[3]={atoi(v[1]),atoi(v[2]),atoi(v[3])};int only=c>4?atoi(v[4]):-1;
 int a=k[0],b=k[1],d=k[2],N=a*b*d;auto id=[&](int x,int y,int z){return (x*b+y)*d+z;};
 int B=a*b+a*d+b*d;vector<u32> kill(B,0);int t=0;
 for(int x=0;x<a;x++)for(int y=0;y<b;y++,t++)for(int z=0;z<d;z++)kill[t]|=1u<<id(x,y,z);
 for(int x=0;x<a;x++)for(int z=0;z<d;z++,t++)for(int y=0;y<b;y++)kill[t]|=1u<<id(x,y,z);
 for(int y=0;y<b;y++)for(int z=0;z<d;z++,t++)for(int x=0;x<a;x++)kill[t]|=1u<<id(x,y,z);
 // step masks: for each axis, mask of cells that have an upper neighbour
 int sh[3]={b*d,d,1};u32 up[3]={0,0,0};for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<d;z++){if(x+1<a)up[0]|=1u<<id(x,y,z);if(y+1<b)up[1]|=1u<<id(x,y,z);if(z+1<d)up[2]|=1u<<id(x,y,z);}
 int kl=min(B,13);vector<u32> lo(1<<kl,0);for(u32 m=1;m<(1u<<kl);m++)lo[m]=lo[m&(m-1)]|kill[__builtin_ctz(m)];
 vector<u32> hi(1u<<(B-kl),0);for(u32 m=1;m<hi.size();m++)hi[m]=hi[m&(m-1)]|kill[kl+__builtin_ctz(m)];
 struct Cut{u32 cell[8];u32 cross[3];};vector<Cut> cu;for(int p=1;p<a;p++)for(int q=1;q<b;q++)for(int r=1;r<d;r++){Cut C;memset(&C,0,sizeof C);for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<d;z++){int i=id(x,y,z);C.cell[(x>=p)|(y>=q)*2|(z>=r)*4]|=1u<<i;if(x==p-1)C.cross[0]|=1u<<i;if(y==q-1)C.cross[1]|=1u<<i;if(z==r-1)C.cross[2]|=1u<<i;}cu.push_back(C);}
 vector<u64> cnt(256,0);vector<int> mn(256,99),mnb(256,99),mxb(256,-1);u32 all=N==32?~0u:(1u<<N)-1;
 for(u32 h=0;h<hi.size();h++)for(u32 l=0;l<(1u<<kl);l++){u32 P=all&~(hi[h]|lo[l]);
  for(auto&C:cu){int R=0;for(int s=0;s<8;s++)if(P&C.cell[s])R|=1<<s;if(only>=0&&R!=only)continue;bool ok=true;
   for(int s=0;s<8&&ok;s++)for(int i=0;i<3;i++)if(!(s>>i&1)&&(R>>s&1)&&(R>>(s|1<<i)&1)){u32 X=P&C.cell[s]&C.cross[i];if(!(X&(P>>sh[i]))){ok=false;break;}}
   if(!ok)continue;
   for(int s=0;s<8&&ok;s++){u32 W=P&C.cell[s];if(!W)continue;u32 f=W&-W,o=0;while(f!=o){o=f;for(int i=0;i<3;i++)f|=((f&up[i])<<sh[i]|(f>>sh[i])&up[i])&W;}if(f!=W)ok=false;}
   if(!ok)continue;
   cnt[R]++;mn[R]=min(mn[R],(int)__builtin_popcount(h)+(int)__builtin_popcount(l));
   // b1 from Euler characteristic: complex is a union of cubes in a 3-grid, no 2-cycles can close up as all corners legal cubes are filled -> compute V-E+F-C and components
   int V=__builtin_popcount(P),E=0,F=0;u32 e[3];for(int i=0;i<3;i++){e[i]=P&up[i]&(P>>sh[i]);E+=__builtin_popcount(e[i]);}
   u32 f01=e[0]&up[1]&(e[0]>>sh[1]),f02=e[0]&up[2]&(e[0]>>sh[2]),f12=e[1]&up[2]&(e[1]>>sh[2]);F=__builtin_popcount(f01)+__builtin_popcount(f02)+__builtin_popcount(f12);int Q=__builtin_popcount(f01&up[2]&(f01>>sh[2]));
   int comp=0;u32 left=P;while(left){u32 f=left&-left,o=0;while(f!=o){o=f;for(int i=0;i<3;i++)f|=((f&up[i])<<sh[i]|(f>>sh[i])&up[i])&P;}comp++;left&=~f;}
   int b=comp-(V-E+F-Q); mnb[R]=min(mnb[R],b);mxb[R]=max(mxb[R],b);
  }}
 for(int R=0;R<256;R++)if(cnt[R])printf("%d %d%d%d %llu %d %d %d\n",R,a,b,d,cnt[R],mn[R],mnb[R],mxb[R]);
}
