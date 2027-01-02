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
 // masks for shifts
 U mz=0,my=0,mx=0; for(int i=0;i<N;i++){} 
 int best=0,bestiso=0,best2=0; U sb=0,s2=0; map<int,long> hist;
 auto comps=[&](U S,bool&all2,int&iso){int cnt=0;all2=true;iso=0;while(S){U f=S&-S,c=f;while(f){U g=0;U t=f;while(t){int i=__builtin_ctz(t);t&=t-1;g|=nb[i];}f=g&S&~c;c|=f;}S&=~c;cnt++;if(__builtin_popcount(c)<2){all2=false;iso++;}}return cnt;};
 for(size_t p=0;p<XY.size();p++)for(size_t q=0;q<XZ.size();q++){U pq=XY[p]&XZ[q];if(!pq)continue; 
  // only canonical: every allowed pair of p and q is used
  bool ok=true; for(size_t m=0;m<(size_t)a*b&&ok;m++)if(p>>m&1)if(!(pq&XY[1<<m]))ok=false;
  for(size_t m=0;m<(size_t)a*c&&ok;m++)if(q>>m&1)if(!(pq&XZ[1<<m]))ok=false; if(!ok)continue;
  for(size_t r=0;r<YZ.size();r++){U S=pq&YZ[r]; if(!S)continue; bool a2;int iso;int k=comps(S,a2,iso);
   if(k>best){best=k;sb=S;} if(iso>bestiso)bestiso=iso; if(a2&&k>best2){best2=k;s2=S;}}}
 printf("%d %d %d: pieces %d, isolated %d, all>=2: %d\n",a,b,c,best,bestiso,best2);
 auto pr=[&](U S){for(int i=0;i<N;i++)if(S>>i&1)printf("%d%d%d ",i/(b*c),i/c%b,i%c);puts("");};pr(sb);pr(s2);}
