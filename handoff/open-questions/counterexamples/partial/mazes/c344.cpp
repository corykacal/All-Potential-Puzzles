#include <cstdio>
#include <vector>
#include <set>
#include <algorithm>
#include <tuple>
using namespace std;typedef unsigned U;
bool hf(U R,int h,int w){U s=0;int ch=1;for(int i=0;i<h*w;i++){int r=i/w,k=i%w;if(!(R>>i&1)&&(!r||!k||r==h-1||k==w-1))s|=1u<<i;}
 while(ch){ch=0;for(int i=0;i<h*w;i++)if(!((R|s)>>i&1)){int r=i/w,k=i%w;for(int a=-1;a<2;a++)for(int b=-1;b<2;b++){int p=r+a,q=k+b;if(p<0||q<0||p>=h||q>=w)continue;if(s>>(p*w+q)&1){s|=1u<<i;ch=1;}}}}
 return (R|s)==(1u<<(h*w))-1;}
bool conn(U R,int h,int w){if(!R)return false;U s=R&-R,p=0;while(s!=p){p=s;for(int i=0;i<h*w;i++)if(s>>i&1){int k=i%w;if(k)s|=1u<<(i-1)&R;if(k<w-1)s|=1u<<(i+1)&R;if(i>=w)s|=1u<<(i-w)&R;if(i+w<h*w)s|=1u<<(i+w)&R;}}return s==R;}
#define pc __builtin_popcount
const U NR=0x7777;
U flood4(U s,U L){U p=0;while(p!=s){p=s;s|=((s&NR)<<1|(s>>1&NR)|s<<4|s>>4)&L;}return s;}
int main(){vector<U>A,B;for(U r=1;r<4096;r++)if(hf(r,3,4)&&conn(r,3,4))A.push_back(r);for(U r=1;r<65536;r++)if(hf(r,4,4)&&conn(r,4,4))B.push_back(r);
 printf("%zu %zu\n",A.size(),B.size());long hit=0;set<tuple<U,U,U>>S;int mx=0;set<vector<int>>deg;
 auto fl=[](U a,int h){U o=0;for(int r=0;r<h;r++)for(int k=0;k<4;k++)if(a>>(r*4+k)&1)o|=1u<<(r*4+3-k);return o;};
 auto fr=[](U a,int h){U o=0;for(int r=0;r<h;r++)o|=((a>>(4*r))&15)<<(4*(h-1-r));return o;};
 auto tr=[](U a){U o=0;for(int r=0;r<4;r++)for(int k=0;k<4;k++)if(a>>(r*4+k)&1)o|=1u<<(k*4+r);return o;};
 for(U a:A)for(U b:A){U M[3];for(int x=0;x<3;x++){M[x]=0;for(int y=0;y<4;y++)if(a>>(4*x+y)&1)M[x]|=(b>>(4*x)&15)<<(4*y);}
  if(pc(M[0]|M[1]|M[2])<8)continue;
  for(U R:B){U L[3]={M[0]&R,M[1]&R,M[2]&R};int chi=0;
   auto X=[&](U l){U h=l&(l>>1)&NR,v=l&(l>>4);return pc(l)-pc(h)-pc(v)+pc(h&(h>>4));};
   U p=L[0]&L[1],q=L[1]&L[2];chi=X(L[0])+X(L[1])+X(L[2])-X(p)-X(q);
   // parts
   U D[3]={L[0],L[1],L[2]};int c=0;while(D[0]|D[1]|D[2]){U s[3]={0,0,0};int k=D[0]?0:D[1]?1:2;s[k]=D[k]&-D[k];U o=0,n=s[k];U t0=0;int z=-1;while(1){U a0=s[0],a1=s[1],a2=s[2];for(int i=0;i<3;i++)s[i]=flood4(s[i],L[i]);s[0]|=s[1]&L[0];s[1]|=(s[0]|s[2])&L[1];s[2]|=s[1]&L[2];if(a0==s[0]&&a1==s[1]&&a2==s[2])break;}
     for(int i=0;i<3;i++)D[i]&=~s[i];c++;}
   int b1=c-chi;mx=max(mx,b1);if(b1>=2){hit++;tuple<U,U,U>best(~0u,0,0);for(int t=0;t<8;t++){U a2=a,b2=b,R2=R;if(t&1){a2=fl(a2,3);R2=fr(R2,4);}if(t&2){b2=fl(b2,3);R2=fl(R2,4);}if(t&4){swap(a2,b2);R2=tr(R2);}best=min(best,make_tuple(R2,a2,b2));}S.insert(best);
     }
  }}
 printf("max %d triples %ld up to yz symmetry %zu\n",mx,hit,S.size());
 for(auto&t:S){printf("%u %u %u\n",get<1>(t),get<2>(t),get<0>(t));}}
