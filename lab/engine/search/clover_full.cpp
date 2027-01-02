// Clover. Full map of 17,153,136 arrangements. Run: clover_full 1  (1 = height arches, 2 = shaped doors, 0 = none)
// CLOVER m=4 (three leaves that are perfect circles of six), exact BFS by ranking: 18 pegs, 6 of each height.
// State: outer cells O[3][4], rotor cells R[3][2], rotor parity. 17,153,136 arrangements x 2 parities.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned int u32;
const int P=3,J=2,M=4,n=18; static u32 C[20][20];
static u32 rankS(const unsigned char*a){ // rank of positions of 2s among 18 then positions of 1s among the rest 12
  u32 r=0; int k=0; for(int i=0;i<n;i++) if(a[i]==2){k++; r+=C[i][k];} u32 r2=0; int j=0; k=0; for(int i=0;i<n;i++) if(a[i]!=2){ if(a[i]==1){k++; r2+=C[j][k];} j++; } return r*924u+r2; }
static void unrank(u32 x,unsigned char*a){ u32 r=x/924u,r2=x%924u; memset(a,0,n); int k=6; for(int i=n-1;i>=0&&k>0;i--) if(C[i][k]<=r){ r-=C[i][k]; a[i]=2; k--; } int pos[12],j=0; for(int i=0;i<n;i++) if(a[i]!=2)pos[j++]=i; k=6; for(int i=11;i>=0&&k>0;i--) if(C[i][k]<=r2){ r2-=C[i][k]; a[pos[i]]=1; k--; } }
int main(int c,char**v){ int mode=atoi(v[1]); // 0 no arches, 1 arches by height (peg<=leaf), 2 exclusive shapes
  int g=c>2?atoi(v[2]):0; for(int i=0;i<20;i++){C[i][0]=1; for(int j=1;j<20;j++)C[i][j]=i?C[i-1][j-1]+C[i-1][j]:0;}
  const u32 S=C[18][6]*924u; vector<unsigned char> D((size_t)S*2,255); int O[3][4],R[3][2]; int q=0; for(int i=0;i<P;i++)for(int k=0;k<M;k++)O[i][k]=q++; for(int i=0;i<P;i++)for(int k=0;k<J;k++)R[i][k]=q++;
  vector<int> L0[3],L1; int d1[3]; for(int i=0;i<P;i++){ for(int k=0;k<M;k++)L0[i].push_back(O[i][k]); for(int k=J-1;k>=0;k--)L0[i].push_back(R[i][k]); } for(int i=0;i<P;i++){ d1[i]=L1.size()+g; for(int k=0;k<M;k++)L1.push_back(O[i][k]); for(int k=0;k<J;k++)L1.push_back(R[i][k]); }
  auto pass=[&](int peg,int door){ return mode==0||(mode==1?peg<=door:peg==door); };
  unsigned char a[18]; for(int i=0;i<P;i++){for(int k=0;k<M;k++)a[O[i][k]]=i; for(int k=0;k<J;k++)a[R[i][k]]=i;} u64 opts=0,on=0; vector<size_t> hist; D[rankS(a)*2ull]=0; 
  for(int d=0;;d++){ size_t cnt=0; for(size_t x=0;x<D.size();x++) if(D[x]==d){ cnt++; unrank(x>>1,a); int par=x&1; auto put=[&](const unsigned char*b,int pr){ size_t y=(size_t)rankS(b)*2+pr; if(D[y]==255)D[y]=d+1; opts++; };
      for(int dir=1;dir>=-1;dir-=2){ unsigned char b[18]; memcpy(b,a,18); for(int i=0;i<P;i++){ int to; if(par==0) to=dir>0?i:(i+P-1)%P; else to=dir>0?(i+1)%P:i; for(int k=0;k<J;k++)b[R[to][k]]=a[R[i][k]]; } put(b,par^1); }
      auto push=[&](const vector<int>&L,const int*doors,int nd,int base){ int N=L.size(); for(int dir=1;dir>=-1;dir-=2){ for(int k=1;k<N;k++){ // shift by k: check that the k-th step is legal
              bool ok=true; for(int z=0;z<nd;z++){ int e=doors[z]; int peg=dir>0?a[L[((e-1-(k-1))%N+N)%N]]:a[L[(e+(k-1))%N]]; if(!pass(peg,base>=0?base:z)){ok=false;break;} } if(!ok)break; if(mode==0&&dir<0)break; unsigned char b[18]; memcpy(b,a,18); for(int i=0;i<N;i++)b[L[((i+dir*k)%N+N)%N]]=a[L[i]]; put(b,par);} } };
      if(!par){ for(int i=0;i<P;i++)push(L0[i],&g,1,i);} else push(L1,d1,3,-1); on++; }
    if(!cnt)break; hist.push_back(cnt); }
  double tot=0,sum=0; for(size_t i=0;i<hist.size();i++){tot+=hist[i];sum+=i*(double)hist[i];} printf("clover 18 pegs mode %d door edge %d: reach %.0f of %.0f depth %zu mean %.2f options %.1f\n hist:",mode,g,tot,2.0*S,hist.size()-1,sum/tot,(double)opts/on); for(auto h:hist)printf(" %zu",h); printf("\n"); }
