// Exact count of three-gear mazes, doorways on the two end wheels a and c, middle wheel b.
#include "types.h"
typedef __int128 big; 
static vector<u32> discs(int t,int per,int mn){ vector<u32> r; for(u32 m=0;m<(1u<<per);m++){ u32 f=0; for(int i=0;i<t;i+=per) f|=m<<i; if(okDisc(f,t)&&__builtin_popcount(f)>=mn) r.push_back(f);} return r; }
// independent sets of period per inside the free mask, with at least mn notches
struct Cnt{ int t,per,mn; vector<int> memo; Cnt(int t,int per,int mn):t(t),per(per),mn(mn),memo(1u<<per,-1){}
  int of(u32 freeMask){ int&r=memo[freeMask]; if(r>=0) return r; r=0; int rep=t/per; if(per==1) return r=0; // full or empty ring
    for(int f=0;f<2;f++){ if(f&&!(freeMask&1)) continue; long s[2][5]={{0}}; s[f][f]=1; for(int i=1;i<per;i++){ long n[2][5]={{0}}; for(int p=0;p<2;p++)for(int q=0;q<5;q++) if(s[p][q]){ n[0][q]+=s[p][q]; if(!p&&(freeMask>>i&1)) n[1][min(4,q+1)]+=s[p][q]; } memcpy(s,n,sizeof s);} 
      for(int p=0;p<2;p++) for(int q=0;q<5;q++) if(!(p&&f)&&q*rep>=mn) r+=s[p][q]; }
    return r; } };
int gcdi(int a,int b){ return b?gcdi(b,a%b):a; }
int main(int c_,char**v){ int A=atoi(v[1]),B=atoi(v[2]),C=atoi(v[3]),mn=atoi(v[4]); int L=A/gcdi(A,B)*B; L=L/gcdi(L,C)*C;
  big allO=0,solO=0; double lab=0,labs=0; big allL=0,solL=0;
  for(int d=1;d<=L;d++) if(L%d==0){ int phi=0; for(int r=1;r<=L/d;r++) phi+=gcdi(r,L/d)==1; int pa=gcdi(d,A),pb=gcdi(d,B),pc=gcdi(d,C);
    auto DA=discs(A,pa,mn),DB=discs(B,pb,mn); Cnt cn(C,pc,mn); u32 full=(1u<<pc)-1; long nc=cn.of(full);
    static u32 M[32][32]; memset(M,0,sizeof M); for(int T=0;T<L;T++){ M[T%A][T%B]|=1u<<(T%C%pc); M[T%A][T%B]|=1u<<(((T-B+L)%C)%pc); }
    big bad=0; for(u32 Q:DB){ u32 G[32]; for(int x=0;x<A;x++){ G[x]=0; for(u32 m=Q;m;m&=m-1) G[x]|=M[x][__builtin_ctz(m)]; } for(u32 P:DA){ u32 F=0; for(u32 m=P;m;m&=m-1) F|=G[__builtin_ctz(m)]; bad+=cn.of(full&~F);} }
    big all=(big)DA.size()*DB.size()*nc; allO+=all*phi; solO+=(all-bad)*phi; if(d==L){allL=all;solL=all-bad;} }
  auto S=[](big x){ string s; if(!x) return string("0"); while(x){s+=char('0'+(int)(x%10));x/=10;} reverse(s.begin(),s.end()); return s; };
  printf("%d-%d-%d min %d: patterns %s solvable %s (%.4f) | mazes %s solvable %s %s\n",A,B,C,mn,S(allL).c_str(),S(solL).c_str(),(double)solL/(double)allL,S(allO/L).c_str(),S(solO/L).c_str(),allO%L||solO%L?"NOT WHOLE":""); }
