// one plate, k magnets with symmetric couplings and dead zones: longest period under pressing
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int k=atoi(v[1]);int R=atoi(v[2]);long T=atol(v[3]);int dz=atoi(v[4]);mt19937_64 g(atoi(v[5]));
 auto r=[&](int a,int b){return (int)(a+g()%(b-a+1));};int best=0;map<int,long> hist;
 int K=1<<k;
 for(long t=0;t<T;t++){int J[6][6]={},p[6],on[6],off[6];
  for(int i=0;i<k;i++){for(int j=i+1;j<k;j++)J[i][j]=J[j][i]=r(-R,R);p[i]=r(-R,R);int lim=R*k;on[i]=r(-lim,lim);off[i]=dz?on[i]-r(0,dz):on[i];}
  // rest map
  int rest[2][64];bool ok=true;
  static int st[2][64];
  for(int x=0;x<2&&ok;x++){vector<int> memo(K,-2);
   function<int(int)> f=[&](int m)->int{if(memo[m]!=-2)return memo[m];int res=-1;bool any=false;
    for(int i=0;i<k;i++){int F=p[i]*x;for(int j=0;j<k;j++)if(m>>j&1)F+=J[i][j];
     bool w=(m>>i&1)?F<off[i]:F>=on[i];if(w){any=true;int q=f(m^(1<<i));if(q==-3)return memo[m]=-3;if(res==-1)res=q;else if(res!=q)return memo[m]=-3;}}
    if(!any)res=m;return memo[m]=res;};
   for(int m=0;m<K;m++)rest[x][m]=f(m);}
  // orbit from each rest state at 0
  for(int m=0;m<K;m++)if(rest[0][m]==m){int a=m;bool good=true;int len=0;
    do{int b=rest[1][a];if(b<0){good=false;break;}a=rest[0][b];if(a<0){good=false;break;}len++;}while(a!=m&&len<K+1);
    if(good&&a==m){hist[len]++;if(len>best){best=len;printf("k=%d period %d start %d\n J:",k,len,m);for(int i=0;i<k;i++){for(int j=0;j<k;j++)printf("%d ",J[i][j]);printf("| p %d on %d off %d\n   ",p[i],on[i],off[i]);}
     int z=m;for(int s=0;s<len;s++){printf(" %d ->",z);z=rest[1][z];printf("[%d] ->",z);z=rest[0][z];}puts("");fflush(stdout);}}}
 }
 for(auto&h:hist)printf("period %d: %ld\n",h.first,h.second);}
