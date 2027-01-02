// as period.cpp, but the most pushed magnet flips first
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int k=atoi(v[1]);int R=atoi(v[2]);long T=atol(v[3]);int dz=atoi(v[4]);mt19937_64 g(atoi(v[5]));
 auto r=[&](int a,int b){return (int)(a+g()%(b-a+1));};map<int,long> hist;map<int,long> indep;
 int K=1<<k;
 for(long t=0;t<T;t++){int J[6][6]={},p[6],on[6],off[6];
  for(int i=0;i<k;i++){for(int j=i+1;j<k;j++)J[i][j]=J[j][i]=r(-R,R);p[i]=r(-R,R);int s=p[i]>0?p[i]:0,n=p[i]<0?p[i]:0;for(int j=0;j<k;j++)(J[i][j]>0?s:n)+=J[i][j];on[i]=r(n,s+1);off[i]=dz?on[i]-r(0,dz):on[i];}
  int rest[2][64];
  for(int x=0;x<2;x++)for(int m0=0;m0<K;m0++){int m=m0;while(1){int bi=-1,be=-1;for(int i=0;i<k;i++){int F=p[i]*x;for(int j=0;j<k;j++)if(m>>j&1)F+=J[i][j];
     int e=(m>>i&1)?off[i]-F-1:F-on[i];if(e>be){be=e;bi=i;}}if(bi<0)break;m^=1<<bi;}rest[x][m0]=m;}
  for(int m=0;m<K;m++)if(rest[0][m]==m){int a=m;int len=0;do{a=rest[0][rest[1][a]];len++;}while(a!=m&&len<K+1);
    if(a==m){hist[len]++;if(len>1&&hist[len]<3){printf("k=%d period %d start %d\n J:",k,len,m);for(int i=0;i<k;i++){for(int j=0;j<k;j++)printf("%d ",J[i][j]);printf("| p %d on %d off %d\n   ",p[i],on[i],off[i]);}
     int z=m;for(int s=0;s<len;s++){printf(" %d ->",z);z=rest[1][z];printf("[%d] ->",z);z=rest[0][z];}puts("");fflush(stdout);}}}
 }
 for(auto&h:hist)printf("period %d: %ld\n",h.first,h.second);}
