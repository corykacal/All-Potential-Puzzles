// systems found with the fixed order, tested for every order of flips
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int k=atoi(v[1]);int R=atoi(v[2]);long T=atol(v[3]);int dz=atoi(v[4]);mt19937_64 g(atoi(v[5]));
 auto r=[&](int a,int b){return (int)(a+g()%(b-a+1));};map<int,long> hist,indep;map<int,int> bestw;
 int K=1<<k;
 for(long t=0;t<T;t++){int J[6][6]={},p[6],on[6],off[6];int Rm=r(1,R);
  for(int i=0;i<k;i++){for(int j=i+1;j<k;j++)J[i][j]=J[j][i]=r(-Rm,Rm);p[i]=r(-Rm,Rm);int s=p[i]>0?p[i]:0,n=p[i]<0?p[i]:0;for(int j=0;j<k;j++)(J[i][j]>0?s:n)+=J[i][j];on[i]=s>n?r(n+1,s):s+1;off[i]=dz?on[i]-r(0,dz):on[i];}
  int rest[2][64];
  auto want=[&](int x,int m,int i){int F=p[i]*x;for(int j=0;j<k;j++)if(m>>j&1)F+=J[i][j];return (m>>i&1)?off[i]-F-1:F-on[i];};
  for(int x=0;x<2;x++)for(int m0=0;m0<K;m0++){int m=m0;while(1){int bi=-1,be=-1;for(int i=0;i<k;i++){int e=want(x,m,i);if(e>be){be=e;bi=i;}}if(bi<0)break;m^=1<<bi;}rest[x][m0]=m;}
  for(int m=0;m<K;m++)if(rest[0][m]==m){int a=m;int len=0;do{a=rest[0][rest[1][a]];len++;}while(a!=m&&len<K+1);
    if(a==m&&len>1){hist[len]++;
     // all orders
     auto reach=[&](int x,int s){set<int> seen{s},fin;vector<int> st{s};while(st.size()){int u=st.back();st.pop_back();bool any=false;for(int i=0;i<k;i++)if(want(x,u,i)>=0){any=true;int w=u^(1<<i);if(seen.insert(w).second)st.push_back(w);}if(!any)fin.insert(u);}return fin;};
     bool ok=true;int z=m;for(int s=0;s<len&&ok;s++){auto A=reach(1,z);if(A.size()!=1)ok=false;else{z=*A.begin();auto B=reach(0,z);if(B.size()!=1)ok=false;else z=*B.begin();}}
     if(!ok)continue;indep[len]++;int w=0;for(int i=0;i<k;i++){w+=abs(p[i]);for(int j=0;j<i;j++)w+=abs(J[i][j]);}
     if(!bestw.count(len)||w<bestw[len]){bestw[len]=w;printf("k=%d period %d start %d weight %d\n J:",k,len,m,w);for(int i=0;i<k;i++){for(int j=0;j<k;j++)printf("%d ",J[i][j]);printf("| p %d on %d off %d\n   ",p[i],on[i],off[i]);}
     int z=m;for(int s=0;s<len;s++){printf(" %d ->",z);z=rest[1][z];printf("[%d] ->",z);z=rest[0][z];}puts("");fflush(stdout);}}}
 }
 for(auto&h:hist)printf("period %d: %ld, any order %ld\n",h.first,h.second,indep[h.first]);}
