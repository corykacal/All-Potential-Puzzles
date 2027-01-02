#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <random>
int main(int n,char**a){int P=atoi(a[1]),C=atoi(a[2]),M=1<<C,out=atoi(a[3]);std::mt19937 R(atoi(a[4]));
 std::uniform_real_distribution<double>U(0,1);int best=999;
 for(int rep=0;rep<200000;rep++){int c[256];int cnt[256][16]={};
  auto cost=[&](int v){if(c[v]==P)return 0;int s=0;for(int d=0;d<P;d++)if(d!=c[v]&&!cnt[v][d])s++;return s;};
  for(int v=0;v<M;v++)c[v]=R()%P; for(int v=0;v<M;v++)for(int i=0;i<C;i++)cnt[v][c[v^(1<<i)]]++;
  int b=0;for(int v=0;v<M;v++)b+=cost(v);int used=M;
  for(double T=0.7;T>0.12;T*=0.99998){int v=R()%M,o=c[v],nw=R()%(P+out);if(nw==o)continue;if(nw==P&&used<=(M/2))continue;
   int before=cost(v);for(int i=0;i<C;i++)before+=cost(v^(1<<i));
   c[v]=nw;for(int i=0;i<C;i++){cnt[v^(1<<i)][o]--;cnt[v^(1<<i)][nw]++;}
   int after=cost(v);for(int i=0;i<C;i++)after+=cost(v^(1<<i));
   if(after<=before||U(R)<exp((before-after)/T)){b+=after-before;used+=(o==P)-(nw==P);}
   else{c[v]=o;for(int i=0;i<C;i++){cnt[v^(1<<i)][o]++;cnt[v^(1<<i)][nw]--;}}
   if(!b){printf("FOUND used=%d:",used);for(int v=0;v<M;v++)printf(" %d",c[v]==P?-1:c[v]);puts("");return 0;}
   if(b<best){best=b;}}
 if(rep%20==19){fprintf(stderr,"%d best %d\n",rep,best);} }
}
