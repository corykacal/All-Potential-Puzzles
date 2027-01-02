// for a track given on stdin (n, L, poses) find the labelling of bar places by A, B, N with most alternations,
// no pose with both labels, no A next to B. Brute force over 3^(4n) with pruning by order of places.
#include <cstdio>
#include <vector>
#include <cstring>
#include <ctime>
using namespace std; int n,L; vector<vector<int>> P; int best=-1; int lab[20]; vector<int> bl; int endsB=-1; vector<int> bl2; double T0;
int cnt[400][2]; // labels per pose
bool addp(int it,int l){bool ok=true;int i=it/4,a=it%4;for(int t=0;t<L;t++)if(P[t][i]==a){cnt[t][l]++;}
  for(int t=0;t<L&&ok;t++)if(P[t][i]==a){if(cnt[t][1-l])ok=false;if(t&&cnt[t-1][1-l])ok=false;if(t+1<L&&cnt[t+1][1-l])ok=false;}return ok;}
void delp(int it,int l){int i=it/4,a=it%4;for(int t=0;t<L;t++)if(P[t][i]==a)cnt[t][l]--;}
long nodes=0;
void rec(int it){nodes++;if((nodes&0xfff)==0&&(clock()-T0)/CLOCKS_PER_SEC>40)return;
  if(it==4*n){int c=0,last=-1;for(int t=0;t<L;t++){int l=cnt[t][0]?0:cnt[t][1]?1:-1;if(l>=0){if(last>=0&&l!=last)c++;last=l;}}
    if(c>best){best=c;bl.assign(lab,lab+4*n);}
    bool be=cnt[0][1]&&cnt[L-1][1]; if(be&&c>endsB){endsB=c;bl2.assign(lab,lab+4*n);}return;}
  for(int l=0;l<2;l++){lab[it]=l;if(addp(it,l))rec(it+1);delp(it,l);} lab[it]=2;rec(it+1);}
int main(){T0=clock();if(scanf("%d %d",&n,&L)!=2)return 1;P.assign(L,vector<int>(n));for(auto&p:P)for(int&x:p)if(scanf("%d",&x)!=1)return 1;memset(cnt,0,sizeof cnt);rec(0);
  printf("n %d moves %d best alternations %d:",n,L-1,best);for(int i=0;i<4*n;i++){if(i%4==0)printf(" ");printf("%c","ABN"[bl[i]]);}printf("   both ends B: %d:",endsB);for(size_t i=0;i<bl2.size();i++){if(i%4==0)printf(" ");printf("%c","ABN"[bl2[i]]);}printf(" nodes %ld\n",nodes);}
