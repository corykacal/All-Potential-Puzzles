// longest induced path in a K by K grid (bars of K places, two of them), complete search with a count bound
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#ifndef K
#define K 6
#endif
typedef unsigned long long u64; u64 nb[K*K]; int best=0; u64 nodes=0; double TL; bool out=false;
// used: path cells and their neighbours that are closed
void rec(int c,u64 closed,int len){nodes++;if((nodes&0xfffff)==0&&clock()/(double)CLOCKS_PER_SEC>TL)out=true;if(out)return;if(len>best){best=len;}
  u64 m=nb[c]&~closed;u64 cl=closed|nb[c];int fr=__builtin_popcountll(~cl&((K*K==64)?~0ull:((1ull<<(K*K))-1)));
  if(len+1+fr<=best)return;
  while(m){int d=__builtin_ctzll(m);m&=m-1;rec(d,cl,len+1);}}
int main(int c,char**v){TL=atof(v[1]);for(int i=0;i<K*K;i++){nb[i]=0;int x=i%K,y=i/K;if(x)nb[i]|=1ull<<(i-1);if(x<K-1)nb[i]|=1ull<<(i+1);if(y)nb[i]|=1ull<<(i-K);if(y<K-1)nb[i]|=1ull<<(i+K);}
  for(int i=0;i<K*K;i++){int x=i%K,y=i/K;if(2*x>K-1||2*y>K-1||y>x)continue;rec(i,1ull<<i,0);}
  printf("%s K=%d longest %d nodes %llu\n",out?"TIMEOUT":"COMPLETE",K,best,nodes);}
