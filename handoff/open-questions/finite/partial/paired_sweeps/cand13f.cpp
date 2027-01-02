#include "fast.hpp"
// double broom: e=0, inner a_k=1..4, outer a_k=5..8, b_k=9..12
int main(int c,char**v){ int n=13; double secs=atof(v[1]); mt19937 rng(atoi(v[2])); clock_t t0=clock(); long t=0,bad=0;
  while((clock()-t0)/(double)CLOCKS_PER_SEC<secs){ int opt=3; Fast q; q.init(n); int K=0; auto G=[&](int a,int b){q.eg(a,b);K++;}; auto H=[&](int a,int b){q.eh(a,b);K++;};
    for(int k=1;k<=4;k++){ if(rng()&1){G(4+k,8+k);G(k,0);} else {G(4+k,0);G(k,8+k);} H(k,4+k);} if(opt&1)G(2,3); if(opt&2)G(11,12);
    vector<int> a{0,1,2,3,4},b{0,9,10,11,12}; shuffle(a.begin(),a.end(),rng); shuffle(b.begin(),b.end(),rng); H(a[0],a[1]);H(a[2],a[3]);H(b[0],b[1]);H(b[2],b[3]);
    int cost=4*n+2-K; double s=clock(); int r=q.gain(2); t++; if(r<K-2){bad++; printf("COUNTEREXAMPLE cost %d K %d r %d  A:(%d %d)(%d %d) B:(%d %d)(%d %d) viable %ld G:",cost,K,r,a[0],a[1],a[2],a[3],b[0],b[1],b[2],b[3],q.viable); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(q.g[i]>>j&1)printf(" %d-%d",i,j); puts("");} 
    if(t<4)printf("time %.2f viable %ld r %d need %d\n",(clock()-s)/CLOCKS_PER_SEC,q.viable,r,K-2); fflush(stdout); }
  printf("tested %ld bad %ld\n",t,bad);}
