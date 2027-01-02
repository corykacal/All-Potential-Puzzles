// abstract ring of moons. type = L | R<<1 | C<<2. set = 8-bit mask of types.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned char u8; typedef unsigned int u32;
int n; vector<short> D; vector<u32> Q;
int depth(const int*S,int cap,long*cnt=0){ // max BFS distance from goal
  size_t N=1u<<(3*n); D.assign(N,-1); Q.clear();
  // enumerate goal states: types with C
  vector<u32> cur={0};
  for(int i=0;i<n;i++){vector<u32> nx;for(u32 s:cur)for(int t=4;t<8;t++)if(S[i]>>t&1)nx.push_back(s|(t<<(3*i)));cur=nx;}
  for(u32 s:cur){bool ok=true;for(int i=0;i<n;i++){int j=(i+1)%n;int R=s>>(3*i+1)&1,L=s>>(3*j)&1;if(!R&&!L){ok=false;break;}}if(ok){D[s]=0;Q.push_back(s);}}
  int m=0;
  for(size_t h=0;h<Q.size();h++){u32 s=Q[h];int d=D[s];m=d;
    for(int i=0;i<n;i++){int a=(i+n-1)%n,b=(i+1)%n;if(!(s>>(3*a+1)&1)||!(s>>(3*b)&1))continue;
      u32 base=s&~(7u<<(3*i));for(int t=0;t<8;t++)if(S[i]>>t&1){u32 x=base|(t<<(3*i));if(D[x]<0){D[x]=d+1;Q.push_back(x);}}}}
  if(cnt)*cnt=Q.size();
  return Q.empty()?-1:m;}
int main(int c,char**v){n=atoi(v[1]);string mode=v[2];
  if(mode=="all"){int best=0;map<int,long>byTwo;array<int,16>two{};two.fill(-1);long k=0;
    vector<int>S(n);
    function<void(int)>rec=[&](int i){if(i==n){k++;int d=depth(S.data(),0);int t=0;for(int j=0;j<n;j++)t+=(S[j]&0x88)!=0;if(d>two[t])two[t]=d;if(d>best){best=d;printf("%d:",d);for(int x:S)printf(" %02x",x);puts("");fflush(stdout);}return;}
      for(int m=1;m<256;m++){if(i&&m<S[0])continue;if(!(m&0xf0))continue;S[i]=m;rec(i+1);}};
    rec(0);printf("n=%d sets %ld best %d; by two-sided:",n,k,best);for(int t=0;t<=n;t++)printf(" %d",two[t]);puts("");}
  else{unsigned seed=atoi(v[3]);double secs=atof(v[4]);int minTwo=c>5?atoi(v[5]):0;int maxTwo=c>6?atoi(v[6]):n;mt19937 r(seed);int best=-1;auto t0=clock();long ev=0;
    auto two=[&](vector<int>&S){int t=0;for(int x:S)t+=(x&0x88)!=0;return t;};
    while((clock()-t0)/(double)CLOCKS_PER_SEC<secs){vector<int>S(n);do{for(auto&x:S){x=(r()%255)+1;if(r()%2)x&=~0x88;if(!(x&0xf0))x|=1<<(4+r()%3);}}while(two(S)<minTwo||two(S)>maxTwo);
      int d=depth(S.data(),0);int stall=0;
      while(stall<400&&(clock()-t0)/(double)CLOCKS_PER_SEC<secs){auto T=S;int k=1+r()%3;while(k--)T[r()%n]^=1<<(r()%8);bool ok=true;for(int x:T)if(!(x&0xf0))ok=false;if(!ok||two(T)<minTwo||two(T)>maxTwo){continue;}
        int e=depth(T.data(),0);ev++;if(e>=d){if(e>d)stall=0;else stall++;S=T;d=e;}else stall++;
        if(d>best){best=d;printf("%d:",d);for(int x:S)printf(" %02x",x);printf("  two=%d\n",two(S));fflush(stdout);}}}
    printf("n=%d climb best %d evals %ld\n",n,best,ev);}
}
