#define LIB
#include "search.cpp"
// reads shapes, prints depth histogram and the nicest starts
int main(int c,char**v){ N=5; R=atof(v[1]); P[0]=1; for(int i=1;i<8;i++)P[i]=P[i-1]*S; vector<Dragon> g(N); for(auto&d:g) scanf("%lf,%lf,%lf,%lf,%lf,%lf",&d.nl,&d.k1,&d.k2,&d.ta,&d.tl,&d.tk);
 Model m; build(g,m); Res r=solve(m); map<int,array<long,6>> H; for(u32 s:q) H[dist_[s]][over(m,s)]++; for(auto&h:H){printf("%d:",h.first); for(long x:h.second)printf(" %ld",x); puts("");}
 for(int o=5;o>=4;o--){ int k=0; for(size_t h=q.size();h-->0&&k<6;) if(over(m,q[h])==o&&(k==0||h%7==0)){k++; u32 s=q[h]; printf("START over %d dist %d :",o,dist_[s]); for(int i=0;i<N;i++){printf(" %d",s%S*15);s/=S;} puts("");} } }
