#define main main0
#include "ex.cpp"
#undef main
int main(int c,char**v){int N1=atoi(v[1]),c1=atoi(v[2]),N2=atoi(v[3]),c2=atoi(v[4]);int ok=0,sh=0,both=0,fro=0;
 auto pa=[&](int i){i=(i+N1)%N1;return i==0?-1:i==c1?-2:i;};auto pb=[&](int i){i=(i+N2)%N2;return i==0?-1:i==c2?-2:100+i;};
 for(int a=0;a<N1;a++)for(int b=0;b<N2;b++){bool s=false;for(int x:{pa(a-1),pa(a)})for(int y:{pb(b-1),pb(b)})s|=x==y; auto r=run(N1,c1,N2,c2,a,b,2,N1-2,N2-2);ok+=r.comps==1;sh+=s;both+=s&&r.comps==1;fro+=r.iso>0;}
 printf("%d %d %d %d: %d placements, all solvable %d, share %d, both %d, with a frozen mix %d\n",N1,c1,N2,c2,N1*N2,ok,sh,both,fro);}
