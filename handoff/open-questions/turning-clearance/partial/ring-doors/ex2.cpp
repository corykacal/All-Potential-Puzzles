#define main main0
#include "ex.cpp"
#undef main
int main(int c,char**v){ int lo=atoi(v[1]),hi=atoi(v[2]),D=atoi(v[3]);
 for(int N1=3;N1<=hi;N1++)for(int N2=3;N2<=N1;N2++){int n=N1+N2-2; if(n<lo||n>hi||N1-N2>D)continue; printf("N1 %d N2 %d bad (c1,c2):",N1,N2); for(int c1=1;c1<N1;c1++)for(int c2=1;c2<N2;c2++){ auto r=run(N1,c1,N2,c2,1,1,2,N1-2,N2-2); if(r.comps>1)printf(" (%d,%d):%d,%zu/%zu,i%d",c1,c2,r.comps,r.big,r.total,r.iso);} puts(""); fflush(stdout);} }
