#define main main0
#include "moons.cpp"
#undef main
int main(){ for(n=3;n<=8;n++){vector<int>S={0xdf,0x5b,0x72};while((int)S.size()<n)S.push_back(0x42);long c;int d=depth(S.data(),0,&c);printf("n=%d depth %d (4n-5=%d)\n",n,d,4*n-5);}
 // small random per k
 mt19937 r(5); for(n=3;n<=5;n++){map<int,int>m;long N=n==5?300000:2000000;for(long i=0;i<N;i++){vector<int>S(n);int k=0;for(auto&x:S){x=r()%255+1;if(r()%2)x&=~0x88;if(!(x&0xf0))x|=0x10<<(r()%3);k+=(x&0x88)!=0;}int d=depth(S.data(),0);if(d>m[k])m[k]=d;}for(auto&p:m)printf("n=%d k=%d max %d (4n-2k-1=%d)\n",n,p.first,p.second,4*n-2*p.first-1);}
}
