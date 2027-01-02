#define main main0
#include "ex.cpp"
#undef main
int main(int c,char**v){ int lo=atoi(v[1]),hi=atoi(v[2]); int cap=c>3?atoi(v[3]):0; long tot=0,bad=0,expl=0;
 for(int n=lo;n<=hi;n++)for(int N1=3;N1<=n-1;N1++){int N2=n+2-N1; if(N2<3||N2>N1)continue; for(int c1=1;c1<N1;c1++)for(int c2=1;c2<N2;c2++)for(int p=0;p<=n;p++)for(int b=0;b+p<=n;b++){int m=n-p-b; 
   if(cap && (b>=N2||m>=N1))continue;
   auto r=run(N1,c1,N2,c2,1,1,p,b,m); tot++; bool pred=false; if(r.total>1){ if(c1==1&&b>=N2/__gcd(c2,N2))pred=true; if(c2==1&&m>=N1/__gcd(c1,N1))pred=true; if(2*c2==N2&&2*c1<=N1&&b>=2)pred=true; if(2*c1==N1&&2*c2<=N2&&m>=2)pred=true; if(b>N2||m>N1)pred=true;}
   bool B=r.comps>1; bad+=B; expl+=B&&pred; if(B!=pred)printf("%s N1 %d c1 %d N2 %d c2 %d p %d b %d m %d comps %d big %zu/%zu iso %d\n",B?"UNEXPLAINED":"WRONGPRED",N1,c1,N2,c2,p,b,m,r.comps,r.big,r.total,r.iso); } }
 printf("total %ld bad %ld explained %ld\n",tot,bad,expl); }
