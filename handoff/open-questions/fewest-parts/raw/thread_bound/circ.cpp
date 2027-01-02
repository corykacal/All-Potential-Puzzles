// circulant C(J), one vertex class, r=|J|-1 gens per period. rows b_j in Z[v]^r (window deg<=D) norm<=NR.
// Kirchhoff: sum_j S_j(v) b_j = 0, S_j=1+..+v^{j-1}. J must contain 1: b_1 = -sum_{j>1} S_j b_j.
// r=2 only here: J={1,j2,j3}
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<ll> P;
int D,NR,r=2; vector<vector<P>> V;
P mul(const P&a,const P&b){P c(a.size()+b.size()-1,0);for(size_t i=0;i<a.size();i++)if(a[i])for(size_t j=0;j<b.size();j++)c[i+j]+=a[i]*b[j];return c;}
P add(const P&a,const P&b,int s=1){P c(max(a.size(),b.size()),0);for(size_t i=0;i<a.size();i++)c[i]+=a[i];for(size_t i=0;i<b.size();i++)c[i]+=s*b[i];return c;}
ll nrm(const P&p){ll n=0;for(auto x:p)n+=llabs(x);return n;}
int N=256; vector<complex<double>> W;
double logM(const P&p){ double s=0; for(int t=0;t<N;t++){ complex<double> z=1,acc=0; for(size_t i=0;i<p.size();i++){acc+=double(p[i])*z; z*=W[t];} double a=abs(acc); if(a<1e-12) a=1e-12; s+=log2(a);} return s/N;}
int v2c(const P&p){ ll g=0; for(auto x:p) g=__gcd(g,llabs(x)); if(!g) return 99; int v=0; while(g%2==0){g/=2;v++;} return v;}
int main(int argc,char**argv){ int j2=atoi(argv[1]), j3=atoi(argv[2]); D=atoi(argv[3]); NR=atoi(argv[4]); int B1=atoi(argv[5]);
 for(int t=0;t<N;t++) W.push_back(polar(1.0,2*M_PI*(t+0.37)/N));
 int n=2*(D+1); vector<int> c(n,0);
 function<void(int,int)> gen=[&](int i,int rem){ if(i==n){int s=0;for(int x:c)s+=abs(x); if(s==NR){ vector<P> v(2); for(int k=0;k<2;k++) v[k]=P(c.begin()+k*(D+1),c.begin()+(k+1)*(D+1)); V.push_back(v);} return;} for(int x=-rem;x<=rem;x++){c[i]=x;gen(i+1,rem-abs(x));} c[i]=0;};
 gen(0,NR); fprintf(stderr,"V=%zu\n",V.size());
 P S2(j2,1),S3(j3,1); double best=0.30;
 for(auto&a:V) for(auto&b:V){ P b10=add(mul(S2,a[0]),mul(S3,b[0])), b11=add(mul(S2,a[1]),mul(S3,b[1])); ll n1=nrm(b10)+nrm(b11); if(n1>B1) continue;
   int cost=(NR-2)*2+max(0LL,n1-2); P det=add(mul(a[0],b[1]),mul(a[1],b[0]),-1); int v=v2c(det); if(v==99) continue; double L=logM(det)-v; double rate=L/cost;
   if(rate>best-1e-6){ best=max(best,rate); printf("%.4f cost=%d L=%.3f a=",rate,cost,L); for(auto&p:a){printf("(");for(auto x:p)printf("%lld,",x);printf(")");} printf(" b="); for(auto&p:b){printf("(");for(auto x:p)printf("%lld,",x);printf(")");} printf(" det=("); for(auto x:det)printf("%lld,",x); printf(")\n"); fflush(stdout);} }
}
