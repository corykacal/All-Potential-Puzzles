// block-periodic theta search: m rows (m-1 = r independent), each row in Z[z]^r degree<=D
// rows p_1..p_{m-1} from V, p_m = -sum. cost = lens: first row direct (len 1), others len 2.
// compute det poly of p_1..p_r, rate = (log2 M - v2(content))/cost
#include <bits/stdc++.h>
using namespace std;
int r,D,NR; // NR = norm of each row allowed max
typedef vector<int> Vec; // length r*(D+1)
vector<Vec> V;
int N=128; vector<complex<double>> W;
void gen(Vec&cur,int i,int rem){ if(i==(int)cur.size()){ int n=0; for(int x:cur) n+=abs(x); if(n>=1) V.push_back(cur); return;} for(int c=-rem;c<=rem;c++){cur[i]=c;gen(cur,i+1,rem-abs(c));} cur[i]=0;}
int norm(const Vec&v){int n=0;for(int x:v)n+=abs(x);return n;}
// poly ops
typedef vector<long long> P;
P mul(const P&a,const P&b){P c(a.size()+b.size()-1,0);for(size_t i=0;i<a.size();i++)if(a[i])for(size_t j=0;j<b.size();j++)c[i+j]+=a[i]*b[j];return c;}
P add(const P&a,const P&b,int s=1){P c(max(a.size(),b.size()),0);for(size_t i=0;i<a.size();i++)c[i]+=a[i];for(size_t i=0;i<b.size();i++)c[i]+=s*b[i];return c;}
P ent(const Vec&v,int k){return P(v.begin()+k*(D+1),v.begin()+(k+1)*(D+1));}
P detp(vector<vector<P>>&M){int n=M.size(); if(n==1) return M[0][0]; if(n==2) return add(mul(M[0][0],M[1][1]),mul(M[0][1],M[1][0]),-1);
 P res(1,0); for(int j=0;j<n;j++){ vector<vector<P>> S; for(int i=1;i<n;i++){vector<P> row; for(int k=0;k<n;k++) if(k!=j) row.push_back(M[i][k]); S.push_back(row);} P t=mul(M[0][j],detp(S)); res=add(res,t,(j%2)?-1:1);} return res;}
double logM(const P&p){ // numeric Mahler via roots-of-unity average, log2
 double s=0; for(int t=0;t<N;t++){ complex<double> z=1,acc=0; for(size_t i=0;i<p.size();i++){acc+=double(p[i])*z; z*=W[t];} double a=abs(acc); if(a<1e-9) a=1e-9; s+=log2(a);} return s/N;}
int v2c(const P&p){ long long g=0; for(auto x:p) g=__gcd(g,llabs(x)); if(!g) return 99; int v=0; while(g%2==0){g/=2;v++;} return v;}
int main(int argc,char**argv){ r=atoi(argv[1]); D=atoi(argv[2]); NR=atoi(argv[3]); int maxcost=atoi(argv[4]);
 for(int t=0;t<N;t++) W.push_back(polar(1.0,2*M_PI*(t+0.5)/N));
 Vec cur(r*(D+1),0); gen(cur,0,NR); fprintf(stderr,"V=%zu\n",V.size());
 int m=r+1; vector<int> idx(r); double best=0;
 // enumerate nondecreasing index tuples
 function<void(int,int,Vec&,int)> rec=[&](int i,int start,Vec&sum,int cst){
   if(cst>maxcost) return;
   if(i==r){ Vec last(sum.size()); for(size_t k=0;k<sum.size();k++) last[k]=-sum[k]; int nl=norm(last); if(nl==0) return;
     // try each row as the direct (length 1) one: choose max norm row as direct
     int tot=cst; // all rows length 2 so far: cost 2*(n-2)+ each
     int c2last=2*max(0,nl-2); int maxsave=0; // direct saves (L-2)+ relative to length 2
     int mx=max(0,nl-2); for(int j=0;j<r;j++) mx=max(mx,max(0,norm(V[idx[j]])-2));
     int cost=tot+c2last-mx; if(cost<=0||cost>maxcost) return;
     vector<vector<P>> M(r,vector<P>(r)); for(int a=0;a<r;a++)for(int b=0;b<r;b++) M[a][b]=ent(V[idx[a]],b);
     P d=detp(M); int v=v2c(d); if(v==99) return; double L=logM(d)-v; double rate=L/cost;
     if(rate>best-1e-9 && L>0.5){ best=max(best,rate); printf("%.4f cost=%d L=%.3f :",rate,cost,L); for(int j=0;j<r;j++){printf(" [");for(int x:V[idx[j]])printf("%d,",x);printf("]");} printf(" last ["); for(int x:last)printf("%d,",x); printf("]\n"); fflush(stdout);} return; }
   for(int j=start;j<(int)V.size();j++){ idx[i]=j; Vec s2=sum; for(size_t k=0;k<s2.size();k++) s2[k]+=V[j][k]; rec(i+1,j,s2,cst+2*max(0,norm(V[j])-2)); }
 };
 Vec z(r*(D+1),0); rec(0,0,z,0);
}
