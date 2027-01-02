// single theta: m rows in Z^k (k=m-1), last row = -sum is the direct edge.
// cost = 2*sum_{i<m}(L_i-2)+ + (L_m-2)+. Record best odd exponent per cost.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 LL;
int k,NMAX,CMAX; vector<vector<int>> V; vector<int> Vn;
void gen(vector<int>&c,int i,int rem){ if(i==k){int n=0;for(int x:c)n+=abs(x); if(n>0)V.push_back(c); return;} for(int x=-rem;x<=rem;x++){c[i]=x;gen(c,i+1,rem-abs(x));} c[i]=0;}
ll detm(vector<vector<ll>> a){ int n=a.size(); // Bareiss
 ll sign=1, prev=1; for(int i=0;i<n;i++){ int p=i; while(p<n&&a[p][i]==0)p++; if(p==n) return 0; if(p!=i){swap(a[p],a[i]);sign=-sign;}
  for(int j=i+1;j<n;j++){ for(int l=i+1;l<n;l++){ LL v=(LL)a[j][l]*a[i][i]-(LL)a[j][i]*a[i][l]; a[j][l]=(ll)(v/prev);} a[j][i]=0;} prev=a[i][i]; }
 return sign*a[n-1][n-1]; }
ll oddp(ll x){x=llabs(x); while(x&&x%2==0)x/=2; return x;}
map<int,ll> best; map<int,vector<vector<int>>> ex;
vector<int> rows;
void evalf(){ int m=k+1; vector<int> last(k,0); for(int r:rows) for(int j=0;j<k;j++) last[j]-=V[r][j];
 int Ll=0; for(int x:last)Ll+=abs(x); int cost=max(0,Ll-2); for(int r:rows) cost+=2*max(0,Vn[r]-2); if(cost>CMAX) return;
 // all m rows; lattice index: choose k independent -> exponent = largest invariant factor.
 vector<vector<ll>> A; for(int r:rows){A.push_back(vector<ll>(V[r].begin(),V[r].end()));}
 ll D=detm(A); if(D==0){ // try replacing a row with last
   bool ok=false; for(int i=0;i<k&&!ok;i++){ auto B=A; B[i]=vector<ll>(last.begin(),last.end()); D=detm(B); if(D) {A=B;ok=true;} } if(!ok) return; }
 ll od=oddp(D); if(od<=1) return;
 // gcd of (k-1)-minors of full m x k matrix (row lattice same as A's since last dependent) -> use A
 ll g=0; for(int i=0;i<k&&g!=1;i++) for(int j=0;j<k&&g!=1;j++){ vector<vector<ll>> B; for(int a=0;a<k;a++) if(a!=i){vector<ll> row; for(int b=0;b<k;b++) if(b!=j) row.push_back(A[a][b]); B.push_back(row);} g=__gcd(g,llabs(k>1?detm(B):1)); }
 ll e=oddp(llabs(D)/g);
 if(e>best[cost]){best[cost]=e; vector<vector<int>> w; for(int r:rows) w.push_back(V[r]); w.push_back(last); ex[cost]=w;}
}
void rec(int i,int start,int cst){ if(cst>CMAX) return; if(i==k){evalf();return;} for(int j=start;j<(int)V.size();j++){rows.push_back(j); rec(i+1,j,cst+2*max(0,Vn[j]-2)); rows.pop_back();} }
int main(int argc,char**argv){ k=atoi(argv[1]); NMAX=atoi(argv[2]); CMAX=atoi(argv[3]);
 vector<int> c(k,0); gen(c,0,NMAX); for(auto&v:V){int n=0;for(int x:v)n+=abs(x);Vn.push_back(n);} fprintf(stderr,"V=%zu\n",V.size());
 // canonical first row: nonincreasing nonneg
 for(int j=0;j<(int)V.size();j++){ bool can=true; for(int t=0;t<k;t++){ if(V[j][t]<0) can=false; if(t&&V[j][t]>V[j][t-1]) can=false;} if(!can) continue; rows.push_back(j); rec(1,0,2*max(0,Vn[j]-2)); rows.pop_back(); }
 ll run=0; for(auto&[c,e]:best){ printf("cost %d best odd exponent %lld (log2 %.3f, cost/log %.3f) :",c,e,log2((double)e),c/log2((double)e)); for(auto&w:ex[c]){printf(" (");for(int x:w)printf("%d,",x);printf(")");} printf("\n");}
}
