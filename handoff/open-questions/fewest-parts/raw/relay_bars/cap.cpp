// growth of subsets of an h-row strip all of whose pieces reach the top or bottom row. usage: cap h [maxiter]
#include <bits/stdc++.h>
using namespace std; typedef vector<signed char> S;
int h;
bool nxt(const S&a,int mask,S&b){ // labels: -1 closed,0 touched,>0 open piece
  int par[40]; iota(par,par+40,0); function<int(int)> f=[&](int x){return par[x]==x?x:par[x]=f(par[x]);};
  auto un=[&](int x,int y){x=f(x);y=f(y); if(x==y)return; if(x<y)par[y]=x; else par[x]=y;}; // 0 is smallest
  int mx=0; for(auto c:a)mx=max(mx,(int)c);
  int run[20]; int id=mx; for(int i=0;i<h;i++){ if(mask>>i&1){ if(i&&(mask>>(i-1)&1)) run[i]=run[i-1]; else run[i]=++id; } else run[i]=-1;}
  vector<char> seen(mx+1,0);
  for(int i=0;i<h;i++) if(run[i]>0){ if(a[i]>=0){un(a[i],run[i]); seen[a[i]]=1;} if(i==0||i==h-1) un(0,run[i]); }
  for(int l=1;l<=mx;l++) if(f(l)==l||true){ if(!seen[l]) return false; }
  b.assign(h,-1); map<int,int> ren; ren[0]=0; int k=0;
  for(int i=0;i<h;i++) if(run[i]>0){int r=f(run[i]); if(!ren.count(r)) ren[r]=++k; b[i]=ren[r];}
  return true;}
int main(int c,char**v){ h=atoi(v[1]); int it=c>2?atoi(v[2]):200; map<S,int> ix; vector<S> st; vector<vector<int>> to;
  auto get=[&](const S&s){auto r=ix.emplace(s,st.size()); if(r.second)st.push_back(s); return r.first->second;};
  get(S(h,-1)); for(size_t i=0;i<st.size();i++){ vector<int> t; S b; for(int m=0;m<1<<h;m++){S a=st[i]; if(nxt(a,m,b)) t.push_back(get(b));} to.push_back(t);} 
  int n=st.size(); vector<double> x(n,1),y(n); double lo=0,hi=0;
  for(int k=0;k<it;k++){ double mx=0; lo=1e300;hi=0; for(int i=0;i<n;i++){double s=0; for(int j:to[i])s+=x[j]; y[i]=s; mx=max(mx,s); lo=min(lo,s/x[i]); hi=max(hi,s/x[i]);} for(int i=0;i<n;i++)x[i]=y[i]/mx; if(hi-lo<1e-9*hi)break;}
  // exact certificate with integers
  vector<__int128> z(n); for(int i=0;i<n;i++) z[i]=(long long)ceil(x[i]*1e12)+1; long long D=1000000000LL; long long num=(long long)ceil(hi*D*(1+1e-7)); bool ok=true;
  for(int i=0;i<n;i++){__int128 s=0; for(int j:to[i])s+=z[j]; if(s*D>z[i]*(__int128)num) ok=false;}
  double lam=(double)num/D; printf("h=%d states=%d lambda in [%.9f,%.9f] certified %d  kappa_h=%.6f const=%.6f\n",h,n,lo,hi,ok,log2(lam)/h,sqrt(1.5*h/log2(lam)));}
