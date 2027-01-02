// BFS with own encoding. n boxes, clip limit B. compares to formulas
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n,B; vector<u64> F;
int rk(const int*p,int m){int r=0;for(int i=0;i<m;i++){int c=0;for(int j=i+1;j<m;j++)c+=p[j]<p[i];r+=c*F[m-1-i];}return r;}
void unrk(int r,int*p,int m){vector<int>a(m);iota(a.begin(),a.end(),0);for(int i=0;i<m;i++){int q=r/F[m-1-i];r%=F[m-1-i];p[i]=a[q];a.erase(a.begin()+q);}}
int main(int c,char**v){n=atoi(v[1]);B=atoi(v[2]);F={1};for(int i=1;i<=12;i++)F.push_back(F.back()*i);
 int m=n+1;vector<int>sets,idx(1<<n,-1);for(int s=0;s<1<<n;s++)if(__builtin_popcount(s)<=B){idx[s]=sets.size();sets.push_back(s);}
 size_t K=sets.size(),T=F[m]*K;vector<int8_t>d(T,-1);vector<u64>w(T,0);vector<unsigned>q;q.reserve(T);
 int id[12];iota(id,id+12,0);size_t s0=rk(id,m)*K+idx[0];d[s0]=0;w[s0]=1;q.push_back(s0);
 for(size_t h=0;h<q.size();h++){size_t x=q[h];int p[12];unrk(x/K,p,m);int s=sets[x%K];
  for(int i=0;i<n;i++){int t=s^(1<<i);if(idx[t]<0)continue;swap(p[0],p[i+1]);size_t y=(size_t)rk(p,m)*K+idx[t];swap(p[0],p[i+1]);
   if(d[y]<0){d[y]=d[x]+1;q.push_back(y);}if(d[y]==d[x]+1)w[y]+=w[x];}}
 long bad=0,ok=0,reach=0;u64 show=0;
 for(size_t r=0;r<F[m];r++){int p[12];unrk(r,p,m);size_t x=r*K+idx[0];if(p[0]!=0){continue;}
  vector<int>len;vector<char>sn(m,0);for(int i=1;i<m;i++)if(!sn[i]){int l=0,j=i;while(!sn[j]){sn[j]=1;j=p[j];l++;}if(l>1)len.push_back(l);}
  int M=0,e=0;for(int l:len){M+=l;e+=l%2==0;}
  bool feas=e%2==0&&(B>=2||M==0);
  if((d[x]>=0)!=feas){bad++;continue;}if(!feas)continue;reach++;
  int want=B==2?2*M+e:B>=3?2*M:0;if(d[x]!=want){bad++;printf("cost bad %d %d\n",d[x],want);continue;}
  if(B==2){int A=len.size()-e+e/2;u64 pr=F[A];vector<u64>P(20,0);P[0]=1;for(int l:len){pr*=l;if(l%2==0)for(int k=10;k>0;k--)P[k]+=P[k-1]*l;}
   pr*=F[e/2]*P[e/2];if(pr!=w[x]){bad++;if(bad<5)printf("count bad\n");continue;}show=max(show,pr);}
  ok++;}
 // palm not home but closed : parity only
 printf("n=%d B=%d states %zu reached %zu goals ok %ld bad %ld maxcount %llu\n",n,B,T,q.size(),ok,bad,show);}
