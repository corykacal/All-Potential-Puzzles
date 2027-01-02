#include "eng.hpp"
// rings through ONE common place 0, lengths L[i], doors at edge (0->1) of each; shape i passes ring i only, last shape = pin passes all. all supplies.
int main(int c,char**v){ int m=atoi(v[1]); int hi=atoi(v[2]); u64 cap=atoll(v[3]); long t=0,w=0;
 vector<int>L(m); function<void(int)> rec=[&](int i){ if(i==m){ int n=1;for(int x:L)n+=x-1; if(n>hi)return; 
   vector<int>cnt(m+1); function<void(int,int)> r2=[&](int j,int left){ if(j==m){cnt[m]=left; double lg=lgamma(n+1);for(int x:cnt)lg-=lgamma(x+1); if(exp(lg)>cap)return; 
      Board B;B.n=n;B.cnt=cnt;int id=1;for(int x:L){vector<int>R(x);R[0]=0;for(int k=1;k<x;k++)R[k]=id++;B.ring.push_back(R);} B.init(); vector<Board::Door>D; for(int q=0;q<m;q++)D.push_back({q,0,(1u<<q)|(1u<<m)}); u32 k=B.comps(D); 
      bool pred=true; for(int q=0;q<m;q++)if(cnt[q]>L[q]-1)pred=false; t++; if((k==1)!=pred){w++; printf("L");for(int x:L)printf(" %d",x);printf(" supply");for(int x:cnt)printf(" %d",x);printf(" comps %u pred %d\n",k,pred);} return;}
     for(int x=1;x<left;x++){cnt[j]=x;r2(j+1,left-x);} }; r2(0,n); return;} for(int x=(i?L[i-1]:2);x<=hi;x++){L[i]=x;rec(i+1);} }; rec(0); printf("m=%d checked %ld wrong %ld\n",m,t,w);}
