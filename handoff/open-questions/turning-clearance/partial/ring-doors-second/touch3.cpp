#include "eng.hpp"
// rings through ONE common place, doors right behind it. shapes = (pass set). random/all supplies over chosen shape lists.
int main(int c,char**v){ int m=atoi(v[1]); int hi=atoi(v[2]); u64 cap=atoll(v[3]); int maxk=atoi(v[4]); int zero=atoi(v[5]); long t=0,w=0; map<string,int> wr;
 int full=(1<<m)-1; vector<int>L(m); 
 auto test=[&](vector<int>&sh){ int k=sh.size(); int n=1;for(int x:L)n+=x-1; vector<int>cnt(k); function<void(int,int)> r2=[&](int j,int left){ if(j==k-1){cnt[j]=left; double lg=lgamma(n+1);for(int x:cnt)lg-=lgamma(x+1); if(exp(lg)>cap)return;
      Board B;B.n=n;B.cnt=cnt;int id=1;for(int x:L){vector<int>R(x);R[0]=0;for(int q=1;q<x;q++)R[q]=id++;B.ring.push_back(R);} B.init(); vector<Board::Door>D; for(int q=0;q<m;q++){u32 ms=0;for(int i=0;i<k;i++)if(sh[i]>>q&1)ms|=1u<<i; D.push_back({q,0,ms});} u32 kk=B.comps(D);
      bool pred=true; for(int R=0;R<full&&pred;R++){int l=1;for(int q=0;q<m;q++)if(R>>q&1)l+=L[q]-1;
        vector<int>use(k,0); function<bool(int)> bl=[&](int q)->bool{ if(q==m){int N=0;for(int i=0;i<k;i++)if((sh[i]&~R)==0)N+=cnt[i]-use[i]; return N>=l;} if(R>>q&1)return bl(q+1); for(int i=0;i<k;i++)if(!(sh[i]>>q&1)&&use[i]<cnt[i]){use[i]++;bool o=bl(q+1);use[i]--;if(o)return true;} return false;}; if(bl(0))pred=false;} t++; if((kk==1)!=pred){w++; printf("L");for(int x:L)printf(" %d",x);printf(" shapes");for(int i=0;i<k;i++)printf(" %d*%d",cnt[i],sh[i]);printf(" comps %u pred %d\n",kk,pred);} return;}
     for(int x=1;x<left;x++){cnt[j]=x;r2(j+1,left-x);} }; r2(0,n);};
 function<void(int)> rec=[&](int i){ if(i==m){ int n=1;for(int x:L)n+=x-1; if(n>hi)return; 
   vector<int>sh; function<void(int)> ch=[&](int from){ if(sh.size()>=2)test(sh); if((int)sh.size()==maxk)return; for(int x=from;x<=full;x++){sh.push_back(x);ch(x);sh.pop_back();} }; ch(zero?0:1); return;} for(int x=(i?L[i-1]:(c>6?atoi(v[6]):2));x<=hi;x++){L[i]=x;rec(i+1);} }; rec(0); printf("m=%d checked %ld wrong %ld\n",m,t,w);}
