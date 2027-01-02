// lift n seed < "ranks count" lines : builds an actual chain partition with the given profile counts.
// Writes chain index of every nonempty set to argv[3] (uint32). Exit 1 if a matching fails.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n; mt19937_64 R;
static void sub(u32 top,int k,vector<u32>&o){ // k-subsets of top
  int b[32],c=0;for(u32 t=top;t;t&=t-1)b[c++]=t&-t; if(k>c)return; if(!k){o.push_back(0);return;}
  int id[32];for(int i=0;i<k;i++)id[i]=i; while(1){u32 s=0;for(int i=0;i<k;i++)s|=b[id[i]];o.push_back(s);int i=k-1;while(i>=0&&id[i]==c-k+i)i--;if(i<0)break;id[i]++;for(int j=i+1;j<k;j++)id[j]=id[j-1]+1;}
}
int main(int a,char**v){ n=atoi(v[1]);R.seed(atoi(v[2]));u32 F=(1u<<n)-1;int m=n/2;
 vector<u32> prof;{long p,c;while(scanf("%ld %ld",&p,&c)==2)while(c--)prof.push_back(p);} // bit r-1 = rank r
 shuffle(prof.begin(),prof.end(),R);vector<u32> mid;sub(F,m,mid);size_t W=mid.size();
 if(prof.size()!=W){fprintf(stderr,"%zu profiles, width %zu\n",prof.size(),W);return 2;}
 vector<u32> own(1u<<n,~0u);vector<u32> end=mid;for(size_t i=0;i<W;i++)own[mid[i]]=i;
 vector<int> order;for(int r=m-1;r;r--)order.push_back(r);for(int r=m+1;r<=n;r++)order.push_back(r);
 for(int r:order){ if(r==m+1)end=mid;
  vector<u32> who;for(size_t i=0;i<W;i++)if(prof[i]>>(r-1)&1)who.push_back(i);
  if(who.empty()){fprintf(stderr,"rank %d unused\n",r);return 2;}
  size_t N=who.size();vector<size_t> st(N+1);vector<u32> e;
  for(size_t i=0;i<N;i++){st[i]=e.size();u32 x=end[who[i]];if(r<m)sub(x,r,e);else{size_t z=e.size();sub(F^x,n-r,e);for(;z<e.size();z++)e[z]^=F;}shuffle(e.begin()+st[i],e.end(),R);}st[N]=e.size();
  // Hopcroft-Karp from chains to sets
  vector<u32> ml(N,0),&mr=own;vector<int> d(N);size_t M=0;
  for(size_t i=0;i<N;i++)for(size_t q=st[i];q<st[i+1];q++)if(mr[e[q]]==~0u){mr[e[q]]=i;ml[i]=e[q];M++;break;}
  vector<size_t> it(N);
  while(M<N){vector<u32> Q;for(size_t i=0;i<N;i++)if(!ml[i]){d[i]=0;Q.push_back(i);}else d[i]=-1;bool f=false;
   for(size_t h=0;h<Q.size();h++){u32 i=Q[h];for(size_t q=st[i];q<st[i+1];q++){u32 j=mr[e[q]];if(j==~0u)f=true;else if(d[j]<0){d[j]=d[i]+1;Q.push_back(j);}}}
   if(!f)break;for(size_t i=0;i<N;i++)it[i]=st[i];size_t M0=M;
   for(size_t s=0;s<N;s++)if(!ml[s]){vector<u32> S{(u32)s};
     while(!S.empty()){u32 i=S.back();if(it[i]==st[i+1]){d[i]=-1;S.pop_back();if(!S.empty())it[S.back()]++;continue;}
       u32 y=e[it[i]],j=mr[y];if(j==~0u){for(int z=S.size()-1;z>=0;z--){u32 i2=S[z];u32 y2=e[it[i2]];mr[y2]=i2;ml[i2]=y2;}M++;for(u32 z:S)d[z]=-1;break;}
       if(d[j]==d[i]+1)S.push_back(j);else it[i]++;}}
   if(M==M0)break;}
  if(M<N){fprintf(stderr,"rank %d: %zu of %zu\n",r,M,N);return 1;}
  for(size_t i=0;i<N;i++){own[ml[i]]=who[i];end[who[i]]=ml[i];}
 }
 FILE*f=fopen(v[3],"wb");fwrite(own.data(),4,own.size(),f);fclose(f);return 0;}
