// Search for bars with rules on pairs in which no solution with the fewest steps has the fewest rounds.
// g++ -O2 -o search lab/many_hands_search.cpp && ./search HANDS SAMPLES PLACES...
// Example: ./search 2 1 3 6 tries all rules for two bars with 3 and 6 places.
// With at most 26 pairs of places all rules are tried. Otherwise SAMPLES random rules are tried.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int n; vector<int> sz; int h; int N; vector<int> st;
int main(int c,char**v){h=atoi(v[1]);long lim=atol(v[2]); for(int i=3;i<c;i++)sz.push_back(atoi(v[i])); n=sz.size();
 N=1; for(int s:sz){st.push_back(N);N*=s;}
 vector<array<int,4>> cell; vector<vector<vector<int>>> id(n,vector<vector<int>>(n));
 int B=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){id[i][j].resize(sz[i]*sz[j]);for(int x=0;x<sz[i];x++)for(int y=0;y<sz[j];y++){id[i][j][x*sz[j]+y]=B++;cell.push_back({i,j,x,y});}}
 vector<u> mk(N); auto co=[&](int p,int i){return p/st[i]%sz[i];};
 for(int p=0;p<N;p++){u m=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)m|=1ull<<id[i][j][co(p,i)*sz[j]+co(p,j)];mk[p]=m;}
 // rounds: list for each pose: subsets of parts with directions size<=h
 struct R{int q,k;vector<int> cube;}; vector<vector<R>> rs(N);
 int T=1;for(int i=0;i<n;i++)T*=3;
 for(int p=0;p<N;p++)for(int t=1;t<T;t++){int a=t,k=0;bool ok=1;vector<int> d;for(int i=0;i<n;i++){int e=a%3;a/=3;if(e==2)e=-1;if(e){k++;int x=co(p,i)+e;if(x<0||x>=sz[i])ok=0;d.push_back(e*st[i]);}}
  if(!ok||k>h)continue; R r;r.k=k;for(int s=0;s<(1<<k);s++){int q=p;for(int i=0;i<k;i++)if(s>>i&1)q+=d[i];r.cube.push_back(q);}r.q=r.cube.back();rs[p].push_back(r);}
 mt19937_64 g(1); bool full=(B<=26); long tot=full?(1l<<B):lim; double best=1; long cnt=0; int fewest=99;
 vector<char> L(N);vector<int> ds(N),dr(N); vector<int> dsr(N);
 for(long z=0;z<tot;z++){u bad=full?z:((g()&g())|(z%3?0:g()&g()));bad&=(B==64?~0ull:(1ull<<B)-1); if(z%5==1&&!full)bad&=g();
  for(int p=0;p<N;p++)L[p]=!(mk[p]&bad);
  for(int s=0;s<N;s++)if(L[s]){
   // steps
   fill(ds.begin(),ds.end(),999);fill(dr.begin(),dr.end(),999);fill(dsr.begin(),dsr.end(),999);
   vector<int> Q{s};ds[s]=0;for(size_t i=0;i<Q.size();i++)for(auto&r:rs[Q[i]])if(r.k==1&&L[r.q]&&ds[r.q]==999){ds[r.q]=ds[Q[i]]+1;Q.push_back(r.q);}
   dsr[s]=0; vector<int> Q2{s};dr[s]=0;
   auto leg=[&](R&r){for(int q:r.cube)if(!L[q])return false;return true;};
   for(size_t i=0;i<Q2.size();i++)for(auto&r:rs[Q2[i]])if(dr[r.q]==999&&leg(r)){dr[r.q]=dr[Q2[i]]+1;Q2.push_back(r.q);}
   for(int p:Q)for(auto&r:rs[p])if(ds[r.q]==ds[p]+r.k&&dsr[r.q]>dsr[p]+1&&leg(r))dsr[r.q]=dsr[p]+1;
   for(int t:Q)if(dsr[t]>dr[t]){cnt++;double q=double(dsr[t])/dr[t];if(q>best+1e-9||(q>best-1e-9&&__builtin_popcountll(bad)<fewest)){best=q;fewest=__builtin_popcountll(bad);printf("ratio %d/%d steps %d from",dsr[t],dr[t],ds[t]);for(int i=0;i<n;i++)printf(" %d",co(s,i));printf(" to");for(int i=0;i<n;i++)printf(" %d",co(t,i));printf(" bad:");for(int b=0;b<B;b++)if(bad>>b&1)printf(" %d%d:%d%d",cell[b][0],cell[b][1],cell[b][2],cell[b][3]);puts("");fflush(stdout);}}
  }}
 printf("sizes");for(int s:sz)printf(" %d",s);printf(" hands %d %s machines %ld hits %ld best %g\n",h,full?"all":"random",tot,cnt,best);}
