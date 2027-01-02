// Three's a Crowd. Random clicking on one gear kit. Run: three_crowd_random 000101100011001 100111111111111 100101010110101
// Blind play on the gap-toothed gears: random legal clicks, never undoing the last one, from a random scramble until all three scoops face in.
#include "three_crowd_gears.h"
int main(int c,char**a){SUB=(int)lround(360.0/N/DEG);TOT=N*SUB;build();Kit K;for(int i=0;i<3;i++){K.a[i].assign(N,0);for(int k=0;k<N;k++)K.a[i][k]=a[1+i][k]=='1';}Fast F;mk(K,F);int M=N*N*N;
  vector<int> nx(M*6,-1);for(int s=0;s<M;s++){int p[3]={s/(N*N),s/N%N,s%N};int z[3]={p[0]*SUB,p[1]*SUB,p[2]*SUB};if(bad(F,z,0,1)||bad(F,z,1,2)||bad(F,z,2,0))continue;for(int g=0;g<3;g++)for(int d=0;d<2;d++){int o[3];if(step(F,p,g,d?1:-1,o))nx[s*6+g*2+d]=o[0]*N*N+o[1]*N+o[2];}}
  // distances TO solved (0,0,0): backward BFS over clicks
  vector<vector<int>> rv(M);for(int s=0;s<M;s++)for(int k=0;k<6;k++)if(nx[s*6+k]>=0)rv[nx[s*6+k]].push_back(s);vector<int> ds(M,-1),q{0};ds[0]=0;for(size_t i=0;i<q.size();i++)for(int v:rv[q[i]])if(ds[v]<0){ds[v]=ds[q[i]]+1;q.push_back(v);}
  mt19937 g(1);auto walk=[&](int s,long lim,bool stop)->pair<int,long>{int last=-1;long k=0;while(k<lim&&(!stop||s!=0)){int m[6],n=0;for(int j=0;j<6;j++)if(nx[s*6+j]>=0&&(last<0||j!=(last^1)))m[n++]=j;if(!n){for(int j=0;j<6;j++)if(nx[s*6+j]>=0)m[n++]=j;}if(!n)break;last=m[g()%n];s=nx[s*6+last];k++;}return {s,k};};
  long far=0;double mean=0;int n=0;for(int v:q){far=max(far,(long)ds[v]);mean+=ds[v];n++;}printf("positions that can be solved %d, clicks to solve: mean %.1f farthest %ld\n",n,mean/n,far);
  for(int k:{10,20,40,100}){vector<int> v;for(int r=0;r<3000;r++){auto e=walk(0,k,false);v.push_back(ds[e.first]);}sort(v.begin(),v.end());double t=0;for(int x:v)t+=x;printf("after %d idle clicks: mean %.1f clicks from solved (10%% %d, 90%% %d)\n",k,t/v.size(),v[v.size()/10],v[v.size()*9/10]);}
  vector<long> v;double t=0;for(int r=0;r<1000;r++){int s=walk(0,200,false).first;auto e=walk(s,2000000,true);v.push_back(e.second);t+=e.second;}sort(v.begin(),v.end());printf("blind play from a scramble: average %.0f clicks, median %ld\n",t/1000,v[500]);}
