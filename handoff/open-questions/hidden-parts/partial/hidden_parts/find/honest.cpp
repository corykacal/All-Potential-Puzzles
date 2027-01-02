// worst adaptive cost over all reduced reversible boxes with N states whose pushes never "work in place" (honest=1) or may (honest=0)
#include <bits/stdc++.h>
using namespace std;
int N; bool honest; typedef array<signed char,8> P;
vector<vector<P>> units; // each unit: push and its inverse
int solve(const vector<const P*>&ps,int cap){ // adaptive cost from full set, -1 if not reduced
  int F=(1<<N); static vector<int> v; v.assign(F,-1); v[0]=0; for(int i=0;i<N;i++)v[1<<i]=0;
  // transitions
  int d=ps.size(); static vector<int> A,B; A.assign(F*d,0);B.assign(F*d,0);
  for(int k=0;k<d;k++)for(int U=1;U<F;U++){int l=__builtin_ctz(U);int R=U&(U-1);A[U*d+k]=A[R*d+k];B[U*d+k]=B[R*d+k];int t=(*ps[k])[l];if(t<0)A[U*d+k]|=1<<l;else B[U*d+k]|=1<<t;}
  for(int c=1;c<=cap;c++){bool any=false;vector<int> nw;for(int U=1;U<F;U++)if(v[U]<0){for(int k=0;k<d;k++){int a=A[U*d+k],b=B[U*d+k];if(v[a]>=0&&v[b]>=0){nw.push_back(U);break;}}}
    for(int U:nw)v[U]=c,any=true; if(v[F-1]>=0)return v[F-1]; if(!any)return -1;}
  return -2;}
int main(int c,char**a){N=atoi(a[1]);honest=atoi(a[2]);int maxu=c>3?atoi(a[3]):N-1;
  vector<P> all;P p;p.fill(-1);
  function<void(int,int)> rec=[&](int i,int used){if(i==N){all.push_back(p);return;}p[i]=-1;rec(i+1,used);for(int t=0;t<N;t++)if(!(used>>t&1)&&!(honest&&t==i)){p[i]=t;rec(i+1,used|1<<t);}p[i]=-1;};rec(0,0);
  set<P> seen;for(auto&q:all){if(seen.count(q))continue;P r;r.fill(-1);for(int i=0;i<N;i++)if(q[i]>=0)r[q[i]]=i;seen.insert(q);seen.insert(r);if(q==r)units.push_back({q});else units.push_back({q,r});}
  // first-unit canonical under relabeling
  vector<int> canon;{vector<int> pi(N);set<vector<P>> reps;for(size_t u=0;u<units.size();u++){iota(pi.begin(),pi.end(),0);vector<P> best;do{vector<P> im;for(auto&q:units[u]){P r;r.fill(-1);for(int i=0;i<N;i++)if(q[i]>=0)r[pi[i]]=pi[q[i]];im.push_back(r);}sort(im.begin(),im.end());if(best.empty()||im<best)best=im;}while(next_permutation(pi.begin(),pi.end()));if(reps.insert(best).second)canon.push_back(u);}}
  fprintf(stderr,"N=%d partial maps %zu units %zu canon %zu\n",N,all.size(),units.size(),canon.size());
  // max by number of units
  for(int k=1;k<=maxu;k++){int best=-1;vector<int> bi;long cnt=0;vector<int> idx;
    function<void(int)> go=[&](int from){if((int)idx.size()==k){vector<const P*> ps;for(int u:idx)for(auto&q:units[u])ps.push_back(&q);cnt++;int s=solve(ps,N*N);if(s>best){best=s;bi=idx;}return;}
      for(int u=from;u<(int)units.size();u++){idx.push_back(u);go(u+1);idx.pop_back();}};
    for(int u:canon){idx={u};go(0);} 
    printf("N=%d honest=%d units=%d: worst adaptive %d (of %ld)",N,honest,k,best,cnt);for(int u:bi){printf(" [");for(auto&q:units[u]){for(int i=0;i<N;i++)printf("%c",q[i]<0?'-':'1'+q[i]);printf(" ");}printf("]");}puts("");fflush(stdout);}
}
