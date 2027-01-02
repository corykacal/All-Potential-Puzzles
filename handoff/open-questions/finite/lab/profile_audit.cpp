// Independent audit: reads witnesses (chain index of every set), checks each is a chain partition, and
// compares the distinct profile multisets with a direct enumeration of all solutions of the count equations.
#include <cstdio>
#include <cstdlib>
#include <set>
#include <string>
#include <vector>
using namespace std;
int n; vector<int> opt; vector<int> need; set<string> want; int W;
void gen(int t,int left,vector<int>&rem,string&cur){ // t runs over subsets of optional ranks
  int K=1<<opt.size();
  if(t==K){ if(left)return; for(int x:rem)if(x)return; want.insert(cur); return;}
  int mx=left; for(size_t i=0;i<opt.size();i++)if(t>>i&1)mx=min(mx,rem[i]);
  // prune: remaining demand of a rank must fit in remaining chains
  for(int x:rem)if(x>left)return;
  // largest index handled first is t; ranks whose bit never occurs again must be finished
  for(int c=0;c<=mx;c++){
    for(size_t i=0;i<opt.size();i++)if(t>>i&1)rem[i]-=c;
    cur.push_back((char)c); gen(t+1,left-c,rem,cur); cur.pop_back();
    for(size_t i=0;i<opt.size();i++)if(t>>i&1)rem[i]+=c;
  }
}
int main(int a,char**v){
  n=atoi(v[1]); vector<long> C(n+1,1); for(int r=1;r<=n;r++)C[r]=C[r-1]*(n-r+1)/r; W=C[n/2];
  for(int r=1;r<n;r++)if(C[r]<W)opt.push_back(r);
  vector<int> rem; for(int r:opt)rem.push_back(C[r]); string cur; gen(0,W,rem,cur);
  printf("n=%d multisets=%zu\n",n,want.size());
  set<string> got; long bad=0,rows=0;
  for(int f=2;f<a;f++){ FILE*fp=fopen(v[f],"rb"); vector<unsigned char> q(1<<n);
    while(fread(q.data(),1,q.size(),fp)==q.size()){ rows++;
      bool ok=true; vector<vector<int>> c(W);
      for(int s=1;s<(1<<n)-1;s++){ if(q[s]>=W){ok=false;break;} c[q[s]].push_back(s);} 
      string key(1<<opt.size(),0);
      if(ok)for(auto&z:c){ for(size_t i=0;i<z.size()&&ok;i++)for(size_t j=i+1;j<z.size();j++){int w=z[i]&z[j]; if(w!=z[i]&&w!=z[j]){ok=false;break;}}
        int p=0; for(int s:z){int r=__builtin_popcount(s); for(size_t i=0;i<opt.size();i++)if(opt[i]==r)p|=1<<i;} key[p]++; }
      if(ok)got.insert(key); else bad++;
    } fclose(fp);} 
  size_t miss=0; for(auto&k:want)if(!got.count(k)){ miss++; if(miss<=200000){ printf("MISS"); for(size_t p=0;p<k.size();p++)if(k[p]){printf(" "); for(int r=1;r<n;r++){bool o=false;int b=-1;for(size_t i=0;i<opt.size();i++)if(opt[i]==r){o=true;b=i;} if(!o||(p>>b&1))printf("%d",r);} printf(":%d",k[p]);} puts("");}}
  size_t extra=0; for(auto&k:got)if(!want.count(k))extra++;
  printf("rows=%ld bad=%ld distinct=%zu extra=%zu missing=%zu\n",rows,bad,got.size(),extra,miss);
}
