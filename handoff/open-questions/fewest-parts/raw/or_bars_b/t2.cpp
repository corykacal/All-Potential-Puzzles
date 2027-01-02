#include "gen.hpp"
// brute force of all edge-minimal frames of given lengths (small)
static void brute(vector<int> L,set<Key>&o){ G g; g.k=L.size(); for(int i=0;i<g.k;i++)g.len[i]=L[i]; g.fix(); for(int v=0;v<g.T;v++)g.adj[v]=0; 
  function<void(vector<u32>)> rec=[&](vector<u32> ban){ for(int f=0;f<g.k;f++)if(!walk(g,f))return; u32 p; if(!ftrans(g,0,0,0,p)){ if(minimal(g))o.insert(canon(g)); return;}
    vector<pair<int,int>> opt; for(u32 m=p;m;m&=m-1)for(u32 r=m&(m-1);r;r&=r-1){int v=__builtin_ctz(m),w=__builtin_ctz(r); if(!(ban[v]>>w&1))opt.push_back({v,w});}
    for(auto[v,w]:opt){ g.adj[v]|=1u<<w;g.adj[w]|=1u<<v; rec(ban); g.adj[v]^=1u<<w;g.adj[w]^=1u<<v; ban[v]|=1u<<w; ban[w]|=1u<<v; } };
  rec(vector<u32>(g.T,0)); }
static void parts(int t,int k,int lo,vector<int>&c,vector<vector<int>>&o){ if(k==1){if(t>=lo){c.push_back(t);o.push_back(c);c.pop_back();}return;} for(int x=lo;x*k<=t;x++){c.push_back(x);parts(t-x,k-1,x,c,o);c.pop_back();} }
int main(int c,char**v){ int E=atoi(v[1]),mk=atoi(v[2]),bk=atoi(v[3]); Tab X; for(int e=-2;e<=E;e++)for(int a=1;a<=(4+e)/2;a++)X[{2,e}].insert(canon(bip(a,4+e-a)));
  for(int k=3;k<=mk;k++)for(int e=-k;e<=E;e++){ long t=clock(); 
     if(2*k+e<k)continue; set<Key> B; bool all3=2*k+e>=3*k; build(X,k,e); auto&S=X[{k,e}]; 
     if(all3){ vector<vector<int>> ps; vector<int> cu; parts(2*k+e,k,3,cu,ps); for(auto&p:ps)brute(p,S);} 
     printf("k=%d e=%d T=%d: %zu minimal frames %.1fs;",k,e,2*k+e,S.size(),(clock()-t)/1e6);
     map<vector<int>,int> sh; for(auto&K:S){G g=fromkey(K); sh[vector<int>(g.len,g.len+g.k)]++;} for(auto&[s,n]:sh){printf(" ");for(int x:s)printf("%d",x);printf(":%d",n);} puts(""); fflush(stdout);
     if(k<=bk){ vector<vector<int>> ps; vector<int> cu; parts(2*k+e,k,1,cu,ps); for(auto&p:ps)brute(p,B); printf("   brute force: %zu %s\n",B.size(),B==S?"same":"DIFFERENT"); fflush(stdout);} 
     if(c>4){ FILE*f=fopen((string(v[4])+"_"+to_string(k)+"_"+to_string(e)).c_str(),"w"); for(auto&K:S)show(fromkey(K),f); fclose(f);} } }
