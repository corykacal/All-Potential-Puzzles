// Independent breadth-first check of L(k) on one board: cells from argv, budgets 0..3.
#include <bits/stdc++.h>
using namespace std; typedef string S;
int main(int c,char**v){ vector<array<int,3>> C; for(int i=2;i<c;i++){array<int,3>a; sscanf(v[i],"%d,%d,%d",&a[0],&a[1],&a[2]); C.push_back(a);} int K=atoi(v[1]),N=C.size();
 map<array<int,3>,int> id; for(int i=0;i<N;i++) id[C[i]]=i; array<int,3> G{0,0,0}; for(auto&p:C)for(int j=0;j<3;j++)G[j]=max(G[j],p[j]); int goal=id.at(G);
 vector<array<int,6>> mv(N); for(int i=0;i<N;i++)for(int d=0;d<6;d++){auto p=C[i]; while(1){auto q=p; q[d%3]+=d<3?1:-1; if(!id.count(q))break; p=q;} mv[i][d]=id[p];}
 for(int k=0;k<=K;k++){ S s(N,0); unordered_set<S> seen{s}; vector<S> cur{s}; bool done=false; for(int L=1;!done&&L<40;L++){ vector<S> nx; for(auto&e:cur)for(int d=0;d<6&&!done;d++){ S r(N,(char)(k+1)); for(int i=0;i<N;i++){ int y=mv[i][d]; r[y]=min(r[y],e[i]); if(y!=i) r[i]=min<char>(r[i],e[i]+1);} bool ok=true; for(int i=0;i<N;i++) if(i!=goal&&r[i]<=k) ok=false; if(ok){done=true; printf("k=%d L=%d L-3k=%d states %zu\n",k,L,L-3*k,seen.size()); fflush(stdout);} if(seen.insert(r).second) nx.push_back(r);} cur.swap(nx); if(seen.size()>12000000){puts("too many"); return 0;} } } }
