// general search. g n upperMask legs heights gap [ceil]  : legs/heights digits per piece (distinct pieces). ceil digits per column for upper floor
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
struct P{int n,N,cells;unsigned um;int legs[16],tall[16],gap;int ceil_[16];bool block;
 vector<vector<int>> adj; bool bit(int i){return (um>>(n-1-i))&1;} bool ex(int c){return c<n||bit(c-n);}
 void init(){cells=2*n;adj.assign(cells,{});for(int c=0;c<cells;c++)if(ex(c)){int col=c%n;if(col+1<n&&ex(c+1)){adj[c].push_back(c+1);adj[c+1].push_back(c);}if(c<n&&ex(c+n)){adj[c].push_back(c+n);adj[c+n].push_back(c);}}}
 int get(u64 s,int c){return(s>>(4*c))&15;}
 bool ok(u64 s,int c){int col=c%n,lo=get(s,col),up=get(s,n+col);if(!block)return 1;if(up&&tall[up]>ceil_[col])return 0;return !(lo&&up&&legs[up]+tall[lo]>gap);}
 void nexts(u64 s,vector<u64>&out){out.clear();for(int c=0;c<cells;c++){u64 p=get(s,c);if(!p)continue;u64 b=s&~(15ull<<(4*c));unsigned seen=1u<<c;int st[32],k=0;st[k++]=c;while(k){int x=st[--k];for(int y:adj[x])if(!(seen>>y&1)&&!get(b,y)){u64 t=b|(p<<(4*y));if(!ok(t,y))continue;seen|=1u<<y;out.push_back(t);st[k++]=y;}}}}
 unordered_map<u64,int> d;vector<u64> q;
 void bfs(){d.clear();q.clear();d.reserve(1<<20);for(int o=0;o+N<=n;o++){u64 s=0;for(int i=0;i<N;i++)s|=(u64)(i+1)<<(4*(o+i));d[s]=0;q.push_back(s);}vector<u64>o;for(size_t i=0;i<q.size();i++){u64 s=q[i];int ds=d[s];nexts(s,o);for(u64 t:o)if(d.emplace(t,ds+1).second)q.push_back(t);}}
 string show(u64 s){string r;for(int i=0;i<n;i++){int k=get(s,n+i);r+=k?char('a'+k-1):ex(n+i)?'.':'#';}r+='/';for(int i=0;i<n;i++){int k=get(s,i);r+=k?char('a'+k-1):'.';}return r;}
};
int main(int a,char**v){P p;p.n=atoi(v[1]);p.um=strtoul(v[2],0,2);string l=v[3],h=v[4];p.gap=atoi(v[5]);p.N=l.size();for(int i=0;i<p.N;i++){p.legs[i+1]=l[i]-'0';p.tall[i+1]=h[i]-'0';}
 for(int i=0;i<16;i++)p.ceil_[i]=9;if(a>6)for(int i=0;i<p.n;i++)p.ceil_[i]=v[6][i]-'0';
 p.init();P f=p;f.block=0;p.block=1;p.bfs();f.bfs();
 int mx=p.d[p.q.back()];double av=0;int bd=-1;u64 bs=0;long sumdiff=0;for(u64 s:p.q){int x=p.d[s],y=f.d[s];av+=x;sumdiff+=x-y;if(x-y>bd||(x-y==bd&&x>p.d[bs])){bd=x-y;bs=s;}}
 printf("%s %s gap%d up=%s ceil=%s states=%zu/%zu max=%d free=%d avg=%.1f freeavg_diff=%.2f hard=%s(%d free) bestdiff=%s %d vs %d\n",v[3],v[4],p.gap,v[2],a>6?v[6]:"-",p.q.size(),f.q.size(),mx,f.d[f.q.back()],av/p.q.size(),(double)sumdiff/p.q.size(),p.show(p.q.back()).c_str(),f.d[p.q.back()],p.show(bs).c_str(),p.d[bs],f.d[bs]);}
