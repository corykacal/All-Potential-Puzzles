// two animals. t n upmask lowmask  legsA hA legsB hB gap ceil(upper, digit per column)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
struct P{int n,A,B,cells;unsigned um,lm,rg=~0u;int legs[16],tall[16],gap;int ceil_[16];bool block;int metric=1;
 vector<vector<int>> adj; bool ex(int c){return c<n?(lm>>(n-1-c))&1:(um>>(n-1-(c-n)))&1;}
 void init(){cells=2*n;adj.assign(cells,{});for(int c=0;c<cells;c++)if(ex(c)){int col=c%n;if(col+1<n&&ex(c+1)){adj[c].push_back(c+1);adj[c+1].push_back(c);}if(c<n&&ex(c+n)&&((rg>>(n-1-c))&1)){adj[c].push_back(c+n);adj[c+n].push_back(c);}}}
 int get(u64 s,int c){return(s>>(4*c))&15;}
 bool ok(u64 s,int c){int col=c%n,lo=get(s,col),up=get(s,n+col);if(!block)return 1;if(up&&tall[up]>ceil_[col])return 0;return !(lo&&up&&legs[up]+tall[lo]>gap);}
 void nexts(u64 s,vector<u64>&out){out.clear();for(int c=0;c<cells;c++){u64 p=get(s,c);if(!p)continue;u64 b=s&~(15ull<<(4*c));unsigned seen=1u<<c;int st[32],k=0;st[k++]=c;while(k){int x=st[--k];for(int y:adj[x])if(!(seen>>y&1)&&!get(b,y)){u64 t=b|(p<<(4*y));if(!ok(t,y))continue;seen|=1u<<y;out.push_back(t);if(metric)st[k++]=y;}}}}
 unordered_map<u64,int> d;vector<u64> q;
 void seed(int fa,int oa,int fb,int ob){u64 s=0;for(int i=0;i<A;i++){int c=fa*n+oa+i;if(!ex(c))return;s|=(u64)(i+1)<<(4*c);}for(int i=0;i<B;i++){int c=fb*n+ob+i;if(!ex(c)||get(s,c))return;s|=(u64)(A+i+1)<<(4*c);}for(int c=0;c<n;c++)if(!ok(s,c))return;if(d.emplace(s,0).second)q.push_back(s);}
 void bfs(){d.clear();q.clear();d.reserve(1<<21);for(int fa=0;fa<2;fa++)for(int oa=0;oa+A<=n;oa++)for(int ob=0;ob+B<=n;ob++)seed(fa,oa,1-fa,ob);vector<u64>o;for(size_t i=0;i<q.size();i++){u64 s=q[i];int ds=d[s];nexts(s,o);for(u64 t:o)if(d.emplace(t,ds+1).second)q.push_back(t);}}
 string show(u64 s){string r;for(int i=0;i<n;i++){int k=get(s,n+i);r+=k?(k<=A?char('a'+k-1):char('A'+k-A-1)):ex(n+i)?'.':'#';}r+='/';for(int i=0;i<n;i++){int k=get(s,i);r+=k?(k<=A?char('a'+k-1):char('A'+k-A-1)):ex(i)?'.':'#';}return r;}
};
int main(int a,char**v){P p;p.n=atoi(v[1]);p.um=strtoul(v[2],0,2);p.lm=strtoul(v[3],0,2);string l=v[4],h=v[5],l2=v[6],h2=v[7];p.gap=atoi(v[8]);p.A=l.size();p.B=l2.size();
 for(int i=0;i<p.A;i++){p.legs[i+1]=l[i]-'0';p.tall[i+1]=h[i]-'0';}for(int i=0;i<p.B;i++){p.legs[p.A+i+1]=l2[i]-'0';p.tall[p.A+i+1]=h2[i]-'0';}
 for(int i=0;i<16;i++)p.ceil_[i]=9;if(a>9)for(int i=0;i<p.n;i++)p.ceil_[i]=v[9][i]-'0';
 if(getenv("RG"))p.rg=strtoul(getenv("RG"),0,2); p.init();P f=p;f.block=0;p.block=1;p.bfs();f.bfs();size_t goals=0;for(u64 s:p.q)goals+=p.d[s]==0;
 int mx=p.d[p.q.back()];double av=0;int bd=-1;u64 bs=0;for(u64 s:p.q){int x=p.d[s],y=f.d.count(s)?f.d[s]:99;av+=x;if(x-y>bd||(x-y==bd&&x>p.d[bs])){bd=x-y;bs=s;}}
 if(a>10){ for(int k=10;k<a;k++){string g=v[k];u64 s=0;for(int i=0;i<2*p.n;i++){char ch=g[i<p.n?i:i+1];int c=i<p.n?p.n+i:i-p.n;int w=(ch>='a'&&ch<='h')?ch-'a'+1:(ch>='A'&&ch<='H')?ch-'A'+1+p.A:0;if(w)s|=(u64)w<<(4*c);} printf("%s: %d blocked, %d free\n",g.c_str(),p.d.count(s)?p.d[s]:-1,f.d.count(s)?f.d[s]:-1);} 
  size_t legal=0; {vector<int> pc(p.A+p.B); /*count legal placements*/ function<void(int,u64)> rec=[&](int k,u64 s){ if(k==p.A+p.B){for(int c=0;c<p.n;c++)if(!p.ok(s,c)||!p.ok(s,c+p.n))return;legal++;return;} for(int c=0;c<p.cells;c++)if(p.ex(c)&&!p.get(s,c))rec(k+1,s|(u64)(k+1)<<(4*c));}; rec(0,0);} printf("legal %zu reached %zu\n",legal,p.q.size()); return 0;}
 printf("%s/%s + %s/%s gap%d up=%s low=%s goals=%zu states=%zu/%zu max=%d free=%d avg=%.1f hard=%s(%d free) bestdiff=%s %d vs %d\n",v[4],v[5],v[6],v[7],p.gap,v[2],v[3],goals,p.q.size(),f.q.size(),mx,f.d[f.q.back()],av/p.q.size(),p.show(p.q.back()).c_str(),f.d[p.q.back()],p.show(bs).c_str(),p.d[bs],f.d[bs]);}
