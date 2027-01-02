// two floors. usage: s n upperMask rungMask types ids [metric]   types: string of P,L,T,B  ids: same letter = identical pieces
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n,N; unsigned um,rm_; string ty,id; int cells; vector<vector<int>> adj; int legs[16],tall[16];
typedef u64 S; // 4 bits per cell, 0 empty, k = label index+1
inline int get(S s,int c){return (s>>(4*c))&15;}
bool ok(S s,int c){ // legality of column of cell c ; cell index: lower 0..n-1, upper n..2n-1
  int col=c%n; int lo=get(s,col), up=get(s,n+col); return !(lo&&up&&legs[up]&&tall[lo]);}
int main(int a,char**v){ n=atoi(v[1]); um=strtoul(v[2],0,2); rm_=strtoul(v[3],0,2); ty=v[4]; id=v[5]; int metric=a>6?atoi(v[6]):1; N=ty.size(); cells=2*n;
 // masks read left to right
 auto bit=[&](unsigned m,int i){return (m>>(n-1-i))&1;};
 vector<int> lab(N); map<char,int> L; for(int i=0;i<N;i++){ if(!L.count(id[i])){int k=L.size()+1;L[id[i]]=k;} lab[i]=L[id[i]]; legs[lab[i]]=ty[i]=='L'||ty[i]=='B'; tall[lab[i]]=ty[i]=='T'||ty[i]=='B';}
 adj.assign(cells,{}); auto ex=[&](int c){return c<n||bit(um,c-n);};
 for(int c=0;c<cells;c++)if(ex(c)){int col=c%n; if(col+1<n&&ex(c+1)){adj[c].push_back(c+1);adj[c+1].push_back(c);} if(c<n&&ex(c+n)&&bit(rm_,c)){adj[c].push_back(c+n);adj[c+n].push_back(c);}}
 unordered_map<S,int> d; d.reserve(1<<22); vector<S> q; 
 for(int o=0;o+N<=n;o++){S s=0;for(int i=0;i<N;i++)s|=(u64)lab[i]<<(4*(o+i)); d[s]=0;q.push_back(s);}
 // also whole creature upstairs
 for(int o=0;o+N<=n;o++){bool g=1;for(int i=0;i<N;i++)g&=ex(n+o+i); if(!g)continue; S s=0;for(int i=0;i<N;i++)s|=(u64)lab[i]<<(4*(n+o+i)); d[s]=0;q.push_back(s);}
 double br=0;
 auto nexts=[&](S s,vector<S>&out){out.clear(); for(int c=0;c<cells;c++){u64 p=get(s,c); if(!p)continue; S b=s&~(15ull<<(4*c));
   unsigned seen=1u<<c; int st[32],k=0; st[k++]=c; while(k){int x=st[--k]; for(int y:adj[x]) if(!(seen>>y&1)&&!get(b,y)){ S t=b|(p<<(4*y)); if(!ok(t,y))continue; seen|=1u<<y; out.push_back(t); if(metric==1)st[k++]=y; }}}};
 vector<S> o; for(size_t i=0;i<q.size();i++){S s=q[i]; int ds=d[s]; nexts(s,o); br+=o.size(); for(S t:o) if(d.emplace(t,ds+1).second) q.push_back(t); if(q.size()>6000000){puts("big");return 1;}}
 // total legal arrangements
 int mx=d[q.back()]; vector<int> h(mx+1); for(S s:q)h[d[s]]++;
 double av=0; for(int i=0;i<=mx;i++)av+=(double)i*h[i]; 
 auto show=[&](S s){string r; for(int i=0;i<n;i++){int k=get(s,n+i); char ch=ex(n+i)?'.':'#'; if(k)for(auto&e:L)if(e.second==k)ch=e.first; r+=ch;} r+='/'; for(int i=0;i<n;i++){int k=get(s,i); char ch='.'; if(k)for(auto&e:L)if(e.second==k)ch=e.first; r+=ch;} return r;};
 printf("%s %s n=%d up=%s rungs=%s states=%zu max=%d avg=%.1f branch=%.1f nmax=%d hard=%s",ty.c_str(),id.c_str(),n,v[2],v[3],q.size(),mx,av/q.size(),br/q.size(),h[mx],show(q.back()).c_str());
 if(a>7){ // route from given state
   string g=v[7]; S s=0; for(int i=0;i<2*n;i++){char ch=g[i<n?i:i+1]; int c=i<n?n+i:i-n; if(L.count(ch))s|=(u64)L[ch]<<(4*c);} if(!d.count(s)){puts(" UNREACHABLE");return 0;} int D=d[s]; printf("\nstart %d\n",D); while(d[s]){ nexts(s,o); int good=0; for(S t:o)good+=d[t]<d[s]; printf("%2d %s choices %zu good %d\n",d[s],show(s).c_str(),o.size(),good); for(S t:o)if(d[t]<d[s]){s=t;break;} } puts(show(s).c_str()); }
 puts(""); }
