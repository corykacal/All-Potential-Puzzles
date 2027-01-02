// All loopless digraphs with prescribed out- and in-degrees up to isomorphism, by degree-preserving switches.
// Completeness: the sum of orbit sizes is compared with an independent row-by-row count of labelled digraphs.
// usage: three_exits_list N OUTDEGREES INDEGREES [m]   (m keeps only digraphs to which no arc can be added)
// prints one line of N out-masks per class
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 K; typedef unsigned long long U;
int n; int od[10],id_[10];
typedef array<unsigned short,10> G; // row bitmasks
struct Canon{ const G*g; G rev; K best; long leaves; bool has; 
  void refine(int*c){ // stable colouring with canonical colour numbers
    while(true){ vector<pair<array<unsigned char,25>,int>> s(n);
      int k=0; for(int i=0;i<n;i++) k=max(k,c[i]+1);
      for(int i=0;i<n;i++){ array<unsigned char,25> a; a.fill(0); a[0]=c[i]; 
        for(int j=0;j<n;j++){ if((*g)[i]>>j&1) a[1+c[j]]++; if(rev[i]>>j&1) a[12+c[j]]++; } s[i]={a,i}; }
      sort(s.begin(),s.end()); int m=-1; int d[10]; for(int t=0;t<n;t++){ if(t==0||s[t].first!=s[t-1].first) m++; d[s[t].second]=m; }
      memcpy(c,d,sizeof(int)*n); if(m+1==k) return; } }
  void rec(int*c0){ int c[10]; memcpy(c,c0,sizeof c); refine(c); int cnt[10]={0}; for(int i=0;i<n;i++) cnt[c[i]]++;
    int t=-1; for(int k=0;k<n;k++) if(cnt[k]>1){t=k;break;}
    if(t<0){ K x=0; int inv[10]; for(int i=0;i<n;i++) inv[c[i]]=i; for(int a=0;a<n;a++){ unsigned r=(*g)[inv[a]]; for(int b=0;b<n;b++) x=x<<1|(r>>inv[b]&1);} 
      if(!has||x<best){best=x;leaves=1;has=true;} else if(x==best) leaves++; return; }
    for(int v=0;v<n;v++) if(c[v]==t){ int d[10]; for(int i=0;i<n;i++) d[i]=c[i]+(c[i]>t||(c[i]==t&&i!=v)); rec(d);} }
  // returns canonical code; leaves with the best code = |Aut|
  K run(const G&h,long&aut){ g=&h; rev.fill(0); for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(h[i]>>j&1) rev[j]|=1<<i; has=false; int c[10]={0};
    map<pair<int,int>,int> m; for(int i=0;i<n;i++) m[{od[i],id_[i]}]=0; int k=0; for(auto&p:m)p.second=k++; for(int i=0;i<n;i++) c[i]=m[{od[i],id_[i]}];
    rec(c); aut=leaves; return best; } };
U labelled(){ map<vector<int>,U> st; st[vector<int>(n,0)]=1; for(int i=0;i<n;i++){ map<vector<int>,U> nw; for(auto&p:st) for(int r=0;r<1<<n;r++){ if(__builtin_popcount(r)!=od[i]||r>>i&1) continue; auto t=p.first; bool ok=true; for(int c=0;c<n;c++) if(r>>c&1){ if(++t[c]>id_[c]) ok=false;} if(ok) nw[t]+=p.second; } st.swap(nw);} vector<int> f(id_,id_+n); return st.count(f)?st[f]:0; }
struct H{size_t operator()(const K&k)const{return (U)k*0x9E3779B97F4A7C15ull^(U)(k>>64)*0xC2B2AE3D27D4EB4Full;}};
int main(int c,char**v){ n=atoi(v[1]); string a=v[2],b=v[3]; for(int i=0;i<n;i++){od[i]=a[i]-'0';id_[i]=b[i]-'0';}
  U tot=labelled(); mt19937_64 R(7); map<pair<int,int>,int> m; for(int i=0;i<n;i++) m[{od[i],id_[i]}]++; U orb=1; for(auto&p:m) for(int i=2;i<=p.second;i++) orb*=i;
  unordered_set<K,H> seen; vector<G> rep; U mass=0; Canon C;
  auto visit=[&](const G&g){ long au; K k=C.run(g,au); if(!seen.insert(k).second) return; mass+=orb/au; rep.push_back(g); };
  auto rnd=[&](G&g){ while(true){ g.fill(0); int l[10]; copy(id_,id_+n,l); bool ok=true; vector<int> o(n); iota(o.begin(),o.end(),0); shuffle(o.begin(),o.end(),R);
      for(int i:o){ vector<pair<int,int>> w; for(int j=0;j<n;j++) if(j!=i&&l[j]>0) w.push_back({-(l[j]*4+(int)(R()%6)),j}); if((int)w.size()<od[i]){ok=false;break;} sort(w.begin(),w.end()); for(int t=0;t<od[i];t++){g[i]|=1<<w[t].second;l[w[t].second]--;} } if(ok) return; } };
  if(tot){ G g; rnd(g); visit(g); size_t q=0; while(mass<tot){ if(q>=rep.size()){ static int tries=0; if(++tries>200000) break; rnd(g); visit(g); continue;} g=rep[q++];
      vector<pair<int,int>> e; for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(g[i]>>j&1) e.push_back({i,j});
      for(size_t x=0;x<e.size()&&mass<tot;x++) for(size_t y=x+1;y<e.size();y++){ auto[a1,b1]=e[x];auto[c1,d1]=e[y]; if(a1==c1||b1==d1||a1==d1||c1==b1||g[a1]>>d1&1||g[c1]>>b1&1) continue; G h=g; h[a1]^=1<<b1|1<<d1; h[c1]^=1<<d1|1<<b1; visit(h);} } }
  fprintf(stderr,"n=%d out=%s in=%s labelled=%llu classes=%zu %s\n",n,v[2],v[3],tot,rep.size(),mass==tot?"complete":"INCOMPLETE");
  bool mx=c>4; for(auto&g:rep){ if(mx){ int d[10]={0}; for(int i=0;i<n;i++)for(int j=0;j<n;j++) d[j]+=g[i]>>j&1; bool ok=true; for(int u=0;u<n;u++) if(__builtin_popcount(g[u])<3) for(int w=0;w<n;w++) if(w!=u&&d[w]<3&&!(g[u]>>w&1)) ok=false; if(!ok) continue; } for(int i=0;i<n;i++) printf("%d ",g[i]); puts(""); } }
