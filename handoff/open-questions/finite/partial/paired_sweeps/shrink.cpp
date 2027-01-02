// contract edges of column trees of known counterexamples, rematch at random, keep counterexamples; go down level by level
#include "fast.hpp"
mt19937_64 rng;
struct Str{ int n; vector<array<int,2>> e; vector<int> tour; }; // dots 0..n, label i joins e[i]
typedef vector<vector<array<int,2>>> Mt;
struct Full{Str s; vector<u32> rows,cols; Mt mr,mc; int K,cost;};
void masks(Full&f){ auto&s=f.s; int n=s.n,q=n+1; vector<vector<u32>> pm(q,vector<u32>(q,0)); for(int a=0;a<q;a++){ vector<int> st{a}; vector<char> seen(q,0); seen[a]=1; while(!st.empty()){int x=st.back();st.pop_back(); for(int i=0;i<n;i++)for(int z=0;z<2;z++)if(s.e[i][z]==x&&!seen[s.e[i][1-z]]){int y=s.e[i][1-z];seen[y]=1;pm[a][y]=pm[a][x]|1u<<i;st.push_back(y);}}} f.rows.clear();f.cols.clear(); for(size_t i=0;i<s.tour.size();i++){int x=s.tour[i],y=s.tour[(i+1)%s.tour.size()]; u32 c=0; for(int k=0;k<n;k++)if(s.e[k][0]==x||s.e[k][1]==x)c|=1u<<k; f.cols.push_back(c); f.rows.push_back(pm[x][y]);} }
void rematch(Full&f){ f.K=0; int vis=0; auto go=[&](vector<u32>&M,Mt&o){o.assign(M.size(),{}); for(size_t t=0;t<M.size();t++){vector<int> l; for(int i=0;i<f.s.n;i++)if(M[t]>>i&1)l.push_back(i); vis+=l.size(); shuffle(l.begin(),l.end(),rng); for(size_t i=0;i+1<l.size();i+=2){o[t].push_back({min(l[i],l[i+1]),max(l[i],l[i+1])});f.K++;}}}; go(f.rows,f.mr);go(f.cols,f.mc); f.cost=vis-f.K; }
bool test(Full&f){ Fast q; q.init(f.s.n); for(auto&r:f.mr)for(auto&p:r)q.eg(p[0],p[1]); for(auto&r:f.mc)for(auto&p:r)q.eh(p[0],p[1]); int E=0; for(int i=0;i<f.s.n;i++)E+=__builtin_popcount(q.g[i])+__builtin_popcount(q.h[i]); E/=2; int need=4*f.s.n-f.cost; if(need<=0||E<need)return E<need; return q.gain(E-need)<need; }
string str(const Full&f){ string o; char b[64]; sprintf(b,"n=%d cost=%d :",f.s.n,f.cost); o=b; for(size_t i=0;i<f.cols.size();i++)for(int z=0;z<2;z++){ u32 s=z?f.rows[i]:f.cols[i]; for(auto&p:(z?f.mr:f.mc)[i]){sprintf(b," %c%d,%d",z?'R':'C',p[0],p[1]);o+=b; s&=~(1u<<p[0]|1u<<p[1]);} if(s){sprintf(b," %c%d",z?'R':'C',__builtin_ctz(s));o+=b;}} return o;}
int main(int c,char**v){ double secs=atof(v[1]); rng.seed(atoi(v[2])); int tries=atoi(v[3]); 
  // double broom n=13
  Full f0; f0.s.n=13; f0.s.e.resize(13); // dots: 0=eA,1=eB, inner k: 2..5, outer 6..9, b 10..13
  f0.s.e[0]={0,1}; for(int k=1;k<=4;k++){f0.s.e[k]={0,1+k}; f0.s.e[4+k]={1+k,5+k}; f0.s.e[8+k]={1,9+k};} f0.s.tour={0,2,6,10,1,11,7,3,4,8,12,13,9,5};
  vector<vector<Full>> pool(15); clock_t t0=clock(); auto el=[&]{return (clock()-t0)/(double)CLOCKS_PER_SEC;}; map<int,array<long,2>> st;
  masks(f0); while(pool[13].size()<3&&el()<secs){ rematch(f0); if(test(f0))pool[13].push_back(f0); } fprintf(stderr,"pool13 %zu at %.1f\n",pool[13].size(),el()); int best=13; printf("%s\n",str(pool[13][0]).c_str());
  while(el()<secs){ int lev=best; if(rng()%3==0&&best<13)lev=best+1; auto&P=pool[lev]; Full f=P[rng()%P.size()]; int n=f.s.n; int i=rng()%n; int x=f.s.e[i][0],y=f.s.e[i][1]; if(rng()&1)swap(x,y); // remove dot y's visit, merge y into x
    Full g; g.s.n=n-1; for(int k=0;k<n;k++)if(k!=i){auto a=f.s.e[k]; for(int&z:a){if(z==y)z=x; if(z>y)z--;} g.s.e.push_back(a);} for(int z:f.s.tour)if(z!=y)g.s.tour.push_back(z>y?z-1:z); masks(g); bool ok=false; for(int t=0;t<tries&&!ok;t++){rematch(g); st[n-1][0]++; if(test(g)){ok=true;st[n-1][1]++;}}
    if(ok){ if(n-1<best){best=n-1; printf("%.1f s: %s\n",el(),str(g).c_str()); fflush(stdout);} if(pool[n-1].size()<200)pool[n-1].push_back(g); else pool[n-1][rng()%200]=g; } }
  for(auto&x:st)printf("level %d tests %ld hits %ld\n",x.first,x.second[0],x.second[1]); }
