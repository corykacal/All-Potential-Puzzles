// random scripts with one row line visited four times, all others twice; test whether two visits can match the price
#include "loss.hpp"
mt19937_64 rng; int rnd(int k){return rng()%k;}
int main(int c,char**v){ int n=atoi(v[1]); double secs=atof(v[2]); rng.seed(atoi(v[3])); int minK=c>4?atoi(v[4]):0; clock_t t0=clock(); long tot=0,tested=0,bad=0; int shown=0; map<int,long> hk;
  while((clock()-t0)/(double)CLOCKS_PER_SEC<secs){ tot++;
    // random tree on n+1 dots: A side and B side
    int na=2+rnd(n-2), nb=n+1-na; if(nb<2)continue; vector<vector<int>> ch(n+1); vector<int> par(n+1,-1); double bias=rnd(3)==0?0.9:0.5;
    auto build=[&](int s,int k){ for(int i=1;i<k;i++){int p; double z=(rng()>>11)*0x1p-53; if(z<bias*0.5)p=s; else if(z<bias)p=s+i-1; else p=s+rnd(i); par[s+i]=p; ch[p].push_back(s+i);} }; build(0,na); build(na,nb);
    function<void(int,vector<int>&)> walk=[&](int x,vector<int>&o){ vector<int> cs=ch[x]; shuffle(cs.begin(),cs.end(),rng); int pos=rnd(cs.size()+1); for(size_t i=0;i<=cs.size();i++){ if((int)i==pos)o.push_back(x); if(i<cs.size())walk(cs[i],o);} };
    auto arcs=[&](int root,vector<int>&x,vector<int>&y){ vector<int> it=ch[root]; it.push_back(-1); shuffle(it.begin(),it.end(),rng); int k=it.size(); if(k<2)return false; int cut=1+rnd(k-1); for(int i=0;i<k;i++){auto&o=i<cut?x:y; if(it[i]<0)o.push_back(root); else walk(it[i],o);} return true; };
    vector<int> X,Y,Z,W; if(!arcs(0,X,Y)||!arcs(na,Z,W))continue; vector<int> tour=X; for(auto*a:{&Z,&Y,&W})tour.insert(tour.end(),a->begin(),a->end());
    // labels: edge to parent of dot x is x-1 for x>=1, x!=na ; central edge label na-1 (x=na)
    par[na]=0; auto up=[&](int x){vector<int> r; while(x>=0&&x!=0){r.push_back(x);x=par[x];} return r;};
    auto path=[&](int a,int b){u32 s=0; for(int x:up(a))s^=1u<<(x-1); for(int x:up(b))s^=1u<<(x-1); return s;};
    vector<u32> rows,cols; for(size_t i=0;i<tour.size();i++){rows.push_back(path(tour[i],tour[(i+1)%tour.size()]));} for(int x:tour){u32 s=x?1u<<(x-1):0; for(int y=1;y<=n;y++)if(par[y]==x)s|=1u<<(y-1); cols.push_back(s);}
    auto match=[&](u32 s,vector<array<int,2>>&o){ vector<int> l; for(int i=0;i<n;i++)if(s>>i&1)l.push_back(i); shuffle(l.begin(),l.end(),rng); for(size_t i=0;i+1<l.size();i+=2)o.push_back({l[i],l[i+1]}); };
    vector<vector<array<int,2>>> mr(rows.size()),mc(cols.size()); int vis=0,K=0; for(size_t i=0;i<rows.size();i++){match(rows[i],mr[i]); K+=mr[i].size(); vis+=__builtin_popcount(rows[i]);} for(size_t i=0;i<cols.size();i++){match(cols[i],mc[i]);K+=mc[i].size();vis+=__builtin_popcount(cols[i]);}
    if(vis!=4*n+2){puts("bug");return 1;} if(K<minK)continue; Loss q; q.init(n); for(auto&r:mr)for(auto&p:r)q.eg(p[0],p[1]); for(auto&r:mc)for(auto&p:r)q.eh(p[0],p[1]);
    int E=0; for(int i=0;i<n;i++)E+=__builtin_popcount(q.g[i])+__builtin_popcount(q.h[i]); E/=2; int need=K-2; if(E-need<0)continue; tested++; hk[K]++; int r=q.gain(E-need); if(r<need){ bad++; if(shown<5){shown++; printf("COUNTEREXAMPLE n=%d cost %d K %d pairs %d two-visit > cost; script (rows / cols alternating):",n,vis-K,K,E); for(size_t i=0;i<tour.size();i++){ printf(" C"); u32 s=cols[i]; for(auto&p:mc[i]){printf("(%d %d)",p[0],p[1]); s&=~(1u<<p[0]|1u<<p[1]);} if(s)printf("(%d)",__builtin_ctz(s)); printf(" R"); s=rows[i]; for(auto&p:mr[i]){printf("(%d %d)",p[0],p[1]); s&=~(1u<<p[0]|1u<<p[1]);} if(s)printf("(%d)",__builtin_ctz(s)); } puts(""); fflush(stdout);} } }
  printf("n=%d generated %ld tested %ld counterexamples %ld\n",n,tot,tested,bad); for(auto&x:hk)printf(" K%d:%ld",x.first,x.second); puts(""); }
