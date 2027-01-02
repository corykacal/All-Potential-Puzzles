#define LIB
#include "search.cpp"
int main(int c,char**v){ N=5; R=atof(v[1]); P[0]=1; for(int i=1;i<8;i++)P[i]=P[i-1]*S; vector<Dragon> g(N); for(auto&d:g) if(scanf("%lf,%lf,%lf,%lf,%lf,%lf",&d.nl,&d.k1,&d.k2,&d.ta,&d.tl,&d.tk)!=6) return 1;
 Model m; build(g,m); solve(m); u32 s=0; for(int i=0;i<N;i++) s+=atoi(v[2+i])/15*P[i];
 while(1){ u32 x=s; printf("%d : ",dist_[s]); for(int i=0;i<N;i++){printf("%s%d",i?",":"",x%S*15);x/=S;} int nb=0,good=0; u32 best=s; int bi=0,bk=0; set<int> A; nbrs(m,s,[&](u32 t,int i,int k){nb++;A.insert(i); if(dist_[t]<dist_[s]){good++; if(best==s||abs(k)<abs(bk)){best=t;bi=i;bk=k;}}}); printf("  can move %zu dragons, %d placings, %d good; take %d by %d\n",A.size(),nb,good,bi,bk*15); if(!dist_[s]||dist_[s]==255)break; s=best; } }
