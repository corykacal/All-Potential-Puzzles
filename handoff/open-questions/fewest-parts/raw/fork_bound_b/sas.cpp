// anneal (perm,P): minimise number of orders on minima for which the start-order recipe works
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
mt19937_64 rng; int n,KM;
struct I{ vector<int> pm; set<pair<int,int>> S; };
u32 Qu[32],Qd[32],Pu[32],Pd[32];
void closeP(const I&a){
  for(int i=0;i<n;i++)Qu[i]=Qd[i]=Pu[i]=Pd[i]=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(a.pm[i]<a.pm[j]){Qu[i]|=1u<<j;Qd[j]|=1u<<i;}
  vector<pair<int,int>> st(a.S.begin(),a.S.end());
  auto add=[&](int x,int y){ if(!(Pu[x]>>y&1)) st.push_back({x,y});};
  while(st.size()){auto [x,y]=st.back();st.pop_back(); if(Pu[x]>>y&1)continue; if(!(Qu[x]>>y&1))continue;
    Pu[x]|=1u<<y;Pd[y]|=1u<<x;
    for(u32 m=Qu[x]&Qd[y];m;m&=m-1){int z=__builtin_ctz(m);add(x,z);add(z,y);}
    for(u32 m=Pu[y];m;m&=m-1)add(x,__builtin_ctz(m));
    for(u32 m=Pd[x];m;m&=m-1)add(__builtin_ctz(m),y);}}
double U(){return (rng()>>11)*0x1p-53;}
int mins[32],k; int total;
// returns number of bad quadruples for order pos (pos[i] of i-th min); stop at limit
struct T{u32 Mx,Mz,My;int m;};
vector<T> tr;
void prep(){ k=0;int id[32];for(int i=0;i<n;i++)if(!Pd[i]){id[i]=k;mins[k++]=i;}
  u32 M[32];for(int y=0;y<n;y++){M[y]=0;for(int j=0;j<k;j++)if(mins[j]==y||(Pd[y]>>mins[j]&1))M[y]|=1u<<j;}
  tr.clear(); set<array<u32,4>> seen;
  for(int y=0;y<n;y++)for(u32 zz=Qd[y];zz;zz&=zz-1){int z=__builtin_ctz(zz);
    for(u32 mm=M[y]&~M[z];mm;mm&=mm-1){int j=__builtin_ctz(mm);int m=mins[j]; if(Qd[z]>>m&1)continue;
      for(u32 xx=Qd[z]&~Pd[y];xx;xx&=xx-1){int x=__builtin_ctz(xx); if((M[x]>>j&1)&&0)continue;
        array<u32,4> t{M[x],M[z],M[y],(u32)j}; if(seen.insert(t).second)tr.push_back({t[0],t[1],t[2],j});}}}}
int first(u32 M,const int*pos){int b=-1,bp=99;for(;M;M&=M-1){int i=__builtin_ctz(M);if(pos[i]<bp){bp=pos[i];b=i;}}return bp;}
bool valid(const int*pos){for(auto&t:tr){int pz=first(t.Mz,pos),pm=pos[t.m]; if(!(pz<pm))continue; int px=first(t.Mx,pos); if(pm>px)continue; int py=first(t.My,pos); if(py>pz)continue; return false;}return true;}
double score(){ if(k>KM)return 1e9; int p[16];iota(p,p+k,0);int good=0,tot=0;do{tot++;good+=valid(p);}while(next_permutation(p,p+k)); total=tot; if(!good)return -99; return log2((double)good/tot);}
int main(int c,char**v){n=atoi(v[1]);rng.seed(atoi(v[2]));double TT=atof(v[3]);KM=atoi(v[4]);auto t0=time(0);map<int,int>hist;
  while(time(0)-t0<TT){
   I a; while(1){a.S.clear();a.pm.resize(n);iota(a.pm.begin(),a.pm.end(),0);shuffle(a.pm.begin(),a.pm.end(),rng);
    for(int q=0;q<n*3;q++){int i=rng()%n,j=rng()%n;if(i<j&&a.pm[i]<a.pm[j])a.S.insert({i,j});}
    closeP(a);prep();if(k<=KM)break;}
   double s=score(),best=s;int its=atoi(v[5]);
   for(int it=0;it<its&&time(0)-t0<TT;it++){double temp=0.6*(1-it/(double)its)+1e-3; I b=a;int r=rng()%4;
     if(r==0){int i=rng()%n,j=rng()%n;swap(b.pm[i],b.pm[j]);}
     else if(r==1){int i=rng()%(n);int vv=b.pm[i];for(auto&x:b.pm)if(x==vv+1){x=vv;b.pm[i]=vv+1;break;}}
     else if(r==2&&b.S.size()){auto q=b.S.begin();advance(q,rng()%b.S.size());b.S.erase(q);}
     else {int i=rng()%n,j=rng()%n;if(i>j)swap(i,j);if(i<j&&b.pm[i]<b.pm[j])b.S.insert({i,j});}
     for(auto q=b.S.begin();q!=b.S.end();)if(b.pm[q->first]>b.pm[q->second])q=b.S.erase(q);else ++q;
     closeP(b);prep();double t=score(); if(t<=s||U()<exp((s-t)/temp)){a=b;s=t;} best=min(best,s);
     if(s<-50)break;}
   closeP(a);prep();score();hist[(int)floor(best*2)]++;
   printf("%.3f %d %d :",s,k,n);for(int x:a.pm)printf(" %d",x);printf(" :");
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(Pu[i]>>j&1)printf(" %d-%d",i,j);puts("");fflush(stdout);}
  for(auto&h:hist)fprintf(stderr,"%g:%d ",h.first/2.0,h.second);fprintf(stderr,"\n");}
