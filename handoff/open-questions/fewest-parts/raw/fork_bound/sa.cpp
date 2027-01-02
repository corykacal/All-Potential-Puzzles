// anneal (perm,S): minimize number of sampled third orders L for which Q∩L is coherent (constant test).
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
mt19937_64 rng; int n; 
struct I{ vector<int> pm; set<pair<int,int>> S; };
u32 Qu[32],Qd[32],Pu[32],Pd[32];
bool closeP(const I&a){
  for(int i=0;i<n;i++){Qu[i]=Qd[i]=Pu[i]=Pd[i]=0;}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(a.pm[i]<a.pm[j]){Qu[i]|=1u<<j;Qd[j]|=1u<<i;}
  vector<pair<int,int>> st(a.S.begin(),a.S.end());
  auto add=[&](int x,int y){ if(!(Pu[x]>>y&1)) st.push_back({x,y});};
  while(st.size()){auto [x,y]=st.back();st.pop_back(); if(Pu[x]>>y&1)continue; if(!(Qu[x]>>y&1))continue;
    Pu[x]|=1u<<y;Pd[y]|=1u<<x;
    for(u32 m=Qu[x]&Qd[y];m;m&=m-1){int z=__builtin_ctz(m);add(x,z);add(z,y);}
    for(u32 m=Pu[y];m;m&=m-1)add(x,__builtin_ctz(m));
    for(u32 m=Pd[x];m;m&=m-1)add(__builtin_ctz(m),y);}
  return true;}
// greedy linear extension of P with key
void linext(const vector<double>&key,int*ord){u32 left=(n==32?~0u:(1u<<n)-1);
  for(int t=0;t<n;t++){int b=-1;for(u32 m=left;m;m&=m-1){int i=__builtin_ctz(m);if(Pd[i]&left)continue;if(b<0||key[i]<key[b])b=i;}
    ord[t]=b;left&=~(1u<<b);}}
int uf[1024];int fnd(int x){while(uf[x]!=x)x=uf[x]=uf[uf[x]];return x;}
int bad(const int*ord){ // number of incoherent classes
  u32 R[32],RD[32]; int pos[32]; for(int t=0;t<n;t++)pos[ord[t]]=t;
  u32 before=0; for(int t=0;t<n;t++){int i=ord[t];RD[i]=Qd[i]&before;before|=1u<<i;}
  before=0;for(int t=n-1;t>=0;t--){int i=ord[t];R[i]=Qu[i]&before;before|=1u<<i;}
  u32 dn[32];for(int i=0;i<n;i++)dn[i]=Pd[i]|1u<<i;
  for(int x=0;x<n;x++)for(u32 m=R[x]&~Pu[x];m;m&=m-1){int y=__builtin_ctz(m);uf[x*32+y]=x*32+y;}
  for(int x=0;x<n;x++)for(u32 m=R[x]&~Pu[x];m;m&=m-1){int y=__builtin_ctz(m);
    for(u32 k=R[x]&RD[y];k;k&=k-1){int z=__builtin_ctz(k);
      if(Pd[y]>>z&1)uf[fnd(x*32+y)]=fnd(x*32+z); else uf[fnd(x*32+y)]=fnd(z*32+y);}}
  static u32 c[1024];
  for(int x=0;x<n;x++)for(u32 m=R[x]&~Pu[x];m;m&=m-1){int e=x*32+__builtin_ctz(m);c[e]=~0u;}
  for(int x=0;x<n;x++)for(u32 m=R[x]&~Pu[x];m;m&=m-1){int y=__builtin_ctz(m);c[fnd(x*32+y)]&=dn[y];}
  int b=0;for(int x=0;x<n;x++)for(u32 m=R[x]&~Pu[x];m;m&=m-1){int e=x*32+__builtin_ctz(m);if(uf[e]==e&&!c[e])b++;}
  return b;}
double U(){return (rng()>>11)*0x1p-53;}
vector<vector<double>> dirs;
double score(const I&a,int K,double*frac){ closeP(a); int ord[32]; double s=0;int good=0; 
  for(int k=0;k<K;k++){vector<double> key(n);
    if(k<8){int c=k&3;for(int i=0;i<n;i++){double v=(c&1)?a.pm[i]:i; if(c&2)v=-v; key[i]=v;} if(k>=4)for(auto&v:key)v=v; }
    else for(int i=0;i<n;i++)key[i]=dirs[k][i]*(k%3)+dirs[k][30]*i+dirs[k][31]*a.pm[i];
    linext(key,ord);int b=bad(ord); double w=(k<4)?K/8.0:1; if(!b){good++;s+=w;} else s+=w*0.0; if(b)s-=w*0.02*min(b,5);}
  *frac=good/(double)K; return s/K;}
int main(int c,char**v){n=atoi(v[1]);rng.seed(atoi(v[2]));double T=atof(v[3]);int K=atoi(v[4]);auto t0=time(0);
  dirs.assign(K,vector<double>(32));
  while(time(0)-t0<T){ for(auto&d:dirs)for(auto&x:d)x=(U()-.5)*3; for(auto&d:dirs)for(int i=0;i<30;i++)d[i]*=n/3.0;
   I a;a.pm.resize(n);iota(a.pm.begin(),a.pm.end(),0);shuffle(a.pm.begin(),a.pm.end(),rng);
   for(int k=0;k<n*3/2;k++){int i=rng()%n,j=rng()%n;if(i<j&&a.pm[i]<a.pm[j])a.S.insert({i,j});}
   double f,s=score(a,K,&f),best=1,bf=1; int its=6000;
   for(int it=0;it<its&&time(0)-t0<T;it++){double temp=0.03*(1-it/(double)its)+1e-4; I b=a;int r=rng()%4;
     if(r==0){int i=rng()%n,j=rng()%n;swap(b.pm[i],b.pm[j]);}
     else if(r==1){int i=rng()%(n);int vv=b.pm[i];for(auto&x:b.pm)if(x==vv+1){x=vv;b.pm[i]=vv+1;break;}}
     else if(r==2&&b.S.size()){auto q=b.S.begin();advance(q,rng()%b.S.size());b.S.erase(q);}
     else {int i=rng()%n,j=rng()%n;if(i>j)swap(i,j);if(i<j&&b.pm[i]<b.pm[j])b.S.insert({i,j});}
     for(auto q=b.S.begin();q!=b.S.end();)if(b.pm[q->first]>b.pm[q->second])q=b.S.erase(q);else ++q;
     double g,t=score(b,K,&g); if(t<=s||U()<exp((s-t)/temp)){a=b;s=t;f=g;}
     best=min(best,s);bf=min(bf,f);
     if(f==0)break;}
   closeP(a);printf("%.3f %.3f %d :",bf,s,n);for(int x:a.pm)printf(" %d",x);printf(" :");
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(Pu[i]>>j&1)printf(" %d-%d",i,j);puts("");fflush(stdout);}
}
