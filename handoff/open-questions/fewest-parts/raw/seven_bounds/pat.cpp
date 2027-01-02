// usage: glob V F E < flows : all complexes with V labels, F triangles, E edges, given branch flow
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long ll;
int V,F,EE,h,m; int due[12][12][3]; bool isH[12][12]; signed char opn[12][12]; // colour+1 of open directed
bool usedE[12][12]; int nused,needOrd,sumdue,nopen; 
struct T{int a,b,c,col;}; vector<T> tri; set<array<int,3>> have; u64 nodes,capn=0; bool aborted;
set<vector<array<int,3>>> sols; set<vector<array<int,3>>> classes; map<vector<array<int,3>>,vector<T>> rep;
int rk(const vector<T>&t,ll p){ static int id[12][12]; memset(id,-1,sizeof id); int n=0; 
 vector<vector<ll>> M; auto row=[&](int a,int b){int x=min(a,b),y=max(a,b); if(id[x][y]<0){id[x][y]=n++; M.push_back(vector<ll>(t.size(),0));} return id[x][y];};
 for(size_t j=0;j<t.size();j++){int v[3]={t[j].a,t[j].b,t[j].c}; for(int i=0;i<3;i++){int a=v[i],b=v[(i+1)%3]; int r=row(a,b); M[r][j]=(M[r][j]+(a<b?1:p-1))%p;}}
 int r=0; auto pw=[&](ll b,ll e){ll x=1;b%=p;while(e){if(e&1)x=x*b%p;b=b*b%p;e>>=1;}return x;};
 for(size_t c=0;c<t.size()&&r<n;c++){int k=-1;for(int i=r;i<n;i++)if(M[i][c]){k=i;break;} if(k<0)continue; swap(M[r],M[k]); ll iv=pw(M[r][c],p-2); for(int i=r+1;i<n;i++)if(M[i][c]){ll q=M[i][c]*iv%p;for(size_t j=c;j<t.size();j++)M[i][j]=(M[i][j]+(p-q)*M[r][j])%p;} r++;}
 return r;}
vector<array<int,3>> canon(const vector<array<int,3>>&s){
 vector<u64> inv(V,1); for(int it=0;it<4;it++){vector<u64> nw(V,0);for(auto&t:s){for(int i=0;i<3;i++){u64 x=inv[t[(i+1)%3]],y=inv[t[(i+2)%3]];u64 z=(x+y)*0x9E3779B97F4A7C15ULL^(x*y);z^=z>>29;z*=0xBF58476D1CE4E5B9ULL;z^=z>>32;nw[t[i]]+=z;}} for(int i=0;i<V;i++){nw[i]+=inv[i]*31;} inv=nw;}
 vector<int> ord(V); iota(ord.begin(),ord.end(),0); sort(ord.begin(),ord.end(),[&](int a,int b){return inv[a]<inv[b];});
 vector<pair<int,int>> cls; for(int i=0;i<V;){int j=i;while(j<V&&inv[ord[j]]==inv[ord[i]])j++;cls.push_back({i,j});i=j;}
 for(auto&c:cls) sort(ord.begin()+c.first,ord.begin()+c.second);
 vector<array<int,3>> best; vector<int> nm(V);
 function<void(size_t)> go=[&](size_t k){ if(k==cls.size()){for(int i=0;i<V;i++)nm[ord[i]]=i; vector<array<int,3>> q; for(auto&t:s){array<int,3>x={nm[t[0]],nm[t[1]],nm[t[2]]};sort(x.begin(),x.end());q.push_back(x);} sort(q.begin(),q.end()); if(best.empty()||q<best)best=q; return;}
  auto b=ord.begin()+cls[k].first,e=ord.begin()+cls[k].second; do go(k+1); while(next_permutation(b,e));};
 go(0); return best;}
// try side a->b colour c. returns kind or -1
inline int side(int a,int b,int c){ if(isH[a][b]){ if(!due[a][b][c])return -1; due[a][b][c]--; sumdue--; return 0;} if(opn[a][b]==c+1){opn[a][b]=0;nopen--;return 1;} if(usedE[a][b])return -1; if(nused==needOrd)return -1; usedE[a][b]=usedE[b][a]=1;nused++;opn[b][a]=c+1;nopen++;return 2;}
inline void unside(int a,int b,int c,int k){ if(k==0){due[a][b][c]++;sumdue++;} else if(k==1){opn[a][b]=c+1;nopen++;} else {usedE[a][b]=usedE[b][a]=0;nused--;opn[b][a]=0;nopen--;}}
bool can(int a,int b,int c){ if(isH[a][b])return due[a][b][c]>0; if(opn[a][b]==c+1)return true; return !usedE[a][b]&&nused<needOrd;}

int ordc[3],mn[3],later[4],dueC[3],cntC[3]; bool findmin; int minfound; int budget;

int cyc, ncol; struct Basis{vector<vector<ll>> v;}; vector<vector<double>> bas; 
// returns false if boundary of tri[from..] is dependent on earlier patches; otherwise pushes reduced vector
bool pushPatch(int from){ static int id[12][12]; vector<double> v(144,0); for(size_t j=from;j<tri.size();j++){int q[3]={tri[j].a,tri[j].b,tri[j].c};for(int i=0;i<3;i++){int a=q[i],b=q[(i+1)%3]; if(isH[a][b]) v[min(a,b)*12+max(a,b)]+=a<b?1:-1;}}
 for(auto&u:bas){int p=0;while(fabs(u[p])<1e-7)p++; double f=v[p]/u[p]; for(int i=0;i<144;i++)v[i]-=f*u[i];} double mx=0;int at=0;for(int i=0;i<144;i++)if(fabs(v[i])>mx){mx=fabs(v[i]);at=i;} if(mx<1e-6)return false; (void)at; for(auto&x:v)if(fabs(x)<1e-9)x=0; bas.push_back(v); return true;}
void fin(){ if(int(tri.size())!=F||nused!=needOrd)return; vector<array<int,3>> s; for(auto&t:tri){array<int,3>x={t.a,t.b,t.c};sort(x.begin(),x.end());s.push_back(x);} sort(s.begin(),s.end()); if(!sols.insert(s).second)return; if(rk(tri,2147483647LL)!=F||rk(tri,7)==F)return; auto c=canon(s); if(classes.insert(c).second)rep[c]=tri;}
void rec(int top,int ci,int st){ if(aborted||(findmin&&minfound))return; if(++nodes>capn&&capn){aborted=true;return;}
 int c=ordc[ci];
 if(!nopen&&(int)tri.size()>st){ int left=0; if(!findmin)for(int i=ci+1;i<3;i++)left+=mn[i]>0; int q=bas.size()+1; if(q+left+(dueC[c]>0)>(findmin?cyc-ncol+1:cyc))return; if(!pushPatch(st))return; rec(top,ci,tri.size()); bas.pop_back(); return;}
 if(!dueC[c]&&!nopen){ if(findmin){minfound=1;return;} if(ci==2){fin();return;} cntC[ci]=tri.size(); rec(top,ci+1,st); return;}
 int maxT=findmin?budget:F-later[ci+1]; int L=maxT-(int)tri.size(); if(L<=0||dueC[c]+nopen>3*L)return;
 int bn=99,ba=0,bb=0,lim=min(top+1,V); bool anyopen=nopen>0;
 for(int a=0;a<top&&bn>0;a++)for(int b=0;b<top&&bn>0;b++)if(a!=b){
  if(isH[a][b]){ if(anyopen&&0)continue; if(due[a][b][c]){int k=0;for(int w=0;w<lim;w++)if(w!=a&&w!=b&&can(b,w,c)&&can(w,a,c)){array<int,3>x={a,b,w};sort(x.begin(),x.end());if(!have.count(x))k++;} int tot=k+((lim>top)?V-lim:0); if(tot<due[a][b][c])return; if(anyopen){continue;} if(k<bn){bn=k;ba=a;bb=b;}}}
  else if(opn[a][b]){int k=0;for(int w=0;w<lim;w++)if(w!=a&&w!=b&&can(b,w,c)&&can(w,a,c))k++; if(k<bn){bn=k;ba=a;bb=b;}}}
 if(bn==0||bn==99)return; int a=ba,b=bb; 
 auto sd=[&](int p,int q){int k=side(p,q,c); if(k==0)dueC[c]--; return k;}; auto us=[&](int p,int q,int k){unside(p,q,c,k); if(k==0)dueC[c]++;};
 int k0=sd(a,b);
 for(int w=0;w<lim;w++)if(w!=a&&w!=b){array<int,3>x={a,b,w};sort(x.begin(),x.end()); if(have.count(x))continue; int k1=sd(b,w); if(k1<0)continue; int k2=sd(w,a); if(k2<0){us(b,w,k1);continue;} tri.push_back({a,b,w,c});have.insert(x); rec(max(top,w+1),ci,st); have.erase(x);tri.pop_back(); us(w,a,k2);us(b,w,k1);}
 us(a,b,k0);
}
bool prep(u64 cap){ // minima per colour, order by slack-free first
 cyc=m-h+1; {int p[12];for(int i=0;i<h;i++)p[i]=i;int comps=h;function<int(int)> f=[&](int x){return p[x]==x?x:f(p[x]);};for(int a=0;a<h;a++)for(int b=0;b<a;b++)if(isH[a][b]&&f(a)!=f(b)){p[f(a)]=f(b);comps--;}cyc=m-h+comps;} ncol=0; for(int c=0;c<3;c++){int d=0;for(int a=0;a<h;a++)for(int b=0;b<h;b++)if(isH[a][b])d+=due[a][b][c];ncol+=d>0;} bas.clear(); int lo[3]; u64 save=capn; capn=0; findmin=true; for(int c=0;c<3;c++){ dueC[c]=0; for(int a=0;a<h;a++)for(int b=0;b<h;b++)if(isH[a][b])dueC[c]+=due[a][b][c]; }
 int so=needOrd; needOrd=1000; for(int c=0;c<3;c++){ ordc[0]=c; lo[c]=99; if(!dueC[c]){lo[c]=0;continue;} for(budget=1;budget<=F;budget++){ if((budget-dueC[c])%2)continue; minfound=0; rec(h,0,0); if(minfound){lo[c]=budget;break;} } }
 needOrd=so; findmin=false; capn=save; nodes=0; int o[3]={0,1,2}; sort(o,o+3,[&](int x,int y){return lo[x]>lo[y];}); later[3]=0; for(int i=2;i>=0;i--){ordc[i]=o[i];later[i]=later[i+1]+lo[o[i]];} for(int i=0;i<3;i++)mn[i]=lo[ordc[i]]; return later[0]<=F; }
int main(int ac,char**av){ V=atoi(av[1]);F=atoi(av[2]);EE=atoi(av[3]); int from=ac>4?atoi(av[4]):0,to=ac>5?atoi(av[5]):1<<30; if(ac>6)capn=strtoull(av[6],0,10); int id=0; size_t tot=0; map<vector<array<int,3>>,vector<T>> all;
 while(scanf("%d %d",&h,&m)==2){ memset(due,0,sizeof due);memset(isH,0,sizeof isH);memset(opn,0,sizeof opn);memset(usedE,0,sizeof usedE);nused=nopen=0;sumdue=0; string desc;
  for(int i=0;i<m;i++){int a,b,r[3],z[3];scanf("%d %d %d %d %d %d %d %d",&a,&b,r,r+1,r+2,z,z+1,z+2);isH[a][b]=isH[b][a]=1;usedE[a][b]=usedE[b][a]=1;for(int c=0;c<3;c++){due[a][b][c]=max(0,r[c])+z[c];due[b][a][c]=max(0,-r[c])+z[c];sumdue+=abs(r[c])+2*z[c];} desc+=to_string(a)+to_string(b)+":"+to_string(r[0])+","+to_string(r[1])+","+to_string(r[2])+(z[0]+z[1]+z[2]?"*":"")+" ";}
  int me=id++; if(me<from||me>=to||h>V)continue; needOrd=EE-m; if(3*F!=sumdue+2*needOrd){printf("flow %d count mismatch\n",me);continue;}
  nodes=0;aborted=false;sols.clear();classes.clear();rep.clear();tri.clear();have.clear(); if(!prep(0)){printf("flow %d h%d m%d least %d+%d+%d\n",me,h,m,mn[0],mn[1],mn[2]);continue;} rec(h,0,0);
  {printf("flow %d h%d m%d least %d+%d+%d nodes %llu%s sols %zu classes %zu | %s\n",me,h,m,mn[0],mn[1],mn[2],nodes,aborted?" ABORT":"",sols.size(),classes.size(),desc.c_str());fflush(stdout);}
  tot+=nodes; for(auto&x:rep)all.insert(x);}
 printf("flows %d nodes %zu total classes %zu\n",id,tot,all.size());
 for(auto&x:all){printf("C");for(auto&t:x.second)printf(" %d-%d-%d/%d",t.a,t.b,t.c,t.col);puts("");}
}
