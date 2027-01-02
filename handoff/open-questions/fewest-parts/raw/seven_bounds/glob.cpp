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
void rec(int top){ if(aborted)return; if(++nodes>capn&&capn){aborted=true;return;}
 int L=F-tri.size(); if(sumdue+nopen==0){ if(L||nused!=needOrd)return; vector<array<int,3>> s; for(auto&t:tri){array<int,3>x={t.a,t.b,t.c};sort(x.begin(),x.end());s.push_back(x);} sort(s.begin(),s.end()); if(!sols.insert(s).second)return; if(rk(tri,2147483647LL)!=F||rk(tri,7)==F)return; auto c=canon(s); if(classes.insert(c).second)rep[c]=tri; return;}
 if(3*L!=sumdue+nopen+2*(needOrd-nused))return; // should be invariant
 int bn=99,ba=0,bb=0,bc=0; int lim=min(top+1,V);
 for(int a=0;a<top&&bn>0;a++)for(int b=0;b<top&&bn>0;b++)if(a!=b){ if(isH[a][b]){for(int c=0;c<3;c++)if(due[a][b][c]){int k=0;for(int w=0;w<lim;w++)if(w!=a&&w!=b&&can(b,w,c)&&can(w,a,c)){array<int,3>x={a,b,w};sort(x.begin(),x.end());if(!have.count(x))k++;} if(k<due[a][b][c]&&!(lim>top&&due[a][b][c]<=k+V-lim))k=0; if(k<bn){bn=k;ba=a;bb=b;bc=c;}}}
  else if(opn[a][b]){int c=opn[a][b]-1,k=0;for(int w=0;w<lim;w++)if(w!=a&&w!=b&&can(b,w,c)&&can(w,a,c))k++; if(k<bn){bn=k;ba=a;bb=b;bc=c;}}}
 if(bn==0)return; int a=ba,b=bb,c=bc; int k0=side(a,b,c);
 for(int w=0;w<lim;w++)if(w!=a&&w!=b){array<int,3>x={a,b,w};sort(x.begin(),x.end()); if(have.count(x))continue; int k1=side(b,w,c); if(k1<0)continue; int k2=side(w,a,c); if(k2<0){unside(b,w,c,k1);continue;} tri.push_back({a,b,w,c});have.insert(x); rec(max(top,w+1)); have.erase(x);tri.pop_back(); unside(w,a,c,k2);unside(b,w,c,k1);}
 unside(a,b,c,k0);
}
int main(int ac,char**av){ V=atoi(av[1]);F=atoi(av[2]);EE=atoi(av[3]); int from=ac>4?atoi(av[4]):0,to=ac>5?atoi(av[5]):1<<30; if(ac>6)capn=strtoull(av[6],0,10); int id=0; size_t tot=0; map<vector<array<int,3>>,vector<T>> all;
 while(scanf("%d %d",&h,&m)==2){ memset(due,0,sizeof due);memset(isH,0,sizeof isH);memset(opn,0,sizeof opn);memset(usedE,0,sizeof usedE);nused=nopen=0;sumdue=0; string desc;
  for(int i=0;i<m;i++){int a,b,r[3],z[3];scanf("%d %d %d %d %d %d %d %d",&a,&b,r,r+1,r+2,z,z+1,z+2);isH[a][b]=isH[b][a]=1;usedE[a][b]=usedE[b][a]=1;for(int c=0;c<3;c++){due[a][b][c]=max(0,r[c])+z[c];due[b][a][c]=max(0,-r[c])+z[c];sumdue+=abs(r[c])+2*z[c];} desc+=to_string(a)+to_string(b)+":"+to_string(r[0])+","+to_string(r[1])+","+to_string(r[2])+(z[0]+z[1]+z[2]?"*":"")+" ";}
  int me=id++; if(me<from||me>=to||h>V)continue; needOrd=EE-m; if(3*F!=sumdue+2*needOrd){printf("flow %d count mismatch\n",me);continue;}
  nodes=0;aborted=false;sols.clear();classes.clear();rep.clear();tri.clear();have.clear(); rec(h);
  if(classes.size()||aborted) {printf("flow %d h%d m%d nodes %llu%s sols %zu classes %zu | %s\n",me,h,m,nodes,aborted?" ABORT":"",sols.size(),classes.size(),desc.c_str());fflush(stdout);}
  tot+=nodes; for(auto&x:rep)all.insert(x);}
 printf("flows %d nodes %zu total classes %zu\n",id,tot,all.size());
 for(auto&x:all){printf("C");for(auto&t:x.second)printf(" %d-%d-%d/%d",t.a,t.b,t.c,t.col);puts("");}
}
