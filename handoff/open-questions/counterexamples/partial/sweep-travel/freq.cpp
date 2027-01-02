#include <bits/stdc++.h>
using namespace std;
typedef array<int,3> P;
vector<vector<int>> W;
vector<int> ex(vector<int> t){t.push_back(5);vector<int> w{0};for(int x:t)while(w.back()!=x)w.push_back(w.back()+(x>w.back()?1:-1));return w;}
map<P,int> id;vector<P> st;vector<vector<int>> nb;
int main(){
 W={ex({4,1,4,1,4,3}),ex({3,2,3,2,3,2}),ex({3,1,4,1,3,1})};
 st.push_back({0,0,0});id[st[0]]=0;vector<int> par{-1};
 for(size_t q=0;q<st.size();q++){P s=st[q];nb.push_back({});
  for(int dh=-1;dh<=1;dh+=2)for(int m=0;m<8;m++){P t=s;bool ok=true;for(int i=0;i<3;i++){t[i]+=(m>>(2-i)&1)?1:-1;if(t[i]<0||t[i]>=(int)W[i].size()||W[i][t[i]]!=W[i][s[i]]+dh){ok=false;break;}}
   if(!ok)continue;if(!id.count(t)){id[t]=st.size();st.push_back(t);par.push_back(q);}nb[q].push_back(id[t]);}}
 int N=st.size(),G=id[P{(int)W[0].size()-1,(int)W[1].size()-1,(int)W[2].size()-1}],CP=id[P{11,9,3}];
 // loops: list of directed edge walks as tree-path combos; coefficient of each directed edge computed through potentials
 vector<pair<int,int>> non;for(int u=0;u<N;u++)for(int v:nb[u])if(v>u&&par[v]!=u)non.push_back({u,v});
 int L=non.size()+1;printf("N %d loops %d\n",N,L);
 vector<int> dep(N,0);
 long long tot=0,solv=0;map<pair<int,int>,long long> freq;map<vector<int>,pair<int,int>> memo;long long cls=0;
 map<pair<int,int>,long long> f2; // two changes each
 long long two=0,twob=0;
 auto solve=[&](int a,int b,int X,int Y){ // returns (word,both), winding modulo nothing, |w|<=40
  const int R=40;auto wt=[&](int u,int v){int xu=X>>st[u][a]&1,xv=X>>st[v][a]&1,yu=Y>>st[u][b]&1;return (1-yu)*(xv-xu);};
  vector<int> D(N*2*(2*R+1),-1);auto ix=[&](int u,int f,int w){return (u*2+f)*(2*R+1)+w+R;};
  deque<array<int,3>> q{{0,0,0}};D[ix(0,0,0)]=0;int A=-1,B=-1;
  while(!q.empty()){auto [u,f,w]=q.front();q.pop_front();int d=D[ix(u,f,w)];if(u==G){if(w==0){if(A<0)A=d;if(f&&B<0){B=d;}}if(A>=0&&B>=0)break;continue;}
   for(int v:nb[u]){int z=w+wt(u,v);if(abs(z)>R)continue;int g=f|(v==CP);if(D[ix(v,g,z)]<0){D[ix(v,g,z)]=d+1;q.push_back({v,g,z});}}}
  return make_pair(A,B);};
 int prs[3][2]={{0,1},{0,2},{1,2}};
 for(auto&pr:prs){int a=pr[0],b=pr[1];int na=W[a].size(),nbb=W[b].size();
  auto bands=[&](int t,int m){int r=0;for(size_t e=0;e+1<W[t].size();e++)if((m>>e&1)!=(m>>(e+1)&1))r|=1<<min(W[t][e],W[t][e+1]);return r;};
  auto chg=[&](int t,int m){int r=0;for(size_t e=0;e+1<W[t].size();e++)r+=(m>>e&1)!=(m>>(e+1)&1);return r;};
  vector<vector<int>> B(32);for(int m=1;m<1<<(nbb-2);m++)B[bands(b,m<<1)].push_back(m<<1);
  long long pt=0,ps=0;set<vector<int>> pc,pcs;
  // linear coefficients: for fixed X, loop value = const_l - sum_y coeff
  for(int mm=1;mm<1<<(na-2);mm++){int X=mm<<1,bx=bands(a,X);
   // potentials per y index: value on edge u->v = dx - y(u)dx. base part telescopes. keep coeff[j][l]
   vector<vector<int>> pot(nbb+1,vector<int>(N,0));
   for(int v=1;v<N;v++){int u=par[v];int dx=(X>>st[v][a]&1)-(X>>st[u][a]&1);for(int j=0;j<=nbb;j++)pot[j][v]=pot[j][u];if(dx){pot[nbb][v]+=dx;pot[st[u][b]][v]-=dx;}}
   vector<vector<signed char>> C(nbb+1,vector<signed char>(L));
   for(int j=0;j<=nbb;j++){for(size_t k=0;k<non.size();k++){auto [u,v]=non[k];int dx=(X>>st[v][a]&1)-(X>>st[u][a]&1);int r=pot[j][u]-pot[j][v];if(j==nbb)r+=dx;else if(st[u][b]==j)r-=dx;C[j][k]=r;}C[j][L-1]=pot[j][G];}
   int cx=chg(a,X);
   for(int s=0;s<32;s++){if(s&bx)continue;
    // split table
    if(B[s].empty())continue;
    int lo=nbb/2,hi=nbb-lo;static vector<vector<signed char>> TL,TH;TL.assign(1<<lo,C[nbb]);TH.assign(1<<hi,vector<signed char>(L,0));
    for(int m=1;m<1<<lo;m++){int j=__builtin_ctz(m);for(int l=0;l<L;l++)TL[m][l]=TL[m&(m-1)][l]+C[j][l];}
    for(int m=1;m<1<<hi;m++){int j=__builtin_ctz(m);for(int l=0;l<L;l++)TH[m][l]=TH[m&(m-1)][l]+C[lo+j][l];}
    unordered_map<string,pair<long long,int>> loc;
    string key(L,0);
    for(int Y:B[s]){auto&p=TL[Y&((1<<lo)-1)];auto&q=TH[Y>>lo];for(int l=0;l<L;l++)key[l]=p[l]+q[l];
     auto it=loc.find(key);if(it==loc.end())it=loc.emplace(key,make_pair(0LL,Y)).first;it->second.first++;
     if(cx==2&&chg(b,Y)==2)f2[{a*100+b,0}]++, two++;}
    for(auto&kv:loc){vector<int> k(kv.first.size());int sg=0;for(int l=0;l<L;l++){int c=(signed char)kv.first[l];if(!sg&&c)sg=c>0?1:-1;k[l]=c*(sg?sg:1);}
     auto it=memo.find(k);if(it==memo.end())it=memo.emplace(k,solve(a,b,X,kv.second.second)).first;
     pc.insert(k);if(it->second.first>=0)pcs.insert(k);
     freq[it->second]+=kv.second.first;pt+=kv.second.first;if(it->second.first>=0)ps+=kv.second.first;}
   }}
  printf("pair %d%d %lld solvable %lld classes %zu %zu\n",a,b,pt,ps,pc.size(),pcs.size());tot+=pt;solv+=ps;}
 printf("total %lld %lld classes %zu two-change %lld\n",tot,solv,memo.size(),two);
 for(auto&f:freq)printf("%d %d %lld\n",f.first.first,f.first.second,f.second);
}
