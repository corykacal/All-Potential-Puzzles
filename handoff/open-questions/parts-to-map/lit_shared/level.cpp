// Level of a voxel puzzle: fewest moves until some group of parts is free. One move slides one group any whole number of cells along one axis.
// Reads a .puz file (nx ny nz, cell size, labels). usage: level file.puz [maxstates]
#include <bits/stdc++.h>
using namespace std; typedef array<int,3> V;
int K; vector<vector<V>> P; vector<vector<vector<char>>> bad; int R;
static inline int id(int x,int y,int z){return ((x+R)*(2*R+1)+(y+R))*(2*R+1)+(z+R);}
int main(int c,char**v){ ifstream f(v[1]); int n[3]; double s; f>>n[0]>>n[1]>>n[2]>>s>>s>>s; vector<int> L; int q; while(f>>q)L.push_back(q);
 if((int)L.size()!=n[0]*n[1]*n[2]){printf("size mismatch %zu\n",L.size());return 1;}
 size_t cap=c>2?atol(v[2]):3000000; K=*max_element(L.begin(),L.end());
 int best=-1,bo=0; vector<vector<V>> keep; int ord[2][3]={{0,1,2},{2,1,0}};
 for(int o=0;o<2;o++){ P.assign(K,{}); // o=0: last index fastest, o=1: first index fastest
  size_t i=0; if(o==0) for(int x=0;x<n[0];x++)for(int y=0;y<n[1];y++)for(int z=0;z<n[2];z++){int l=L[i++];if(l>0)P[l-1].push_back({x,y,z});}
  else for(int z=0;z<n[2];z++)for(int y=0;y<n[1];y++)for(int x=0;x<n[0];x++){int l=L[i++];if(l>0)P[l-1].push_back({x,y,z});}
  int comps=0; for(auto&p:P){set<V> S(p.begin(),p.end()); while(!S.empty()){comps++; vector<V> st{*S.begin()};S.erase(S.begin()); while(!st.empty()){V a=st.back();st.pop_back();for(int d=0;d<3;d++)for(int e=-1;e<2;e+=2){V b=a;b[d]+=e;auto it=S.find(b);if(it!=S.end()){S.erase(it);st.push_back(b);}}}}}
  if(best<0||comps<best){best=comps;bo=o;keep=P;} }
 P=keep; R=max({n[0],n[1],n[2]})+1; int M=2*R+1; bad.assign(K,vector<vector<char>>(K));
 for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(i!=j){bad[i][j].assign(M*M*M,0);for(auto&a:P[i])for(auto&b:P[j])bad[i][j][id(a[0]-b[0],a[1]-b[1],a[2]-b[2])]=1;} // shift j-i that overlaps
 auto hit=[&](int i,int j,V d){for(int k=0;k<3;k++)if(abs(d[k])>=R)return false; return (bool)bad[i][j][id(d[0],d[1],d[2])];};
 typedef vector<signed char> S; S s0(3*K,0); auto norm=[&](S&t){for(int i=K-1;i>=0;i--)for(int k=0;k<3;k++)t[3*i+k]-=t[k];};
 struct H{size_t operator()(const S&a)const{size_t h=1469598103934665603ull;for(auto x:a){h^=(unsigned char)x;h*=1099511628211ull;}return h;}};
 unordered_map<S,int,H> D; D[s0]=0; deque<S> Q{s0}; int lev=-1; size_t moves=0; bool capped=false;
 while(!Q.empty()&&lev<0){ S t=Q.front();Q.pop_front(); int d0=D[t];
  for(int g=1;g<(1<<(K-1))&&lev<0;g++){ int G=g<<1; // group without part 0 (moving the rest the other way is the same)
   for(int k=0;k<3&&lev<0;k++)for(int e=-1;e<2;e+=2){ S u=t; for(int st=1;;st++){ bool ok=true; for(int i=0;i<K;i++)if(G>>i&1)u[3*i+k]+=e;
     for(int i=0;i<K&&ok;i++)if(G>>i&1)for(int j=0;j<K&&ok;j++)if(!(G>>j&1)){V d;for(int a=0;a<3;a++)d[a]=u[3*j+a]-u[3*i+a]; if(hit(i,j,d))ok=false;}
     if(!ok)break; if(st>2*R){lev=d0+1;break;} S w=u;norm(w); moves++; if(!D.count(w)){D[w]=d0+1;Q.push_back(w);} }
     if(lev>=0)break; } }
  if(D.size()>cap){capped=true;break;} }
 printf("parts %d comps %d order %d level %d states %zu moves %zu%s\n",K,best,bo,lev,D.size(),moves,capped?" CAPPED":""); }
