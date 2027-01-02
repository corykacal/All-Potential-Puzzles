// local search: smallest number of triangles / edges on n labels with rank drop mod p (torsion of order p in H1), or double drop mod 2
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937_64 R;
int n,p,need; int eid[12][12];
int rankp(const vector<array<int,3>>&T,int q){ static ll M[130][60]; int m=T.size(),E=n*(n-1)/2;
 for(int i=0;i<m;i++){fill(M[i],M[i]+E,0);auto&t=T[i];M[i][eid[t[0]][t[1]]]=1;M[i][eid[t[1]][t[2]]]=1;M[i][eid[t[0]][t[2]]]=q-1;}
 int r=0; for(int c=0;c<E&&r<m;c++){int k=r;while(k<m&&!M[k][c])k++; if(k==m)continue; if(k!=r)swap_ranges(M[k],M[k]+E,M[r]);
  ll inv=1,b=M[r][c],e=q-2;while(e){if(e&1)inv=inv*b%q;b=b*b%q;e>>=1;}
  for(int j=c;j<E;j++)M[r][j]=M[r][j]*inv%q;
  for(int i=r+1;i<m;i++)if(M[i][c]){ll f=q-M[i][c];for(int j=c;j<E;j++)if(M[r][j])M[i][j]=(M[i][j]+f*M[r][j])%q;} r++;} return r;}
bool ok(const vector<array<int,3>>&T){return rankp(T,1000003)-rankp(T,p)>=need;}
int edges(const vector<array<int,3>>&T){set<int>s;for(auto&t:T){s.insert(eid[t[0]][t[1]]);s.insert(eid[t[1]][t[2]]);s.insert(eid[t[0]][t[2]]);}return s.size();}
int main(int c,char**v){ n=atoi(v[1]);p=atoi(v[2]);need=atoi(v[3]);double sec=atof(v[4]);R.seed(atoi(v[5])); string f; vector<array<int,3>> T0; while(cin>>f)T0.push_back({f[0]-'0',f[1]-'0',f[2]-'0'});
 int k=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)eid[i][j]=eid[j][i]=k++;
 for(auto&t:T0)sort(t.begin(),t.end());
 if(!ok(T0)){puts("start lacks torsion");return 1;}
 auto key=[&](array<int,3>t){return t[0]*144+t[1]*12+t[2];};
 auto T=T0; int bt=T.size(),be=edges(T),best=bt,bestE=be; ll it=0,acc=0; set<vector<int>> seen; auto st=clock(); double temp=.5; ll since=0;
 while(clock()-st<sec*CLOCKS_PER_SEC){ it++; auto U=T; set<int> S; for(auto&t:U)S.insert(key(t));
  auto add=[&](int a,int b,int d){array<int,3>t={a,b,d};sort(t.begin(),t.end());if(t[0]==t[1]||t[1]==t[2])return false;if(S.count(key(t)))return false;S.insert(key(t));U.push_back(t);return true;};
  int mv=R()%5; bool g=true;
  if(mv==0){int i=R()%U.size();U[i]=U.back();U.pop_back();}
  else if(mv==1){g=add(R()%n,R()%n,R()%n);}
  else if(mv==2){ // flip: two triangles on an edge
    int i=R()%U.size(),j=R()%U.size(); auto a=U[i],b=U[j]; vector<int> co,ra,rb; for(int x:a)(count(b.begin(),b.end(),x)?co:ra).push_back(x); for(int x:b)if(!count(a.begin(),a.end(),x))rb.push_back(x);
    if(co.size()!=2)continue; if(i<j)swap(i,j); U.erase(U.begin()+i);U.erase(U.begin()+j); S.erase(key(a));S.erase(key(b)); g=add(ra[0],rb[0],co[0])&&add(ra[0],rb[0],co[1]); }
  else if(mv==3){ // replace triangle by other three of a tetrahedron, or reverse partially
    int i=R()%U.size();auto a=U[i];int w=R()%n; if(count(a.begin(),a.end(),w))continue; U.erase(U.begin()+i);S.erase(key(a)); int q=0; array<array<int,3>,3>c={{{a[0],a[1],w},{a[1],a[2],w},{a[0],a[2],w}}}; for(auto&t:c){auto s=t;sort(s.begin(),s.end()); if(S.count(key(s))){S.erase(key(s));U.erase(find(U.begin(),U.end(),s));} else add(t[0],t[1],t[2]);} }
  else { // move one vertex of one triangle
    int i=R()%U.size();auto a=U[i];U.erase(U.begin()+i);S.erase(key(a)); g=add(a[R()%3==0?2:0],a[1],R()%n); }
  if(!g||U.size()>100)continue; double d=(double)U.size()-T.size()+.3*(edges(U)-edges(T)); if(d>0&&exp(-d/temp)*1e9<R()%1000000000)continue; if(!ok(U))continue;
  T=U;acc++; int e=edges(T);
  if((int)T.size()<best){best=T.size();printf("triangles %d edges %d:",best,e);for(auto&t:T)printf(" %d%d%d",t[0],t[1],t[2]);puts("");fflush(stdout);}
  if(e<bestE){bestE=e;printf("edges %d triangles %zu:",e,T.size());for(auto&t:T)printf(" %d%d%d",t[0],t[1],t[2]);puts("");fflush(stdout);}
  if(it%200000<5)temp=.35+.1*(R()%8); }
 printf("n %d p %d drop %d: best triangles %d best edges %d, proposals %lld accepted %lld\n",n,p,need,best,bestE,it,acc);}
