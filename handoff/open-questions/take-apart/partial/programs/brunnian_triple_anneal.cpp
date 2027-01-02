// search for small Brunnian triples of polycubes
#include <bits/stdc++.h>
using namespace std;
typedef array<int,3> V;
int BX,BY,BZ; mt19937_64 rng;
int id(int x,int y,int z){return (x*BY+y)*BZ+z;}
struct S{ vector<char> g; }; // 0 none 1..3
static const int D[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
int N;
bool conn(const vector<char>&g,int p,int&cnt){
  int s=-1;cnt=0;for(int i=0;i<N;i++)if(g[i]==p){cnt++;s=i;}
  if(!cnt)return false; static vector<char> seen;seen.assign(N,0);vector<int> st={s};seen[s]=1;int c=0;
  while(!st.empty()){int i=st.back();st.pop_back();c++;int z=i%BZ,y=(i/BZ)%BY,x=i/BZ/BY;
    for(auto&d:D){int a=x+d[0],b=y+d[1],e=z+d[2];if(a<0||b<0||e<0||a>=BX||b>=BY||e>=BZ)continue;int j=id(a,b,e);if(g[j]==p&&!seen[j]){seen[j]=1;st.push_back(j);}}}
  return c==cnt;}
// arrows: blocked[axis][p][q] p moving + hits q
void arrows(const vector<char>&g,bool bl[3][4][4]){
  memset(bl,0,sizeof(bool)*48);
  for(int x=0;x<BX;x++)for(int y=0;y<BY;y++)for(int z=0;z<BZ;z++){int p=g[id(x,y,z)];if(!p)continue;
    if(x+1<BX){int q=g[id(x+1,y,z)];if(q&&q!=p)bl[0][p][q]=1;}
    if(y+1<BY){int q=g[id(x,y+1,z)];if(q&&q!=p)bl[1][p][q]=1;}
    if(z+1<BZ){int q=g[id(x,y,z+1)];if(q&&q!=p)bl[2][p][q]=1;}}}
// free group moves out of 18 (group A={p} up or down)
int freeMoves(bool bl[3][4][4]){int f=0;for(int a=0;a<3;a++)for(int p=1;p<=3;p++){int q=p%3+1,r=q%3+1;
   if(!bl[a][p][q]&&!bl[a][p][r])f++; if(!bl[a][q][p]&&!bl[a][r][p])f++;}return f;}
// pair separable by sliding (full BFS)
bool sep(const vector<char>&g,int p,int q){
  const int R=6,W=2*R+1; static vector<char> col; col.assign(W*W*W,0);
  vector<V> P,Q; for(int x=0;x<BX;x++)for(int y=0;y<BY;y++)for(int z=0;z<BZ;z++){int c=g[id(x,y,z)];if(c==p)P.push_back({x,y,z});if(c==q)Q.push_back({x,y,z});}
  auto k=[&](int a,int b,int c){return ((a+R)*W+b+R)*W+c+R;};
  for(auto&u:P)for(auto&v:Q){int a=u[0]-v[0],b=u[1]-v[1],c=u[2]-v[2];if(abs(a)<=R&&abs(b)<=R&&abs(c)<=R)col[k(a,b,c)]=1;}
  vector<V> st={{0,0,0}};if(col[k(0,0,0)])return false;col[k(0,0,0)]=2;
  while(!st.empty()){V v=st.back();st.pop_back();for(auto&d:D){V w={v[0]+d[0],v[1]+d[1],v[2]+d[2]};if(abs(w[0])>=max({BX,BY,BZ})||abs(w[1])>=max({BX,BY,BZ})||abs(w[2])>=max({BX,BY,BZ}))return true;auto&c=col[k(w[0],w[1],w[2])];if(!c){c=2;st.push_back(w);}}}
  return false;}
double energy(const vector<char>&g,int&tot,int&fm,int&ns){
  tot=0;for(int p=1;p<=3;p++){int c;if(!conn(g,p,c))return 1e9;tot+=c;}
  bool bl[3][4][4];arrows(g,bl);fm=freeMoves(bl);ns=0;
  ns=(!sep(g,1,2))+(!sep(g,1,3))+(!sep(g,2,3));
  return tot+2.0*fm+6.0*ns;}
int main(int c,char**v){BX=atoi(v[1]);BY=atoi(v[2]);BZ=atoi(v[3]);rng.seed(atoi(v[4]));double secs=atof(v[5]);N=BX*BY*BZ;
  int best=1e9;auto t0=chrono::steady_clock::now();
  auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  while(el()<secs){
    vector<char> g(N,0);for(int p=1;p<=3;p++){int i;do i=rng()%N;while(g[i]);g[i]=p;}
    int t,f,n;double e=energy(g,t,f,n);int IT=300000;
    for(int it=0;it<IT;it++){double T=3.0*pow(0.08,it/(double)IT);
      int k=1+rng()%2;vector<pair<int,char>> u;for(int j=0;j<k;j++){int i=rng()%N;u.push_back({i,g[i]});g[i]=rng()%2?0:1+rng()%3;}
      int t2,f2,n2;double e2=energy(g,t2,f2,n2);
      if(e2<=e||exp((e-e2)/T)>(rng()%1000000)/1e6){e=e2;t=t2;f=f2;n=n2;
        if(f==0&&n==0&&t<best){best=t;printf("best %d at %.0fs\n",t,el());for(int z=0;z<BZ;z++){for(int y=0;y<BY;y++){for(int x=0;x<BX;x++)putchar(".ABC"[(int)g[id(x,y,z)]]);putchar(' ');}puts("");}fflush(stdout);}}
      else for(int j=k-1;j>=0;j--)g[u[j].first]=u[j].second;}
  }
  printf("done best %d\n",best);}
