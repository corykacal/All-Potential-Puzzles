// snake on the edges of a polyhedron drawn on a ball. Stones close some edges. Goal: nothing of the body on the crack (belt)
#include <bits/stdc++.h>
using namespace std; typedef array<double,3> V; typedef vector<short> S;
double R=50;V operator-(V a,V b){return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};}double dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}V uni(V a){double l=sqrt(dot(a,a));return {a[0]/l,a[1]/l,a[2]/l};}
double D(V a,V b){return R*sqrt(max(0.,dot(a-b,a-b)));}
struct HS{size_t operator()(const S&v)const{size_t h=1469598103934665603ull;for(auto c:v){h^=(size_t)c+77;h*=1099511628211ull;}return h;}};
int main(int c,char**a){ // file seed secs K minLen maxLen want stonesMin stonesMax
 ifstream f(a[1]);int nv,ne;f>>nv>>ne>>R;vector<V> P(nv);for(auto&p:P)f>>p[0]>>p[1]>>p[2];vector<array<int,3>> E(ne);for(auto&e:E)f>>e[0]>>e[1]>>e[2]; // e[2]: 1 belt, 2 upper, 3 lower
 mt19937 rg(atoi(a[2]));double secs=atof(a[3]);int K=atoi(a[4]),lo=atoi(a[5]),hi=atoi(a[6]),want=atoi(a[7]),s0=atoi(a[8]),s1=atoi(a[9]);int mode=c>10?atoi(a[10]):0;double CL=13.5;
 double hh=atof(a[4]);vector<V> p=P;vector<int> KK;int n=nv;for(auto&e:E){double L=0;V q=P[e[0]];bool lat=fabs(P[e[0]][2]-P[e[1]][2])<1e-6;auto at=[&](double t){V q;for(int i=0;i<3;i++)q[i]=P[e[0]][i]*(1-t)+P[e[1]][i]*t;if(lat){double r=sqrt((1-P[e[0]][2]*P[e[0]][2])/(q[0]*q[0]+q[1]*q[1]));q[0]*=r;q[1]*=r;return q;}return uni(q);};for(int k=1;k<=50;k++){V z=at(k/50.);L+=D(z,q);q=z;}KK.push_back(max(2,(int)round(L/hh)));n+=KK.back()-1;}vector<vector<int>> es;vector<char> belt(n,0);vector<int> onEdge(n,-1);
 for(auto&e:E){int K=KK[es.size()];vector<int> z{e[0]};for(int k=1;k<K;k++){double t=double(k)/K;V q;for(int i=0;i<3;i++)q[i]=P[e[0]][i]*(1-t)+P[e[1]][i]*t;if(fabs(P[e[0]][2]-P[e[1]][2])<1e-6){double r=sqrt((1-P[e[0]][2]*P[e[0]][2])/(q[0]*q[0]+q[1]*q[1]));q[0]*=r;q[1]*=r;}else q=uni(q);onEdge[p.size()]=es.size();p.push_back(q);z.push_back(p.size()-1);}z.push_back(e[1]);es.push_back(z);if(e[2]==1)for(int v:z)belt[v]=1;}
 vector<vector<char>> bad(n,vector<char>(n));vector<char> offb(n,1);for(int i=0;i<n;i++)for(int j=0;j<n;j++){bad[i][j]=D(p[i],p[j])<CL;if(belt[j]&&D(p[i],p[j])<8.5)offb[i]=0;}
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};map<int,map<int,int>> hist;long it=0;
 while(el()<secs){it++;int ns=s0+rg()%(s1-s0+1);vector<char> stone(ne,0);for(int i=0;i<ns;i++){int e=rg()%ne;if(mode==3&&rg()%3)e=rg()%ne;if(mode==1&&E[e][2]==1)continue;stone[e]=1;}if(mode==2)for(int e=0;e<ne;e++)if(E[e][2]==3)stone[e]=1;
  vector<vector<int>> adj(n);for(int e=0;e<ne;e++)if(!stone[e])for(int k=0;k<KK[e];k++){adj[es[e][k]].push_back(es[e][k+1]);adj[es[e][k+1]].push_back(es[e][k]);}
  // body half-length near a stone is ignored: a closed edge is simply not there
  int N=(lo+rg()%(hi-lo+1))+1;int gap=(int)ceil(20/hh);
  vector<S> st;unordered_map<S,int,HS> id;bool over=false;S cur;
  function<void(int)> g=[&](int v){if(over)return;for(int i=0;i+gap<=(int)cur.size();i++)if(bad[v][cur[i]])return;int pr=cur.size()>1?cur[cur.size()-2]:-1;if(v==pr)return;cur.push_back(v);if((int)cur.size()==N){id.emplace(cur,st.size());st.push_back(cur);if(st.size()>60000)over=true;}else for(int w:adj[v])if(cur.size()<2||w!=cur[cur.size()-2])g(w);cur.pop_back();};
  for(int v=0;v<n&&!over;v++)g(v);if(over){hist[N-1][-9]++;continue;}if(st.empty())continue;int m=st.size();
  vector<vector<int>> nx[2];nx[0].resize(m);nx[1].resize(m);for(int k=0;k<m;k++){auto&x=st[k];for(int w:adj[x[N-1]]){if(w==x[N-2])continue;S y(x.begin()+1,x.end());y.push_back(w);auto t=id.find(y);if(t==id.end())continue;bool b=false;for(int i=0;i+gap<=N;i++)b|=bad[w][x[i]];if(b)continue;nx[1][k].push_back(t->second);nx[0][t->second].push_back(k);}}
  vector<array<int,2>> d(m,{1<<29,1<<29});deque<pair<int,int>> q;int goals=0;for(int k=0;k<m;k++){bool ok=true;for(int v:st[k])ok&=offb[v];if(ok){goals++;d[k]={1,1};q.push_back({k,0});q.push_back({k,1});}}
  if(!goals){hist[N-1][-2]++;continue;}
  while(q.size()){auto[k,z]=q.front();q.pop_front();int dk=d[k][z];for(int t:nx[z][k])if(d[t][z]>dk){d[t][z]=dk;q.push_front({t,z});}if(d[k][1-z]>dk+1){d[k][1-z]=dk+1;q.push_back({k,1-z});}}
  int far=-1,fb=-1,F=-1,FB=-1,comp=0;for(int k=0;k<m;k++){int x=min(d[k][0],d[k][1]);if(x>=1<<29)continue;comp++;if(x>far)far=x,F=k;int b=0;for(int v:st[k])b+=belt[v];if(b==N&&x>fb)fb=x,FB=k;}
  hist[N-1][fb]++;
  if(fb>=want){printf("%d %d N %d K %d states %d comp %d goals %d stones",fb,far,N-1,K,m,comp,goals);for(int e=0;e<ne;e++)if(stone[e])printf(" %d",e);printf(" start");for(int v:st[FB])printf(" %d",v);puts("");fflush(stdout);}
 }
 fprintf(stderr,"%ld boards\n",it);for(auto&h:hist){fprintf(stderr,"len %d: ",h.first);for(auto&x:h.second)fprintf(stderr,"%d:%d ",x.first,x.second);fprintf(stderr,"\n");}
}
