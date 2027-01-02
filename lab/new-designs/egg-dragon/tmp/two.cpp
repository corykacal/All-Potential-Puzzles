#include <bits/stdc++.h>
using namespace std; typedef array<double,3> V; typedef vector<short> S; typedef long long ll;
double R=50;double dd(V a,V b){double s=0;for(int i=0;i<3;i++)s+=(a[i]-b[i])*(a[i]-b[i]);return R*sqrt(s);}V uni(V a){double l=sqrt(a[0]*a[0]+a[1]*a[1]+a[2]*a[2]);return {a[0]/l,a[1]/l,a[2]/l};}
typedef bitset<128> B;
int main(int c,char**a){ // file seed secs K lo hi want s0 s1 mode
 ifstream f(a[1]);int nv,ne;f>>nv>>ne>>R;vector<V> P(nv);for(auto&p:P)f>>p[0]>>p[1]>>p[2];vector<array<int,3>> E(ne);for(auto&e:E)f>>e[0]>>e[1]>>e[2];
 mt19937 rg(atoi(a[2]));double secs=atof(a[3]);int K=atoi(a[4]),lo=atoi(a[5]),hi=atoi(a[6]),want=atoi(a[7]),s0=atoi(a[8]),s1=atoi(a[9]),mode=atoi(a[10]);double CL=c>11?atof(a[11]):13.5;
 int n=nv+ne*(K-1);vector<V> p=P;vector<vector<int>> es;B belt;
 for(auto&e:E){vector<int> z{e[0]};for(int k=1;k<K;k++){double t=double(k)/K;V q;for(int i=0;i<3;i++)q[i]=P[e[0]][i]*(1-t)+P[e[1]][i]*t;p.push_back(uni(q));z.push_back(p.size()-1);}z.push_back(e[1]);es.push_back(z);if(e[2]==1)for(int v:z)belt[v]=1;}
 vector<B> near(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(dd(p[i],p[j])<CL)near[i][j]=1;
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};map<int,int> hist;long it=0,ex=0;
 while(el()<secs){it++;int ns=s0+rg()%(s1-s0+1);vector<char> stone(ne,0);for(int i=0;i<ns;i++)stone[rg()%ne]=1;if(mode==2)for(int e=0;e<ne;e++)if(E[e][2]==3)stone[e]=1;
  vector<vector<int>> adj(n);for(int e=0;e<ne;e++)if(!stone[e])for(int k=0;k<K;k++){adj[es[e][k]].push_back(es[e][k+1]);adj[es[e][k+1]].push_back(es[e][k]);}
  int N[2];N[0]=lo+1+rg()%(hi-lo+1);N[1]=lo+1+rg()%(hi-lo+1);if(rg()%2)N[1]=N[0];
  vector<S> st[2];vector<B> occ[2],wide[2];vector<vector<int>> nx[2][2];vector<char> off[2],on[2];bool bad=false;
  for(int w=0;w<2&&!bad;w++){unordered_map<string,int> id;S cur;B oc;int L=N[w];auto key=[](const S&x){return string((const char*)x.data(),x.size()*2);};bool over=false;
   function<void(int)> g=[&](int v){if(over||oc[v])return;if(cur.size()>=2){B t=near[v];t[cur.back()]=0;if((t&oc).any())return;}cur.push_back(v);oc[v]=1;if((int)cur.size()==L){id[key(cur)]=st[w].size();st[w].push_back(cur);occ[w].push_back(oc);if(st[w].size()>1500)over=true;}else for(int u:adj[v])g(u);oc[v]=0;cur.pop_back();};
   for(int v=0;v<n&&!over;v++)g(v);if(over||st[w].size()<4){bad=true;break;}int m=st[w].size();nx[w][0].resize(m);nx[w][1].resize(m);off[w].resize(m);on[w].resize(m);wide[w].resize(m);
   for(int k=0;k<m;k++){auto&x=st[w][k];for(int v:x)wide[w][k]|=near[v];off[w][k]=(occ[w][k]&belt).none();on[w][k]=(occ[w][k]&~belt).none();for(int u:adj[x[L-1]]){if(occ[w][k][u])continue;S y(x.begin()+1,x.end());y.push_back(u);auto t=id.find(key(y));if(t==id.end())continue;nx[w][1][k].push_back(t->second);nx[w][0][t->second].push_back(k);}}
   if(count(off[w].begin(),off[w].end(),1)==0)bad=true;}
  if(bad){hist[-5]++;continue;}
  int m0=st[0].size(),m1=st[1].size();ll M=(ll)m0*m1;if(M>600000){hist[-6]++;continue;}ex++;
  vector<char> ok(M);for(int i=0;i<m0;i++)for(int j=0;j<m1;j++)ok[(ll)i*m1+j]=(wide[0][i]&occ[1][j]).none();
  vector<unsigned char> d(M*4,255);deque<pair<int,char>> q;int goals=0;for(int i=0;i<m0;i++)if(off[0][i])for(int j=0;j<m1;j++)if(off[1][j]&&ok[(ll)i*m1+j]){goals++;for(int z=0;z<4;z++){d[((ll)i*m1+j)*4+z]=1;q.push_back({i*m1+j,z});}}
  if(!goals){hist[-2]++;continue;}
  while(q.size()){auto[k,z]=q.front();q.pop_front();int dk=d[(ll)k*4+z];int i=k/m1,j=k%m1;
    auto push=[&](int t){if(ok[t]&&d[(ll)t*4+z]>dk){d[(ll)t*4+z]=dk;q.push_front({t,z});}};
    if(z<2){for(int t:nx[0][z][i])push(t*m1+j);}else for(int t:nx[1][z-2][j])push(i*m1+t);
    for(int y=0;y<4;y++)if(d[(ll)k*4+y]>dk+1){d[(ll)k*4+y]=dk+1;q.push_back({k,y});}}
  int far=0,fb=0;ll F=-1,FB=-1;int comp=0;for(ll k=0;k<M;k++)if(ok[k]){int x=255;for(int z=0;z<4;z++)x=min(x,(int)d[k*4+z]);if(x==255)continue;comp++;if(x>far)far=x,F=k;if(on[0][k/m1]&&on[1][k%m1]&&x>fb)fb=x,FB=k;}
  hist[fb]++;
  if(fb>=want){printf("%d %d N %d %d states %d goals %d stones",fb,far,N[0],N[1],comp,goals);int q=0;for(int e=0;e<ne;e++)if(stone[e]){printf(" %d",e);}printf(" start");for(int v:st[0][FB/m1])printf(" %d",v);printf(" /");for(int v:st[1][FB%m1])printf(" %d",v);puts("");fflush(stdout);}
 }
 fprintf(stderr,"%ld boards %ld explored: ",it,ex);for(auto&h:hist)fprintf(stderr,"%d:%d ",h.first,h.second);fprintf(stderr,"\n");}
