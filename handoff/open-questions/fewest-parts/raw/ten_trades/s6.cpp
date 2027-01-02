// anneal (simple twofold triple system, t disjoint Pasch trades) for the number of distinct nonorientable ranks
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; mt19937_64 rng;
int n,t,K,mode; int id[20][20][20]; vector<array<int,3>> F;
typedef array<int,4> Q; struct P{Q a,b;};
struct S{ vector<char> in; int p[20][20][2]; }; // third points
int rnd(int k){return rng()%k;}
void build(S&s){ memset(s.p,-1,sizeof s.p); for(size_t f=0;f<F.size();f++)if(s.in[f]){auto&q=F[f];for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){int k=3-i-j;int*r=s.p[q[i]][q[j]];if(r[0]<0)r[0]=q[k];else r[1]=q[k];}}}
bool hill(S&s){ s.in.assign(F.size(),0); int need[20][20];for(int i=0;i<n;i++)for(int j=0;j<n;j++)need[i][j]=2*(i!=j); int cnt=0,T=n*(n-1)/3;
 for(long it=0;it<2000000&&cnt<T;it++){int x=rnd(n);vector<int>c;for(int y=0;y<n;y++)for(int k=0;k<need[x][y];k++)c.push_back(y);if(c.size()<2)continue;int y=c[rnd(c.size())],z=c[rnd(c.size())];if(y==z)continue;int f=id[x][y][z];if(s.in[f])continue;
  if(need[y][z]==0){vector<int>o;for(int w=0;w<n;w++)if(w!=y&&w!=z&&s.in[id[y][z][w]])o.push_back(w);int w=o[rnd(o.size())];s.in[id[y][z][w]]=0;cnt--;need[y][z]++;need[z][y]++;need[y][w]++;need[w][y]++;need[z][w]++;need[w][z]++;}
  s.in[f]=1;cnt++;for(auto pr:{pair<int,int>{x,y},{x,z},{y,z}}){need[pr.first][pr.second]--;need[pr.second][pr.first]--;}}
 return cnt==T;}
void pasches(const S&s,vector<P>&o){o.clear();
 for(int a=0;a<n;a++){ vector<array<int,2>>l;for(int b=0;b<n;b++)if(b!=a)for(int k=0;k<2;k++){int c=s.p[a][b][k];if(c>b)l.push_back({b,c});}
  for(size_t i=0;i<l.size();i++)for(size_t j=i+1;j<l.size();j++)for(int w=0;w<2;w++){int b=l[i][0],c=l[i][1],B=l[j][w],C=l[j][1-w];if(b==B||b==C||c==B||c==C)continue;
   for(int k=0;k<2;k++){int A=s.p[b][C][k];if(A<=a||A==c||A==B)continue;if(s.p[B][c][0]!=A&&s.p[B][c][1]!=A)continue; // A>a: each found once
    P q;q.a={id[a][b][c],id[a][B][C],id[A][b][C],id[A][B][c]};q.b={id[A][B][C],id[A][b][c],id[a][B][c],id[a][b][C]};bool ok=1;for(int f:q.b)ok&=!s.in[f];if(ok)o.push_back(q);}}}}
int rankof(const S&s){ // 0 if orientable/disconnected
 int extra=0;for(int v=0;v<n;v++){u seen=1u<<v;int c=0;for(int a=0;a<n;a++)if(!(seen>>a&1)){c++;int x=a;while(1){seen|=1u<<x;int y=s.p[v][x][0];if(seen>>y&1)y=s.p[v][x][1];if(seen>>y&1)break;x=y;}}extra+=c-1;}
 // orientation propagation
 static int sg[2000];vector<int>st;int T=n*(n-1)/3;for(size_t f=0;f<F.size();f++)sg[f]=0;int f0=0;while(!s.in[f0])f0++;sg[f0]=1;st={f0};int c=0;bool no=0;
 while(st.size()){int f=st.back();st.pop_back();c++;auto&q=F[f];for(int i=0;i<3;i++){int x=q[i],y=q[(i+1)%3],z=q[(i+2)%3];int w=s.p[x][y][0];if(w==z)w=s.p[x][y][1];int g=id[x][y][w];int e1=(x<y)?1:-1; auto&r=F[g];int e2=0;for(int j=0;j<3;j++){int a=r[j],b=r[(j+1)%3];if(a==min(x,y)&&b==max(x,y))e2=1;if(b==min(x,y)&&a==max(x,y))e2=-1;}
  int m=-sg[f]*e1*e2;if(!sg[g]){sg[g]=m;st.push_back(g);}else if(sg[g]!=m)no=1;}}
 if(c<T||!no)return 0;return K-extra;}
void app(S&s,const P&q,bool fwd){for(int f:fwd?q.a:q.b)s.in[f]=0;for(int f:fwd?q.b:q.a)s.in[f]=1;}
bool disj(const P&x,const P&y){for(int f:x.a)for(int g:y.a)if(f==g)return 0;for(int f:x.b)for(int g:y.b)if(f==g)return 0;return 1;}
int main(int c,char**v){n=atoi(v[1]);t=atoi(v[2]);rng.seed(atoi(v[3]));double secs=atof(v[4]);K=2+n*(n-1)/6-n;mode=c>5?atoi(v[5]):0;
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int d=b+1;d<n;d++){int f=F.size();F.push_back({a,b,d});id[a][b][d]=id[a][d][b]=id[b][a][d]=id[b][d][a]=id[d][a][b]=id[d][b][a]=f;}
 int goal=mode==2?6:mode==1||mode==3?0:min(K,1<<t);double top=-1e9;auto t0=chrono::steady_clock::now();long ev=0;
 auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};

 auto full=[&](S s,const vector<P>&q,vector<int>*r=0){set<int>h;if(r)r->clear();bool all=1;for(int m=0;m<1<<t;m++){S z=s;for(int i=0;i<t;i++)if(m>>i&1)app(z,q[i],1);build(z);int k=rankof(z);if(k)h.insert(k);else all=0;if(r)r->push_back(k);}return all?(int)h.size():0;};
 vector<vector<int>>W;if(mode==1){vector<int>w(t,1);while(1){int sum=0;set<int>z;for(int x:w)sum+=x;if(sum==K-1){for(int m=0;m<1<<t;m++){int p=0;for(int i=0;i<t;i++)if(m>>i&1)p+=w[i];z.insert(p);}{auto ww=w;sort(ww.begin(),ww.end());string q;for(int x:ww)q+=char(48+x);if((int)z.size()==K&&(!getenv("WT")||q==getenv("WT")))W.push_back(w);}}int i=0;while(i<t&&++w[i]>6)w[i++]=1;if(i==t)break;}fprintf(stderr,"targets %zu\n",W.size());}
 auto score=[&](const S&s0,const vector<P>&q){static int p[20][20][2];memcpy(p,s0.p,sizeof p);static int cy[20];static int rs[256];int ex=0;
  auto cyc=[&](int v){u seen=1u<<v;int c=0;for(int a=0;a<n;a++)if(!(seen>>a&1)){c++;int x=a;while(1){seen|=1u<<x;int y=p[v][x][0];if(seen>>y&1)y=p[v][x][1];if(seen>>y&1)break;x=y;}}return c-1;};
  for(int v=0;v<n;v++)ex+=cy[v]=cyc(v);rs[0]=K-ex;int cur=0;
  for(int g=1;g<1<<t;g++){int i=__builtin_ctz(g);const Q&A=(cur>>i&1)?q[i].b:q[i].a,&B=(cur>>i&1)?q[i].a:q[i].b;cur^=1<<i;
   // each covered pair xy: old third z -> new third w
   static int nw[20][20];u vs=0;for(int f:B)for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){nw[F[f][i]][F[f][j]]=F[f][3-i-j];vs|=1u<<F[f][i];}
   for(int f:A)for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){int x=F[f][i],y=F[f][j],z=F[f][3-i-j];int*r=p[x][y];r[r[0]==z?0:1]=nw[x][y];}
   for(int v=0;v<n;v++)if(vs>>v&1){ex-=cy[v];ex+=cy[v]=cyc(v);}rs[cur]=K-ex;}
  ev++;
  if(mode==1){double bb=1e9;for(auto&w:W){double e=0;for(int m=0;m<1<<t;m++){int p=1;for(int i=0;i<t;i++)if(m>>i&1)p+=w[i];e+=min(4,abs(p-rs[m]));}bb=min(bb,e);}return -bb;}
  if(mode==3){int N=1<<t;int z[256];memcpy(z,rs,N*4);sort(z,z+N);int inf=1e6;int d[300];for(int k=0;k<=K;k++)d[k]=inf;d[0]=0; // monotone surjection onto 1..K of least cost
   for(int i=0;i<N;i++){for(int k=min(K,i+1);k>=1;k--){int b=min(k>1||i==0?d[k-1]:inf,i?d[k]:inf);d[k]=b>=inf?inf:b+abs(z[i]-k);}d[0]=inf;}
   return -double(d[K]);}
  if(mode==2)return double(abs(rs[0]-rs[1]));
  unsigned long long h=0;int pen=0;for(int m=0;m<1<<t;m++)if(rs[m]>0)h|=1ull<<rs[m];return double(__builtin_popcountll(h));};
 while(el()<secs){S s;if(!hill(s))continue;build(s);vector<P>all,cur;pasches(s,all);auto pick=[&](vector<P>&q,int i){for(int tr=0;tr<50&&all.size();tr++){P x=all[rnd(all.size())];bool ok=1;for(int j=0;j<(int)q.size();j++)if(j!=i)ok&=disj(x,q[j]);if(ok){if(i<(int)q.size())q[i]=x;else q.push_back(x);return true;}}return false;};
  bool ok=1;while((int)cur.size()<t&&ok)ok=pick(cur,cur.size());if(!ok)continue;double sc=score(s,cur);double Te;int N=c>6?atoi(v[6]):60000;double T1=c>7?atof(v[7]):.82,T2=c>8?atof(v[8]):.12;
  for(int it=0;it<N&&el()<secs;it++){Te=T1*pow(T2/T1,it/(double)N);S ns=s;auto nc=cur;int mv=rnd(20);if(!mv){int i=rnd(t);app(ns,nc[i],1);swap(nc[i].a,nc[i].b);build(ns);}else if(mv<11){if(!pick(nc,rnd(t)))continue;}else{if(all.empty())break;P x=all[rnd(all.size())];bool g=1;for(auto&q:cur)g&=disj(x,q);if(!g)continue; for(auto&q:cur)for(int f:x.b)for(int h:q.b)g&=f!=h;if(!g)continue;app(ns,x,1);build(ns);}
   double e=score(ns,nc);if(e>=sc||exp((e-sc)/Te)*4294967296.0>(double)(rng()>>32)){bool ch=ns.in!=s.in;s=ns;cur=nc;sc=e;if(ch)pasches(s,all);
    if(sc>top){top=sc;fprintf(stderr,"best %.1f/%d t=%.1f ev=%ld\n",top,goal,el(),ev);}if(sc==goal){vector<int>r;int fu=full(s,cur,&r);if(mode!=2&&fu<min(K,1<<t))continue;auto pr=[&](int f){printf(" %x%x%x",F[f][0],F[f][1],F[f][2]);};auto co=s.in;for(auto&q:cur)for(int f:q.a)co[f]=0;printf("n %d ranks",n);for(int k:r)printf(" %d",k);printf("\ncore");for(size_t f=0;f<F.size();f++)if(co[f])pr(f);puts("");for(auto&q:cur){printf("A");for(int f:q.a)pr(f);printf(" B");for(int f:q.b)pr(f);puts("");}return 0;}}}
 }
 printf("fail best %.1f/%d ev=%ld\n",top,goal,ev);}
