// ten_trades_b: twelve labels, four disjoint Pasch trades; moves = alternating trails between two links
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef unsigned long long ull;
static ull S0=1; inline ull rng(){S0^=S0<<13;S0^=S0>>7;S0^=S0<<17;return S0*0x2545F4914F6CDD1DULL;} inline int rnd(int k){return (rng()>>33)%k;}
int n=12,T=4,KK; 
typedef array<int,3> Tr; struct P{array<Tr,4> a,b; int x[6];};
struct S{ signed char p[16][16][2]; bool in[16][16][16]; };
inline void setp(S&s,int x,int y,int z,bool v){s.in[x][y][z]=s.in[x][z][y]=s.in[y][x][z]=s.in[y][z][x]=s.in[z][x][y]=s.in[z][y][x]=v;}
inline void rem1(S&s,int x,int y,int z){auto*r=s.p[x][y];if(r[0]==z){r[0]=r[1];}r[1]=-1;}
inline void add1(S&s,int x,int y,int z){auto*r=s.p[x][y];if(r[0]<0)r[0]=z;else r[1]=z;}
void rem(S&s,int x,int y,int z){setp(s,x,y,z,0);rem1(s,x,y,z);rem1(s,y,x,z);rem1(s,x,z,y);rem1(s,z,x,y);rem1(s,y,z,x);rem1(s,z,y,x);}
void add(S&s,int x,int y,int z){setp(s,x,y,z,1);add1(s,x,y,z);add1(s,y,x,z);add1(s,x,z,y);add1(s,z,x,y);add1(s,y,z,x);add1(s,z,y,x);}
bool hill(S&s){ memset(&s,0,sizeof s);memset(s.p,-1,sizeof s.p); int need[16][16];for(int i=0;i<n;i++)for(int j=0;j<n;j++)need[i][j]=2*(i!=j);int cnt=0,TT=n*(n-1)/3;
 for(long it=0;it<300000&&cnt<TT;it++){int x=rnd(n);int c[64],m=0;for(int y=0;y<n;y++)for(int k=0;k<need[x][y];k++)c[m++]=y;if(m<2)continue;int y=c[rnd(m)],z=c[rnd(m)];if(y==z||s.in[x][y][z])continue;
  if(!need[y][z]){int w=s.p[y][z][rnd(2)];rem(s,y,z,w);cnt--;need[y][z]++;need[z][y]++;need[y][w]++;need[w][y]++;need[z][w]++;need[w][z]++;}
  add(s,x,y,z);cnt++;need[x][y]--;need[y][x]--;need[x][z]--;need[z][x]--;need[y][z]--;need[z][y]--;}
 return cnt==TT;}
inline int cyc(const signed char p[16][2],int v){u seen=1u<<v;int c=0;for(int a=0;a<n;a++)if(!(seen>>a&1)){c++;int pr=-1,x=a;do{seen|=1u<<x;int y=p[x][0]==pr?p[x][1]:p[x][0];pr=x;x=y;}while(x!=a);}return c-1;}
// two-cycles never occur since triples are distinct, so the walk above is sound
typedef array<P,6> TR;
void findP(const S&s,vector<P>&o,const TR&t,int k){o.clear();for(int a=0;a<n;a++){int l[64][2],m=0;for(int b=0;b<n;b++)if(b!=a)for(int q=0;q<2;q++){int c=s.p[a][b][q];if(c>b){l[m][0]=b;l[m++][1]=c;}}
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int w=0;w<2;w++){int b=l[i][0],c=l[i][1],B=l[j][w],C=l[j][1-w];if(b==B||b==C||c==B||c==C)continue;for(int q=0;q<2;q++){int A=s.p[b][C][q];if(A<=a||A==c||A==B)continue;if(!s.in[B][c][A])continue;if(s.in[A][B][C]||s.in[A][b][c]||s.in[a][B][c]||s.in[a][b][C])continue;
   P x;x.a={Tr{a,b,c},Tr{a,B,C},Tr{A,b,C},Tr{A,B,c}};x.b={Tr{a,b,C},Tr{a,B,c},Tr{A,b,c},Tr{A,B,C}};int z[6]={a,A,b,B,c,C};copy(z,z+6,x.x);o.push_back(x);}}}}
inline Tr so(Tr t){if(t[0]>t[1])swap(t[0],t[1]);if(t[1]>t[2])swap(t[1],t[2]);if(t[0]>t[1])swap(t[0],t[1]);return t;}
inline int code(const Tr&t){Tr q=so(t);return q[0]<<8|q[1]<<4|q[2];}
bool disj(const P&x,const P&y){for(auto&f:x.a)for(auto&g:y.a)if(code(f)==code(g))return 0;for(auto&f:x.b)for(auto&g:y.b)if(code(f)==code(g))return 0;return 1;}
// other trades touching v at link level: replace in nb
inline void sw(signed char p[16][2],int b,int c,int B,int C){ // edges bc,BC -> bC,Bc
 auto r=[&](int x,int o,int w){if(p[x][0]==o)p[x][0]=w;else p[x][1]=w;};r(b,c,C);r(c,b,B);r(B,C,c);r(C,B,b);}
int ranks(const S&s,const TR&t,int*rs,int ex[16][64]){int M=1<<T;for(int m=0;m<M;m++)rs[m]=KK;
 for(int v=0;v<n;v++){signed char p[16][2];memcpy(p,s.p[v],sizeof p);int id[6],k=0,e[6][4];for(int i=0;i<T;i++){const int*x=t[i].x;int j=-1;for(int q=0;q<6;q++)if(x[q]==v)j=q;if(j<0)continue;int a=x[0],A=x[1],b=x[2],B=x[3],c=x[4],C=x[5];
   // triangles abc aBC AbC ABc
   int w[4];switch(j){case 0:w[0]=b;w[1]=c;w[2]=B;w[3]=C;break;case 1:w[0]=b;w[1]=C;w[2]=B;w[3]=c;break;case 2:w[0]=a;w[1]=c;w[2]=A;w[3]=C;break;case 3:w[0]=a;w[1]=C;w[2]=A;w[3]=c;break;case 4:w[0]=a;w[1]=b;w[2]=A;w[3]=B;break;default:w[0]=a;w[1]=B;w[2]=A;w[3]=b;}
   copy(w,w+4,e[k]);id[k++]=i;}
  int val[64];val[0]=cyc(p,v);int cur=0;for(int g=1;g<1<<k;g++){int i=__builtin_ctz(g);if(cur>>i&1)sw(p,e[i][0],e[i][3],e[i][2],e[i][1]);else sw(p,e[i][0],e[i][1],e[i][2],e[i][3]);cur^=1<<i;val[cur]=cyc(p,v);}
  for(int m=0;m<M;m++){int q=0;for(int j=0;j<k;j++)q|=(m>>id[j]&1)<<j;rs[m]-=val[q];if(ex)ex[v][m]=val[q];}}
 return 0;}
void flip(S&s,const P&x,bool f){for(auto&t:f?x.a:x.b)rem(s,t[0],t[1],t[2]);for(auto&t:f?x.b:x.a)add(s,t[0],t[1],t[2]);}
// 1 if connected and nonorientable
bool good(const S&s){static int sg[16][16][16];memset(sg,0,sizeof sg);vector<Tr>st;int x0=s.p[0][1][0];Tr f=so({0,1,x0});auto SG=[&](Tr t)->int&{t=so(t);return sg[t[0]][t[1]][t[2]];};SG(f)=1;st={f};int c=0;bool no=0;
 while(st.size()){Tr f=st.back();st.pop_back();c++;int o=SG(f);for(int i=0;i<3;i++){int x=f[i],y=f[(i+1)%3],z=f[(i+2)%3];int w=s.p[x][y][0]==z?s.p[x][y][1]:s.p[x][y][0];Tr g=so({x,y,w});int e2=0;for(int j=0;j<3;j++){if(g[j]==x&&g[(j+1)%3]==y)e2=1;if(g[j]==y&&g[(j+1)%3]==x)e2=-1;}int m=-o*e2;int&q=SG(g);if(!q){q=m;st.push_back(g);}else if(q!=m)no=1;}}
 return c==n*(n-1)/3&&no;}
int fullcheck(const S&s,const TR&t,int*rs){ranks(s,t,rs,0);u h=0;bool all=1;for(int m=0;m<1<<T;m++){S z=s;for(int i=0;i<T;i++)if(m>>i&1)flip(z,t[i],1);if(good(z))h|=1u<<rs[m];else{all=0;rs[m]=-rs[m];}}return all?__builtin_popcount(h):-__builtin_popcount(h);}
int mode=0;
double energy(const int*rs){u h=0;int M=1<<T;int lo=99,hi=-99;for(int m=0;m<M;m++){if(rs[m]>=1)h|=1u<<rs[m];lo=min(lo,rs[m]);hi=max(hi,rs[m]);}
 double e=0;if(lo<1)e+=1-lo;int i=0;for(int k=1;k<=KK;k++){if(h>>k&1)continue;int d=99;for(int j=1;j<=KK;j++)if(h>>j&1)d=min(d,abs(j-k));e+=mode==0?1+0.35*(d-1):mode==1?d:1;}return e;}
void out(const S&s,const TR&t,const int*rs){S z=s;auto pr=[&](const Tr&q0){Tr q=so(q0);printf(" %x%x%x",q[0],q[1],q[2]);};for(int i=0;i<T;i++)for(auto&f:t[i].a)rem(z,f[0],f[1],f[2]);printf("ranks");for(int m=0;m<1<<T;m++)printf(" %d",rs[m]);printf("\ncore");for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)if(z.in[a][b][c])pr({a,b,c});puts("");for(int i=0;i<T;i++){printf("A");for(auto&f:t[i].a)pr(f);printf(" B");for(auto&f:t[i].b)pr(f);puts("");}fflush(stdout);}
// alternating trail trade between links of x and y; returns false if it dies
bool trail(const S&s,vector<Tr>&R,vector<Tr>&A,int mx){R.clear();A.clear();int x=rnd(n),y=rnd(n);if(x==y)return 0;int c=rnd(n);if(c==x||c==y)return 0;int st=c;int X=x,Y=y;
 // from c walk link X edge cd (triangle Xcd) -> Ycd, then link Y edge
 set<int>used;for(int k=0;k<mx;k++){int d=s.p[X][c][rnd(2)];if(d==Y)return 0;if(s.in[Y][c][d]){return 0;}int cd=code({X,c,d});if(!used.insert(cd).second)return 0;R.push_back({X,c,d});A.push_back({Y,c,d});c=d;swap(X,Y);if(c==st&&(k&1)&&k>=3)return 1;}
 return 0;}
int main(int c,char**v){S0=atoll(v[1])*0x9E3779B97F4A7C15ULL+77;double secs=atof(v[2]);n=atoi(v[3]);T=atoi(v[4]);mode=atoi(v[5]);long N=atol(v[6]);double T1=atof(v[7]),T2=atof(v[8]);KK=2+n*(n-1)/6-n;for(int i=0;i<50;i++)rng();
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};long ev=0;int goal=min(KK,1<<T);int best=-1;map<int,int>hist;
 while(el()<secs){S s;if(!hill(s))continue;vector<P>al;TR t;auto pick=[&](TR&t,int i,int k){for(int tr=0;tr<60&&al.size();tr++){const P&x=al[rnd(al.size())];bool ok=1;for(int j=0;j<k&&ok;j++)if(j!=i)ok=disj(x,t[j]);if(ok){t[i]=x;return true;}}return false;};
  bool ok=0;for(int tr=0;tr<200&&!ok;tr++){findP(s,al,t,0);ok=1;for(int i=0;i<T&&ok;i++)ok=pick(t,i,i);if(!ok)hill(s);}if(!ok)continue;
  int rs[64];ranks(s,t,rs,0);double E=energy(rs);int rb=0;bool dirty=0;vector<Tr>R,A;
  for(long it=0;it<N;it++){if((it&1023)==0&&el()>secs)break;double Te=T1*pow(T2/T1,it/(double)N);int mv=rnd(16);S ns;TR nt;const S*ps=&s;const TR*pt=&t;bool ch=0;
   if(mv==0){int i=rnd(T);ns=s;nt=t;flip(ns,t[i],1);P&x=nt[i];swap(x.a,x.b);swap(x.x[4],x.x[5]);s=ns;t=nt;dirty=1;continue;} // neutral
   else if(mv<4){if(dirty){findP(s,al,t,0);dirty=0;}nt=t;if(!pick(nt,rnd(T),T))continue;pt=&nt;}
   else {if(!trail(s,R,A,rnd(3)?4:(rnd(2)?6:12)))continue;bool g=1;for(int i=0;i<T&&g;i++){for(auto&f:t[i].a){int q=code(f);for(auto&r:R)if(code(r)==q)g=0;}for(auto&f:t[i].b){int q=code(f);for(auto&r:A)if(code(r)==q)g=0;}}if(!g)continue;
     {set<int>z;for(auto&a:A)g&=z.insert(code(a)).second;}if(!g)continue;ns=s;for(auto&r:R)rem(ns,r[0],r[1],r[2]);for(auto&a:A)add(ns,a[0],a[1],a[2]);ps=&ns;ch=1;}
   int r2[64];ranks(*ps,*pt,r2,0);ev++;double e=energy(r2);if(e<=E||exp((E-e)/Te)*4294967296.0>(double)(rng()>>32)){E=e;if(ps==&ns){s=ns;dirty=1;}if(pt==&nt)t=nt;
     u h=0;for(int m=0;m<1<<T;m++)if(r2[m]>0)h|=1u<<r2[m];int q=__builtin_popcount(h);if(q>rb)rb=q;if(q>best||q==goal){int f=fullcheck(s,t,rs);if(f>=q){if(q>best){best=q;fprintf(stderr,"best %d t=%.1f ev=%ld it=%ld\n",q,el(),ev,it);out(s,t,rs);}if(q==goal)return 0;}}}}
  hist[rb]++;}
 fprintf(stderr,"end best %d ev=%ld evals/s=%.0f;",best,ev,ev/el());for(auto&x:hist)fprintf(stderr," %d:%d",x.first,x.second);fprintf(stderr,"\n");}
