// Floaters on one level sea inside a bottle. Grid W x H, rock cells attached to the frame.
// g++ -O2 -o srch srch.cpp ; ./srch W H neck seconds seed "w h w h ..." ship rocksmax
#include <bits/stdc++.h>
using namespace std;
int W,H,N,nf,ship; int fw[6],fh[6]; 
typedef vector<unsigned char> Rock; // [r*W+c]
mt19937 rng;int IT=12000;
struct Res{int P=-1,rev=0,dec=0,states=0,wrong=0;double score=-1;int start=-1;vector<int> path;};
// state: removed count k (rightmost floaters leave first), h, x's
struct Model{
 const Rock&R; vector<vector<char>> ok; // ok[f][h*W+x]
 Model(const Rock&R):R(R){ok.assign(nf,vector<char>(H*W,0));
  for(int f=0;f<nf;f++)for(int h=0;h+fh[f]<=H;h++)for(int x=0;x+fw[f]<=W;x++){bool g=1;for(int i=0;i<fh[f]&&g;i++)for(int j=0;j<fw[f];j++)if(R[(h+i)*W+x+j]){g=0;break;}ok[f][h*W+x]=g;}}
};
// encode: base: h + H*(x0 + W*(x1+...)) with removed = W (x=W means removed)
int enc(int h,const int*x){int s=0;for(int i=nf-1;i>=0;i--)s=s*(W+1)+x[i];return s*H+h;}
void dec(int s,int&h,int*x){h=s%H;s/=H;for(int i=0;i<nf;i++){x[i]=s%(W+1);s/=W+1;}}
bool removable=true;
template<class F>void nbrs(const Model&M,int s,F f){int h,x[6];dec(s,h,x);
 // water
 for(int d=-1;d<=1;d+=2){for(int g=h+d;g>=0&&g<H;g+=d){bool a=1;for(int i=0;i<nf;i++)if(x[i]<W&&!M.ok[i][g*W+x[i]]){a=0;break;}if(!a)break;f(s+(g-h),d>0?100:101);}}
 for(int i=0;i<nf;i++)if(x[i]<W){int x0=x[i];
  for(int d=-1;d<=1;d+=2)for(int y=x0+d;y>=0&&y+fw[i]<=W;y+=d){if(!M.ok[i][h*W+y])break; if(i>0&&d<0&&x[i-1]<W&&x[i-1]+fw[i-1]>y)break; if(i+1<nf&&d>0&&x[i+1]<W&&y+fw[i]>x[i+1])break; x[i]=y;f(enc(h,x),i);}
  x[i]=x0;
  if(h==N&&fh[i]<=2){ // leave by the neck : reachable right edge
    bool last=1;for(int j=i+1;j<nf;j++)if(x[j]<W)last=0; if(last){bool a=1;for(int y=x0;y+fw[i]<=W;y++)if(!M.ok[i][h*W+y])a=0; if(a){x[i]=W;f(enc(h,x),10+i);x[i]=x0;}}}
 }}
vector<int> dist_; 
Res eval(const Rock&R){Res r;Model M(R);int S=H;for(int i=0;i<nf;i++)S*=(W+1);
 // backward BFS from goal states (ship removed). moves reversible except removal; do forward graph reversed
 static vector<int> comp; 
 // enumerate valid states
 vector<int> dist(S,-1);vector<int> q;
 // goal states: ship removed
 function<void(int,int,int*)> rec;
 // since removal irreversible in the model, treat: backward neighbours of state = water/floaters moves (sym) + un-removal
 int x[6];
 // goal: ship x=W, all right of ship W, others any valid, h==N
 rec=[&](int i,int h,int*x){ if(i==nf){int s=enc(h,x);dist[s]=0;q.push_back(s);return;}
   if(i>=ship){x[i]=W;rec(i+1,h,x);return;}
   int lo=i?x[i-1]+fw[i-1]:0;for(int y=lo;y+fw[i]<=W;y++)if(M.ok[i][h*W+y]){x[i]=y;rec(i+1,h,x);}};
 rec(0,N,x);
 for(size_t k=0;k<q.size();k++){int s=q[k];int d=dist[s];
  auto add=[&](int t){if(dist[t]<0){dist[t]=d+1;q.push_back(t);}};
  int h,y[6];dec(s,h,y);
  if(d>0)nbrs(M,s,[&](int t,int l){if(l<10||l>=100)add(t);});
  // un-remove the leftmost removed
  int j=-1;for(int i=0;i<nf;i++)if(y[i]>=W){j=i;break;}
  if(j>=0&&h==N){bool free=1; if(j>0&&d==0&&j!=ship)free=0;
   for(int z=W-fw[j];z>=0&&free;z--){if(!M.ok[j][h*W+z])break;if(j>0&&y[j-1]+fw[j-1]>z)break;y[j]=z;add(enc(h,y));y[j]=W;}}
 }
 int best=-1;int cnt=0;
 for(int s:q){int h,y[6];dec(s,h,y);bool all=1;for(int i=0;i<nf;i++)if(y[i]>=W)all=0;if(!all)continue;cnt++;if(h==0&&(best<0||dist[s]>dist[best]))best=s;}
 if(best<0)return r; r.start=best;r.P=dist[best];r.states=cnt;
 // follow a shortest path: count decisions & reversals
 int s=best,last=-1,lastmv=-1;int prev=-1;r.path.push_back(s);
 while(dist[s]>0){int t=-1,lab=0;int alt=0;set<int> groups;nbrs(M,s,[&](int u,int l){if(l>=10&&l<100&&l-10<ship)return; if(dist[u]==dist[s]-1&&dist[u]>=0){if(t<0){t=u;lab=l;}} if(l/ (1)!=lastmv) groups.insert(l);});
  if(t<0)break; if(groups.size()>=2)r.dec++; if(lab>=100){if(last>=0&&lab!=last)r.rev++;last=lab;} lastmv=lab>=100?lab:lab; prev=s;s=t;r.path.push_back(s);}
 return r;}
bool attached(const Rock&R){ // every rock cell joined to frame by edges; frame is all sides except neck opening on right at rows N,N+1
 vector<char> v(W*H,0);vector<int> q;auto P=[&](int r,int c){if(R[r*W+c]&&!v[r*W+c]){v[r*W+c]=1;q.push_back(r*W+c);}};
 for(int c=0;c<W;c++){P(0,c);P(H-1,c);}for(int r=0;r<H;r++){P(r,0);if(r<N||r>N+1)P(r,W-1);}
 for(size_t i=0;i<q.size();i++){int r=q[i]/W,c=q[i]%W;if(r)P(r-1,c);if(r<H-1)P(r+1,c);if(c)P(r,c-1);if(c<W-1)P(r,c+1);}
 int n=0;for(auto b:R)n+=b;return n==(int)q.size();}
int main(int a,char**v){W=atoi(v[1]);H=atoi(v[2]);N=atoi(v[3]);double T=atof(v[4]);int seed=atoi(v[5]);{stringstream ss(v[6]);nf=0;while(ss>>fw[nf]>>fh[nf])nf++;}ship=atoi(v[7]);int maxr=atoi(v[8]);int target=a>9?atoi(v[9]):40;
 rng.seed(seed);clock_t t0=clock();double top=-1;int runs=0;
 auto sc=[&](const Rock&R,Res&r){if(r.P<0)return -1e9;int n=0;for(auto b:R)n+=b;int pcs=0;{ // rough edges: count boundary length for simplicity
   for(int i=0;i<H;i++)for(int j=0;j<W;j++){if(j+1<W&&R[i*W+j]!=R[i*W+j+1])pcs++;if(i+1<H&&R[i*W+j]!=R[(i+1)*W+j])pcs++;}}
   double P=min(r.P,target);return P+1.0*min(r.rev,14)+0.7*min(r.dec,14)-0.12*pcs-0.15*n+0.3*log(1.0+r.states);};
 while((clock()-t0)/(double)CLOCKS_PER_SEC<T){runs++;Rock R(W*H,0);do{for(auto&b:R)b=0;int m=rng()%maxr;for(int z=0;z<m;z++){Rock Q=R;Q[rng()%(W*H)]=1;if(attached(Q))R=Q;}}while(0);Res r=eval(R);double s=sc(R,r);int stale=0;double temp=2.0;
  for(int it=0;it<IT&&stale<IT/4;it++){temp=3.0*(1-it/(double)IT)+0.05;Rock Q=R;int k=1+rng()%3;for(int z=0;z<k;z++){int c=rng()%(W*H);Q[c]^=1;}int n=0;for(auto b:Q)n+=b;if(n>maxr||!attached(Q))continue;Res q=eval(Q);double u=sc(Q,q);if(u>=s||exp((u-s)/temp)>(rng()%10000)/10000.0){if(u>s)stale=0;R=Q;r=q;s=u;}else stale++;
   if(s>top){top=s;printf("score %.1f pushes %d reversals %d decisions %d states %d\n",s,r.P,r.rev,r.dec,r.states);for(int i=H-1;i>=0;i--){for(int j=0;j<W;j++)putchar(R[i*W+j]?'#':'.');if(i==N||i==N+1)putchar('>');putchar('\n');}int h,x[6];dec(r.start,h,x);printf("start h%d:",h);for(int i=0;i<nf;i++)printf(" %d",x[i]);puts("");fflush(stdout);}
   if((clock()-t0)/(double)CLOCKS_PER_SEC>T)break;}}
 fprintf(stderr,"runs %d\n",runs);}
