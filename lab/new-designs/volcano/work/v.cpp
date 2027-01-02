// Flames on one level of lava. Columns W, levels 0..T, rock in rows 1..T-1 (row 0 is the hall, rows >=T open sky).
// ./v W T secs seed "w h w h w h" maxrock maxisl target
#include <bits/stdc++.h>
using namespace std;
int W,T,nf,fw[5],fh[5];mt19937 rng;typedef vector<unsigned char> Rock;
int enc(int h,const int*x){int s=0;for(int i=nf-1;i>=0;i--)s=s*W+x[i];return s*(T+1)+h;}
void dec(int s,int&h,int*x){h=s%(T+1);s/=(T+1);for(int i=0;i<nf;i++){x[i]=s%W;s/=W;}}
struct Model{vector<vector<char>> ok;Model(const Rock&R){ok.assign(nf,vector<char>((T+1)*W,0));for(int f=0;f<nf;f++)for(int h=0;h<=T;h++)for(int x=0;x+fw[f]<=W;x++){bool g=1;for(int i=0;i<fh[f]&&g;i++)for(int j=0;j<fw[f];j++)if(h+i<T&&R[(h+i)*W+x+j]){g=0;break;}ok[f][h*W+x]=g;}}};
template<class F>void nb(const Model&M,int s,F f){int h,x[5];dec(s,h,x);
 for(int d=-1;d<=1;d+=2)for(int g=h+d;g>=0&&g<=T;g+=d){bool a=1;for(int i=0;i<nf;i++)if(!M.ok[i][g*W+x[i]]){a=0;break;}if(!a)break;f(s+g-h,d>0?100:101);}
 for(int i=0;i<nf;i++){int x0=x[i];for(int d=-1;d<=1;d+=2)for(int y=x0+d;y>=0&&y+fw[i]<=W;y+=d){if(!M.ok[i][h*W+y])break;if(d<0&&i&&x[i-1]+fw[i-1]>y)break;if(d>0&&i+1<nf&&y+fw[i]>x[i+1])break;x[i]=y;f(enc(h,x),i*2+(d>0));}x[i]=x0;}}
struct Res{int P=-1,rev=0,dec=0,states=0,start=-1;vector<int> path,lab;};
Res eval(const Rock&R){Res r;Model M(R);int S=T+1;for(int i=0;i<nf;i++)S*=W;static vector<int> D;D.assign(S,-1);vector<int>q;int x[5];
 function<void(int)> rec=[&](int i){if(i==nf){int s=enc(T,x);D[s]=0;q.push_back(s);return;}int lo=i?x[i-1]+fw[i-1]:0;for(int y=lo;y+fw[i]<=W;y++){x[i]=y;rec(i+1);}};rec(0);
 int best=-1;for(size_t k=0;k<q.size();k++){int s=q[k],d=D[s];if(best<0&&s%(T+1)==0)best=s;nb(M,s,[&](int t,int){if(D[t]<0){D[t]=d+1;q.push_back(t);}});}
 r.states=q.size();if(best<0)return r;r.P=D[best];r.start=best;int s=best,last=-1,lm=-1;r.path.push_back(s);
 while(D[s]>0){int t=-1,lab=0;set<int>g;nb(M,s,[&](int u,int l){if(D[u]==D[s]-1&&t<0){t=u;lab=l;}if(l>=100?(lm<100):(lm>=100||l/2!=lm/2))g.insert(l);});if(g.size()>=2)r.dec++;if(lab>=100){if(last>=0&&last!=lab)r.rev++;last=lab;}lm=lab;s=t;r.path.push_back(s);r.lab.push_back(lab);}return r;}
int islands(const Rock&R,int&pcs){vector<char>v(W*T,0);int isl=0;pcs=0;for(int i=0;i<W*T;i++)if(R[i]&&!v[i]){bool att=0;vector<int>q{i};v[i]=1;for(size_t k=0;k<q.size();k++){int r=q[k]/W,c=q[k]%W;if(c==0||c==W-1)att=1;auto P=[&](int a,int b){if(a<1||a>=T||b<0||b>=W)return;if(R[a*W+b]&&!v[a*W+b]){v[a*W+b]=1;q.push_back(a*W+b);}};P(r-1,c);P(r+1,c);P(r,c-1);P(r,c+1);}pcs++;if(!att)isl++;}return isl;}
void show(const Rock&R,const Res&r){for(int i=T-1;i>=0;i--){for(int j=0;j<W;j++)putchar(R[i*W+j]?'#':'.');putchar('\n');}int h,x[5];dec(r.start,h,x);printf("start:");for(int i=0;i<nf;i++)printf(" %d",x[i]);puts("");}
int main(int a,char**v){W=atoi(v[1]);T=atoi(v[2]);double secs=atof(v[3]);rng.seed(atoi(v[4]));{stringstream ss(v[5]);nf=0;while(ss>>fw[nf]>>fh[nf])nf++;}int maxr=atoi(v[6]),maxi=atoi(v[7]),target=atoi(v[8]);int IT=15000;
 clock_t t0=clock();auto el=[&]{return (clock()-t0)/(double)CLOCKS_PER_SEC;};double top=-1e9;Rock BR;Res Br;int runs=0;
 auto sc=[&](const Rock&R,const Res&r,int pcs,int isl){if(r.P<0)return -1e9;int n=0,e=0;for(auto b:R)n+=b;for(int i=1;i<T;i++)for(int j=0;j<W;j++){if(j+1<W&&R[i*W+j]!=R[i*W+j+1])e++;if(i+1<T&&R[i*W+j]!=R[(i+1)*W+j])e++;}
  return min(r.P,target)+2.5*min(r.rev,12)+0.5*min(r.dec,16)-0.08*e-0.1*n-0.3*pcs-0.5*isl+0.3*log(1.0+r.states);};
 while(el()<secs){runs++;Rock R(W*T,0);int m=rng()%maxr;for(int z=0;z<m;z++){Rock Q=R;Q[W+rng()%(W*(T-1))]=1;int p;if(islands(Q,p)<=maxi)R=Q;}int p;int is=islands(R,p);Res r=eval(R);double s=sc(R,r,p,is);
  for(int it=0;it<IT;it++){if(el()>secs)break;double t=3.0*(1-it/(double)IT)+0.05;Rock Q=R;int k=1+rng()%3;for(int z=0;z<k;z++)Q[W+rng()%(W*(T-1))]^=1;int n=0;for(auto b:Q)n+=b;if(n>maxr)continue;int p2,i2=islands(Q,p2);if(i2>maxi)continue;Res q=eval(Q);double u=sc(Q,q,p2,i2);if(u>=s||exp((u-s)/t)>(rng()%10000)/10000.0){R=Q;r=q;s=u;}if(s>top){top=s;BR=R;Br=r;}}}
 int pc,is=islands(BR,pc);printf("runs %d score %.1f pushes %d reversals %d decisions %d states %d pieces %d islands %d\n",runs,top,Br.P,Br.rev,Br.dec,Br.states,pc,is);show(BR,Br);}
