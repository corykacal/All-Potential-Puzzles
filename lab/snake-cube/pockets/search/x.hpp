// exact measures for Pockets boards, side N (4 or 5)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
struct Rng{u64 s;Rng(u64 a=1):s(a*0x9E3779B97F4A7C15ull+1){}u64 n(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}int operator()(int k){return (n()>>20)%k;}};
// pose = shapes on down,up,north,south,east,west ; dirs E N W S
int TIPP[24][4],DN[24],ODD[24],TW[4];array<int,6> PO[24];
void initc(){int t[4][6]={{4,5,2,3,1,0},{2,3,1,0,4,5},{5,4,2,3,0,1},{3,2,0,1,4,5}},sp[6]={0,1,4,5,3,2};
 map<array<int,6>,int> id;vector<array<int,6>> q={{0,1,2,3,4,5}};id[q[0]]=0;ODD[0]=0;
 for(size_t i=0;i<q.size();i++)for(int d=0;d<4;d++){array<int,6>r;for(int k=0;k<6;k++)r[k]=q[i][t[d][k]];if(!id.count(r)){id[r]=q.size();ODD[q.size()]=1-ODD[i];q.push_back(r);}TIPP[i][d]=id[r];}
 for(int i=0;i<24;i++){PO[i]=q[i];DN[i]=q[i][0];}
 TW[0]=0;for(int k=1;k<4;k++){array<int,6>r;for(int j=0;j<6;j++)r[j]=q[TW[k-1]][sp[j]];TW[k]=id[r];}}
template<int S> struct Lab{
 static const int C=S*S,N=32*C*24;
 int to[C][4];vector<unsigned char> dist;vector<int> from,queue;vector<double> ways;int qn;
 vector<unsigned> stamp;unsigned now=0;
 Lab():dist(N),from(N),queue(N),ways(N),stamp(N,0){int dx[4]={1,0,-1,0},dy[4]={0,1,0,-1};for(int y=0;y<S;y++)for(int x=0;x<S;x++)for(int d=0;d<4;d++){int u=x+dx[d],v=y+dy[d];to[y*S+x][d]=(u<0||v<0||u>=S||v>=S)?-1:v*S+u;}}
 // at: -1 bare, 6 post, 0..5 shape ; cell index from the south row
 inline int next(const signed char*at,int mask,int c,int p,int d,int&q,int&m){int k=to[c][d];if(k<0)return -1;int id=at[k];if(id==6)return -1;q=TIPP[p][d];m=mask;if(id>0&&!(mask>>(id-1)&1)){if(DN[q]!=id)return -1;m|=1<<(id-1);}return k;}
 // par over the given start poses; stops early at cap
 int par(const signed char*at,int home,const int*tw,int nt,int cap=255,bool full=false){now++;qn=0;int best=-1;for(int i=0;i<nt;i++){int s=home*24+tw[i];if(stamp[s]!=now){stamp[s]=now;dist[s]=0;from[s]=-1;ways[s]=1;queue[qn++]=s;}}
  for(int i=0;i<qn;i++){int s=queue[i],p=s%24,sp=s/24,c=sp%C,mask=sp/C;if(mask==31){if(best<0){best=dist[s];endS=s;tot=0;}if(dist[s]==best)tot+=ways[s];else if(!full)break;}if(!full&&best>=0)continue;if(dist[s]>=cap)return best<0?999:best;
   for(int d=0;d<4;d++){int q,m;int k=next(at,mask,c,p,d,q,m);if(k<0)continue;int t=(m*C+k)*24+q;if(stamp[t]!=now){stamp[t]=now;dist[t]=dist[s]+1;from[t]=s;ways[t]=0;queue[qn++]=t;}if(dist[t]==dist[s]+1)ways[t]+=ways[s];}}
  return best;}
 int endS;double tot;
 string path(int e){string w;for(int s=e;from[s]>=0;s=from[s]){int a=from[s]/24%C,b=s/24%C;int d=b-a;w+=d==1?'E':d==S?'N':d==-1?'W':'S';}reverse(w.begin(),w.end());return w;}
 // orders from one start pose
 vector<int> cq;vector<unsigned> st2;unsigned n2=0;
 int orders(const signed char*at,int home,int pose){if(st2.empty())st2.assign(C*24,0);int av[32];vector<char> ok(32,0);ok[0]=1;for(int M=0;M<31;M++){av[M]=0;if(!ok[M])continue;n2++;cq.clear();int s=home*24+pose;cq.push_back(s);st2[s]=n2;for(size_t i=0;i<cq.size();i++){int c=cq[i]/24,p=cq[i]%24;for(int d=0;d<4;d++){int q,m;int k=next(at,M,c,p,d,q,m);if(k<0)continue;if(m!=M){av[M]|=m^M;continue;}int t=k*24+q;if(st2[t]!=n2){st2[t]=n2;cq.push_back(t);}}}for(int b=0;b<5;b++)if(av[M]>>b&1)ok[M|1<<b]=1;}
  double c[32];c[31]=1;for(int M=30;M>=0;M--){c[M]=0;if(ok[M])for(int b=0;b<5;b++)if(av[M]>>b&1)c[M]+=c[M|1<<b];}return (int)c[0];}
 // nearest-first player: best and mean cost over ties
 map<int,pair<double,double>> gm;int nearest;
 pair<double,double> greedy(const signed char*at,int s){auto it=gm.find(s);if(it!=gm.end())return it->second;int mask=s/24/C;if(mask==31)return gm[s]={0,0};
  vector<int> q={s%(C*24)};vector<int> ds={0};n2++;if(st2.empty())st2.assign(C*24,0);st2[q[0]]=n2;int lim=999;set<int> got;for(size_t i=0;i<q.size();i++){if(ds[i]>=lim)break;int c=q[i]/24,p=q[i]%24;for(int d=0;d<4;d++){int qq,m;int k=next(at,mask,c,p,d,qq,m);if(k<0)continue;if(m!=mask){lim=ds[i]+1;got.insert((m*C+k)*24+qq);continue;}int t=k*24+qq;if(st2[t]!=n2){st2[t]=n2;q.push_back(t);ds.push_back(ds[i]+1);}}}
  if(got.empty())return gm[s]={1e9,1e9};double a=1e9,b=0;for(int t:got){auto r=greedy(at,t);a=min(a,r.first);b+=r.second;}if(mask==0)nearest=lim;return gm[s]={a+lim,b/got.size()+lim};}
 // exact chance that a random roller (never straight back unless forced) has won after n rolls
 vector<double> luck(const signed char*at,int home,vector<int> marks,double*onward=0){ // start pose uniform over four twists
  // index reachable states
  par(at,home,TW,4,255,true);int n=qn;vector<int> id(N,-1);vector<int> st(queue.begin(),queue.begin()+n);for(int i=0;i<n;i++)id[st[i]]=i;
  vector<array<int,4>> nx(n);double e=0;int live=0;for(int i=0;i<n;i++){int s=st[i],p=s%24,sp=s/24,c=sp%C,mask=sp/C;int z=0;for(int d=0;d<4;d++){int q,m;int k=next(at,mask,c,p,d,q,m);nx[i][d]=k<0?-1:id[(m*C+k)*24+q];z+=k>=0;}if(mask!=31){e+=z-1;live++;}}
  if(onward)*onward=e/live;
  vector<double> A(n*5,0),B(n*5);for(int k=0;k<4;k++)A[id[home*24+TW[k]]*5+4]+=.25;double win=0;vector<double> out;int mx=marks.back();size_t mi=0;
  for(int t=1;t<=mx;t++){fill(B.begin(),B.end(),0);for(int i=0;i<n;i++){if(st[i]/24/C==31)continue;for(int l=0;l<5;l++){double w=A[i*5+l];if(w==0)continue;int back=l<4?(l+2)%4:-1;int z=0;for(int d=0;d<4;d++)if(d!=back&&nx[i][d]>=0)z++;if(!z){B[nx[i][back]*5+back]+=w;continue;}for(int d=0;d<4;d++)if(d!=back&&nx[i][d]>=0){int j=nx[i][d];if(st[j]/24/C==31)win+=w/z;else B[j*5+d]+=w/z;}}}swap(A,B);while(mi<marks.size()&&marks[mi]==t){out.push_back(win);mi++;}}
  return out;}
 struct M{int par,pars[4],twist,ways,reach,orders,ordmin,choices,stretch,leg,first,greedy,touch;double gmean,lk3,lk100,lk300,onward,spread,choice,wrong;string path,picks;};
 string show(const signed char*at){string s;for(int y=S-1;y>=0;y--){for(int x=0;x<S;x++){int k=at[y*S+x];s+=k<0?'.':k==6?'#':char('0'+k);}}return s;}
 int touching(const signed char*at){int t=0;for(int c=0;c<C;c++)if(at[c]>=0&&at[c]<6)for(int d=0;d<2;d++){int k=to[c][d];if(k>=0&&at[k]>=0&&at[k]<6)t++;}return t;}
 double spreadv(const signed char*at){double s=0;for(int a=0;a<C;a++)if(at[a]>=0&&at[a]<6){int b=99;for(int c=0;c<C;c++)if(c!=a&&at[c]>=0&&at[c]<6)b=min(b,abs(a%S-c%S)+abs(a/S-c/S));s+=b;}return s/6;}
 bool full(const signed char*at,M&m,bool lucky=true){int home=-1;for(int c=0;c<C;c++)if(at[c]==0)home=c;m.par=999;for(int k=0;k<4;k++){m.pars[k]=par(at,home,TW+k,1);if(m.pars[k]<0)return false;if(m.pars[k]<m.par){m.par=m.pars[k];m.twist=k;}}
  par(at,home,TW,4);m.ways=(int)tot;par(at,home,TW+m.twist,1);m.path=path(endS);
  m.ordmin=999;for(int k=0;k<4;k++){int o=orders(at,home,TW[k]);m.ordmin=min(m.ordmin,o);if(k==m.twist)m.orders=o;}
  gm.clear();m.greedy=1e6;m.gmean=0;m.first=0;for(int k=0;k<4;k++){auto g=greedy(at,home*24+TW[k]);m.greedy=min(m.greedy,(int)g.first);m.gmean+=g.second/4;m.first=max(m.first,nearest);}
  // route measures
  int s=home*24+TW[m.twist],last=-1,run=0,ln=0;m.choices=0;m.stretch=0;m.leg=0;m.picks="";for(size_t i=0;i<m.path.size();i++){int p=s%24,sp=s/24,c=sp%C,mask=sp/C;int z=0;for(int d=0;d<4;d++)if(last<0||d!=(last+2)%4){int q,mm;if(next(at,mask,c,p,d,q,mm)>=0)z++;}
   if(z>1){m.choices++;run=0;}else m.stretch=max(m.stretch,++run);int d=string("ENWS").find(m.path[i]);int q,mm;int k=next(at,mask,c,p,d,q,mm);ln++;if(mm!=mask){m.leg=max(m.leg,ln);m.picks+=char('0'+DN[q]);m.picks+=":"+to_string(i+1)+" ";ln=0;}s=(mm*C+k)*24+q;last=d;}
  m.choice=double(m.choices)/m.par;m.touch=touching(at);m.spread=spreadv(at);
  if(lucky){vector<int> mk={3*m.par,100,300};sort(mk.begin(),mk.end());auto l=luck(at,home,mk,&m.onward);for(int i=0;i<3;i++){if(mk[i]==3*m.par)m.lk3=l[i];if(mk[i]==100)m.lk100=l[i];if(mk[i]==300)m.lk300=l[i];}m.reach=qn;}
  return true;}
 void line(const signed char*at,M&m){printf("%s par %d [%d %d %d %d] ways %d orders %d/%d choice %.2f stretch %d leg %d first %d greedy %d (%.2f) mean %.1f (%.2f) luck3 %.3f l100 %.3f l300 %.3f onward %.2f touch %d spread %.2f reach %d %s %s\n",show(at).c_str(),m.par,m.pars[0],m.pars[1],m.pars[2],m.pars[3],m.ways,m.orders,m.ordmin,m.choice,m.stretch,m.leg,m.first,m.greedy,double(m.greedy)/m.par,m.gmean,m.gmean/m.par,m.lk3,m.lk100,m.lk300,m.onward,m.touch,m.spread,m.reach,m.path.c_str(),m.picks.c_str());}
};
