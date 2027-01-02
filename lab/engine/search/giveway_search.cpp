// Give Way. Solves boards, or searches for new ones. Run: giveway_search eval data/giveway_small.txt data/giveway_showpiece.txt
// GIVE WAY with two knobs that must trade rings. Floor frame: each push moves one knob, or the block with each knob either riding along or staying put.
// args: eval <board files...>   or   search N M secs seed minbars-penalty out
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <random>
#include <chrono>
#include <cmath>
#include <string>
#include <algorithm>
using namespace std;
struct Bd{int N,M,A,B;vector<char>sE,sS,bE,bS;};// streets east/south per lid node; bars east/south per floor cell
static const int DX[4]={1,-1,0,0},DY[4]={0,0,1,-1};
struct Ev{const Bd&b;int N,M,Q,K;vector<char>st,ba;Ev(const Bd&b_):b(b_),N(b_.N),M(b_.M),Q(b_.N+b_.M),K(b_.N*b_.N),st(K*4,0),ba(Q*Q*4,0){
  for(int y=0;y<N;y++)for(int x=0;x<N;x++){int n=y*N+x;if(x<N-1&&b.sE[n]){st[n*4]=1;st[(n+1)*4+1]=1;}if(y<N-1&&b.sS[n]){st[n*4+2]=1;st[(n+N)*4+3]=1;}}
  for(int y=0;y<Q;y++)for(int x=0;x<Q;x++){int n=y*Q+x;for(int d=0;d<4;d++){int X=x+DX[d],Y=y+DY[d];if(X<0||Y<0||X>=Q||Y>=Q)ba[n*4+d]=1;}if(x<Q-1&&b.bE[n]){ba[n*4]=1;ba[(n+1)*4+1]=1;}if(y<Q-1&&b.bS[n]){ba[n*4+2]=1;ba[(n+Q)*4+3]=1;}}}
 // lid shift index u,v in 0..M: floor cell of lid node (x,y) is (x+u,y+v)
 int S()const{return K*(K+1)*(M+1)*(M+1);} int id(int p1,int p2,int u,int v)const{return ((v*(M+1)+u)*(K+1)+p2)*K+p1;} // p2==K means no second knob
 int nd(int x,int y)const{return y*N+x;}
 template<class F>void nb(int s,F f)const{int p1=s%K,r=s/K,p2=r%(K+1),o=r/(K+1),u=o%(M+1),v=o/(M+1);bool two=p2<K;int P[2]={p1,p2};int q[2];for(int i=0;i<(two?2:1);i++)q[i]=(P[i]/N+v)*Q+P[i]%N+u;int kn=two?2:1;
  for(int d=0;d<4;d++){int dn=DY[d]*N+DX[d],dq=DY[d]*Q+DX[d];
   for(int i=0;i<kn;i++)if(st[P[i]*4+d]&&!ba[q[i]*4+d]){int t=P[i]+dn;if(two&&t==P[1-i])continue;f(i?id(P[0],t,u,v):id(t,two?P[1]:K,u,v),i);}
   int U=u+DX[d],V=v+DY[d];if(U<0||V<0||U>M||V>M)continue;
   for(int c=0;c<(two?4:2);c++){int np[2]={p1,p2},nq[2];bool ok=true;for(int i=0;i<kn&&ok;i++){bool stay=c>>i&1;if(stay){if(!st[P[i]*4+(d^1)])ok=false;else{np[i]=P[i]-dn;nq[i]=q[i];}}else{if(ba[q[i]*4+d])ok=false;else nq[i]=q[i]+dq;}}if(!ok||(two&&nq[0]==nq[1]))continue;f(id(np[0],two?np[1]:K,U,V),2+c);}}}
};
static vector<int>Dv,q_;
int dist(const Ev&e,const vector<int>&src,int g1,int g2,int*reach=nullptr,vector<int>*path=nullptr){int S=e.S();Dv.assign(S,-1);q_.clear();static vector<int>par;if(path)par.assign(S,-1);for(int s:src){Dv[s]=0;q_.push_back(s);}int best=-1,bs=-1;for(size_t z=0;z<q_.size();z++){int s=q_[z],p1=s%e.K,p2=(s/e.K)%(e.K+1);if(p1==g1&&p2==g2&&best<0){best=Dv[s];bs=s;if(!reach)break;}e.nb(s,[&](int t,int){if(Dv[t]<0){Dv[t]=Dv[s]+1;if(path)par[t]=s;q_.push_back(t);}});}if(reach)*reach=q_.size();if(path&&bs>=0){for(int s=bs;s>=0;s=par[s])path->push_back(s);reverse(path->begin(),path->end());}return best;}
int one(const Ev&e){int M=e.M;vector<int>s;for(int v=0;v<=M;v++)for(int u=0;u<=M;u++)s.push_back(e.id(e.b.A,e.K,u,v));return dist(e,s,e.b.B,e.K);}
int two(const Ev&e,int*r=nullptr){int M=e.M;vector<int>s;for(int v=0;v<=M;v++)for(int u=0;u<=M;u++)s.push_back(e.id(e.b.A,e.b.B,u,v));return dist(e,s,e.b.B,e.b.A,r);}
double explorer(const Ev&e,bool tw,int runs,mt19937&g){double tot=0;for(int r=0;r<runs;r++){int s=e.id(e.b.A,tw?e.b.B:e.K,g()%(e.M+1),g()%(e.M+1));vector<int>mem{s};long n=0;while(n<200000){int p1=s%e.K,p2=(s/e.K)%(e.K+1);if(p1==e.b.B&&p2==(tw?e.b.A:e.K))break;int o[40],f[40],no=0,nf=0;e.nb(s,[&](int t,int){o[no++]=t;if(find(mem.begin(),mem.end(),t)==mem.end())f[nf++]=t;});if(!no)break;s=nf?f[g()%nf]:o[g()%no];mem.push_back(s);if(mem.size()>12)mem.erase(mem.begin());n++;}tot+=n;}return tot/runs;}
bool load(const char*fn,Bd&b){FILE*f=fopen(fn,"r");if(!f)return false;int Mx,My;if(fscanf(f,"%d%d%d%d%d",&b.N,&Mx,&My,&b.A,&b.B)!=5)return false;b.M=Mx;int K=b.N*b.N,Q=b.N+Mx;vector<int>F(K),G(K),V(Q*Q),H(Q*Q);for(auto*v:{&F,&G,&V,&H})for(int&z:*v)if(fscanf(f,"%d",&z)!=1)return false;fclose(f);b.sE.resize(K);b.sS.resize(K);for(int i=0;i<K;i++){b.sE[i]=!F[i];b.sS[i]=!G[i];}
 // file convention: cell q = p - o + M, so shift u = M - o; same floor indexing
 b.bE.assign(V.begin(),V.end());b.bS.assign(H.begin(),H.end());return true;}
void save(const char*fn,const Bd&b){FILE*f=fopen(fn,"w");fprintf(f,"%d %d %d %d %d\n",b.N,b.M,b.M,b.A,b.B);for(int i=0;i<b.N*b.N;i++)fprintf(f,"%d ",(i%b.N<b.N-1&&b.sE[i])?0:1);fprintf(f,"\n");for(int i=0;i<b.N*b.N;i++)fprintf(f,"%d ",(i/b.N<b.N-1&&b.sS[i])?0:1);fprintf(f,"\n");for(char c:b.bE)fprintf(f,"%d ",c);fprintf(f,"\n");for(char c:b.bS)fprintf(f,"%d ",c);fprintf(f,"\n");fclose(f);}
int tongue(const Bd&b){// longest solid tongue of the slotted block, in steps from its border
 int N=b.N,C=N+1;vector<vector<int>>a(C*C);auto L=[&](int p,int q){a[p].push_back(q);a[q].push_back(p);};for(int y=0;y<N;y++)for(int x=0;x<N;x++){int n=y*N+x;if(x<N-1&&!b.sE[n])L(y*C+x+1,(y+1)*C+x+1);if(y<N-1&&!b.sS[n])L((y+1)*C+x,(y+1)*C+x+1);}
 vector<int>d(C*C,-1),q;for(int j=0;j<C;j++)for(int i=0;i<C;i++)if(!i||!j||i==N||j==N){d[j*C+i]=0;q.push_back(j*C+i);}int m=0;for(size_t z=0;z<q.size();z++)for(int w:a[q[z]])if(d[w]<0){d[w]=d[q[z]]+1;m=max(m,d[w]);q.push_back(w);}return m;}
int lonely(const Bd&b){// two knobs, no bars: just passing each other in the channels
 Bd x=b;fill(x.bE.begin(),x.bE.end(),0);fill(x.bS.begin(),x.bS.end(),0);Ev e(x);return two(e);}
int main(int argc,char**argv){string m=argv[1];mt19937 g(7);if(m=="eval"){for(int i=2;i<argc;i++){Bd b;if(!load(argv[i],b)){printf("%s: cannot read\n",argv[i]);continue;}Ev e(b);int r=0;int o=one(e),t=two(e,&r);printf("[no bars: %d steps; longest tongue %d] ",lonely(b),tongue(b));printf("%s: one knob %d steps, explorer %.0f | two knobs trade places %d steps, positions %d",argv[i],o,explorer(e,false,2000,g),t,r);if(t>0){printf(", explorer %.0f",explorer(e,true,300,g));vector<int>h;for(int v=0;v<=b.M;v++)for(int u=0;u<=b.M;u++)h.push_back(e.id(b.B,b.A,u,v));dist(e,h,-1,-1,&r);int mx=0;double su=0;int c=0;for(int x:Dv)if(x>=0){mx=max(mx,x);su+=x;c++;}printf(", any position to home: average %.0f, worst %d",su/c,mx);}printf("\n");}return 0;}
 int N=atoi(argv[2]),M=atoi(argv[3]);double secs=atof(argv[4]);g.seed(atoi(argv[5]));double pen=atof(argv[6]);const char*out=argv[7];int want1=argc>8?atoi(argv[8]):0;double w1=argc>9?atof(argv[9]):1.0;auto U=[&](){return g()/4294967296.0;};Bd b;b.N=N;b.M=M;int K=N*N,Q=N+M;
 auto tree=[&](Bd&x){x.sE.assign(K,0);x.sS.assign(K,0);vector<char>in(K,0);vector<int>fr{(int)(g()%K)};in[fr[0]]=1;int c=1;while(c<K){int u=fr[U()<0.6?fr.size()-1:g()%fr.size()],d=g()%4,X=u%N+DX[d],Y=u/N+DY[d];if(X<0||Y<0||X>=N||Y>=N||in[Y*N+X]){if(U()<0.05)shuffle(fr.begin(),fr.end(),g);continue;}int w=Y*N+X;in[w]=1;c++;fr.push_back(w);int a=min(u,w);if(d<2)x.sE[a]=1;else x.sS[a]=1;}};
 // keep the slot graph a tree: swap one street for another that reconnects it
 auto swapStreet=[&](Bd&x){vector<pair<int,int>>on,off;for(int i=0;i<K;i++){if(i%N<N-1)(x.sE[i]?on:off).push_back({i,0});if(i/N<N-1)(x.sS[i]?on:off).push_back({i,1});}auto r=on[g()%on.size()];(r.second?x.sS:x.sE)[r.first]=0;vector<int>c(K,-1);vector<int>st{0};c[0]=0;while(!st.empty()){int u=st.back();st.pop_back();int X=u%N,Y=u/N;if(X<N-1&&x.sE[u]&&c[u+1]<0){c[u+1]=0;st.push_back(u+1);}if(X>0&&x.sE[u-1]&&c[u-1]<0){c[u-1]=0;st.push_back(u-1);}if(Y<N-1&&x.sS[u]&&c[u+N]<0){c[u+N]=0;st.push_back(u+N);}if(Y>0&&x.sS[u-N]&&c[u-N]<0){c[u-N]=0;st.push_back(u-N);}}vector<pair<int,int>>j;for(auto o:off){int w=o.first+(o.second?N:1);if((c[o.first]<0)!=(c[w]<0))j.push_back(o);}j.push_back(r);auto z=j[g()%j.size()];(z.second?x.sS:x.sE)[z.first]=1;};
 auto lidway=[&](const Bd&x){vector<int>d(K,-1),q{ x.A};d[x.A]=0;for(size_t z=0;z<q.size();z++){int u=q[z],X=u%N,Y=u/N;auto go=[&](int w){if(d[w]<0){d[w]=d[u]+1;q.push_back(w);}};if(X<N-1&&x.sE[u])go(u+1);if(X>0&&x.sE[u-1])go(u-1);if(Y<N-1&&x.sS[u])go(u+N);if(Y>0&&x.sS[u-N])go(u-N);}return d[x.B];};
 tree(b);b.bE.assign(Q*Q,0);b.bS.assign(Q*Q,0);for(int i=0;i<Q*Q;i++){if(i%Q<Q-1&&U()<0.04)b.bE[i]=1;if(i/Q<Q-1&&U()<0.04)b.bS[i]=1;}b.A=0;b.B=2;double cur=-1e9,bs=-1e9;Bd best=b;auto t0=chrono::steady_clock::now();long ev=0;
 while(true){double t=chrono::duration<double>(chrono::steady_clock::now()-t0).count()/secs;if(t>1)break;double T=4*pow(0.1,t);Bd x=b;int k=1+g()%3;while(k--){int w=g()%100;if(w<20)swapStreet(x);else if(w<90){int i=g()%(Q*Q);if(g()&1){if(i%Q<Q-1)x.bE[i]^=1;}else if(i/Q<Q-1)x.bS[i]^=1;}else{int a=g()%K;int d=g()%4,X=a%N+2*DX[d],Y=a/N+2*DY[d];if(X>=0&&Y>=0&&X<N&&Y<N){x.A=a;x.B=Y*N+X;}}}
  ev++;double sc;if(lidway(x)!=2)sc=-9000;else{Ev e(x);int rr=0;int a=two(e,&rr);int nb=0;for(char c:x.bE)nb+=c;for(char c:x.bS)nb+=c;if(a<0)sc=-5000-0.1*nb;else{int o=one(e);int L0=lonely(x);sc=-6.0*max(0,tongue(x)-3)+min(a,90)-1.5*max(0,L0-10)-pen*nb+(o<0?-10:w1*min(o,want1))-0.3*(K*(K-1)*(M+1)*(M+1)-rr);}}
  if(sc>=cur||U()<exp((sc-cur)/T)){b=x;cur=sc;if(sc>bs){bs=sc;best=x;}}}
 Ev e(best);int r=0;int a=two(e,&r);int nb=0;for(char c:best.bE)nb+=c;for(char c:best.bS)nb+=c;printf("N %d stops %dx%d evals %ld: two knobs %d steps, positions %d, explorer %.0f | one knob %d steps, explorer %.0f | bars %d\n",N,M+1,M+1,ev,a,r,explorer(e,true,300,g),one(e),explorer(e,false,1000,g),nb);save(out,best);}
