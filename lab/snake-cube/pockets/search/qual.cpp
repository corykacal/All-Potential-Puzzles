// measures for census boards. Route measures are the worst over ALL shortest routes, so they do not depend on tie breaks or symmetry.
#include "x.hpp"
typedef Lab<4> LL;static LL L;
struct Q{int par,ch,stretch,leg;};
// after L.par(all four twists, full=false): mark states on shortest routes backward, then forward DP
static vector<int> mk(LL::N,0);static int mkn=0;static vector<short> mc(LL::N),cu(LL::N),lg(LL::N);
Q route(const signed char*at,int home){Q q;q.par=L.par(at,home,TW,4);if(q.par<0)return q;int T=q.par;mkn++;vector<vector<int>> lay(T+1);for(int i=0;i<L.qn;i++){int s=L.queue[i];if(s/24/16==31&&L.dist[s]==T){mk[s]=mkn;lay[T].push_back(s);}}
 auto legal=[&](int s,int*nx){int p=s%24,sp=s/24,c=sp%16,m=sp/16,z=0;for(int d=0;d<4;d++){int qq,mm;int k=L.next(at,m,c,p,d,qq,mm);nx[d]=k<0?-1:(mm*16+k)*24+qq;z+=k>=0;}return z;};
 // predecessors: for layer t walk candidates of layer t-1 : states rolled back, with mask same or minus peg on the cell
 for(int t=T;t>0;t--)for(int s:lay[t]){int p=s%24,sp=s/24,c=sp%16,m=sp/16;int id=at[c];for(int d=0;d<4;d++){int b=(d+2)%4,k=L.to[c][b];if(k<0||at[k]==6)continue;int pp=TIPP[p][b];for(int w=0;w<2;w++){int mm=m;if(w){if(id<=0||DN[p]!=id)continue;mm=m&~(1<<(id-1));}if(at[k]>0&&!(mm>>(at[k]-1)&1))continue;int u=(mm*16+k)*24+pp;if(L.stamp[u]!=L.now||L.dist[u]!=t-1||mk[u]==mkn)continue;int nx[4];legal(u,nx);if(nx[d]!=s)continue;mk[u]=mkn;lay[t-1].push_back(u);}}}
 for(int t=0;t<=T;t++)for(int s:lay[t]){mc[s]=t?999:0;cu[s]=0;lg[s]=0;}
 q.stretch=0;q.leg=0;q.ch=999;for(int t=0;t<T;t++)for(int s:lay[t]){int nx[4];int z=legal(s,nx);bool c=t?z>2:z>1;int run=c?0:cu[s]+1;q.stretch=max(q.stretch,run);for(int d=0;d<4;d++){int v=nx[d];if(v<0||mk[v]!=mkn||L.dist[v]!=t+1)continue;mc[v]=min<int>(mc[v],mc[s]+c);cu[v]=max<int>(cu[v],run);int l=lg[s]+1;if(v/24/16!=s/24/16){q.leg=max(q.leg,l);l=0;}lg[v]=max<int>(lg[v],l);}}
 for(int s:lay[T])q.ch=min<int>(q.ch,mc[s]);return q;}
#ifndef NOMAIN
int main(int ac,char**av){initc();int p=atoi(av[1]),lo=atoi(av[2]),hi=atoi(av[3]);int St=atoi(av[4]);double Ch=atof(av[5]);int To=atoi(av[6]);FILE*f=fopen(("c"+to_string(p)+".bin").c_str(),"rb");FILE*o=fopen(av[7],"w");signed char b[17];long n=0,k=0;auto t0=chrono::steady_clock::now();
 while(fread(b,1,17,f)==17){int v=b[0];if(v<lo||v>hi)continue;n++;const signed char*at=b+1;int tc=L.touching(at);if(tc>To)continue;int home=0;for(int c=0;c<16;c++)if(at[c]==0)home=c;Q q=route(at,home);int ways=(int)L.tot;if(q.par!=v)puts("MISMATCH");if(q.stretch>St||q.ch<Ch*q.par-1e-9)continue;
  L.gm.clear();int g=1e6,fi=0;double gm=0;for(int i=0;i<4;i++){auto r=L.greedy(at,home*24+TW[i]);g=min(g,(int)r.first);gm+=r.second/4;fi=max(fi,L.nearest);}int om=999;for(int i=0;i<4;i++)om=min(om,L.orders(at,home,TW[i]));
  int ps[4];for(int i=0;i<4;i++)ps[i]=L.par(at,home,TW+i,1);k++;fprintf(o,"%s,%d,%d,%.3f,%d,%d,%d,%d,%d,%.3f,%d,%d,%d,%d,%d,%d\n",L.show(at).c_str(),p,v,double(q.ch)/v,q.stretch,q.leg,tc,fi,g,gm,om,ways,ps[0],ps[1],ps[2],ps[3]);}
 fclose(o);printf("posts %d: %ld read, %ld kept, %.0f s\n",p,n,k,chrono::duration<double>(chrono::steady_clock::now()-t0).count());}
#endif
