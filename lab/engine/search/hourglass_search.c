// Hourglass. Searches notches, teeth and holes, with fast hands allowed. Run: hourglass_search 3 3 3 9 3 1 14  (seconds, wheels, bars, clicks, bar stops, seed, moves)
// HOURGLASS, physically honest version: discs 6 mm thick at 24 mm pitch, bar teeth on a 6 mm lattice (PT=4 levels per disc), so a tooth rests ON a disc one level
// above it, sits IN its notch at level 0 and is clear below it at level -1.  A fast twist may skip a notch before a bar or the marble drops: every subset of drops
// is allowed at intermediate detents, everything drops when the disc stops.  The shortest solution is therefore safe against fast hands.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
static int m=3,n=3,Q=9,B=3,PT=4;static unsigned rim[5];static unsigned comb[5];static int hole[5];static unsigned use=7;static int SKIP=1,SIDE=1,fbv=0;
static uint64_t rs=88172645463325252ULL;static inline uint32_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (uint32_t)(rs>>16);}
static int nst,*dist,*queue,*pred;
static inline int tooth(int i,int j,int b){return (use>>j&1)&&(comb[j]>>(PT*i-b+(B-1))&1);}
static inline int notch(int i,int j,int t){int a=(j*(Q/n)-t+2*Q)%Q;return rim[i]>>a&1;}
static inline int okbar(const int*th,int j,int b){for(int i=0;i<m;i++)if(tooth(i,j,b)&&!notch(i,j,th[i]))return 0;return 1;}
static int fallbar(const int*th,int j,int b,int g){if(g==2)return b;int d=g?1:-1;while(b+d>=0&&b+d<B&&okbar(th,j,b+d))b+=d;return b;}
static int fallm(const int*th,int k,int g){if(g==2)return k;if(g){while(k<m&&th[k]==hole[k])k++;}else{while(k>0&&th[k-1]==hole[k-1])k--;}return k;}
static int enc(const int*th,const int*b,int k,int g){int s=g;s=s*(m+1)+k;for(int j=0;j<n;j++)s=s*B+b[j];for(int i=0;i<m;i++)s=s*Q+th[i];return s;}
static void dec(int s,int*th,int*b,int*k,int*g){for(int i=m-1;i>=0;i--){th[i]=s%Q;s/=Q;}for(int j=n-1;j>=0;j--){b[j]=s%B;s/=B;}*k=s%(m+1);*g=s/(m+1);}
typedef struct{int b[3];int k;}Sub;
static int addsub(Sub*S,int c,Sub x){for(int i=0;i<c;i++)if(!memcmp(&S[i],&x,sizeof x))return c;S[c]=x;return c+1;}
static int neigh(int s,int*out,int*mob){int th[5],b[5],k,g,c=0;dec(s,th,b,&k,&g);*mob=0;
  for(int ng=0;ng<(SIDE?3:2);ng++)if(ng!=g){int b2[5];for(int j=0;j<n;j++)b2[j]=fallbar(th,j,b[j],ng);out[c++]=enc(th,b2,fallm(th,k,ng),ng);}
  for(int i=0;i<m;i++){int any=0;for(int d=-1;d<=1;d+=2){Sub S[300];int sc=1;for(int j=0;j<3;j++)S[0].b[j]=j<n?b[j]:0;S[0].k=k;int t0=th[i];
     for(int q=0;q<Q-1&&sc;q++){int nt=(th[i]+d+Q)%Q;th[i]=nt;Sub T[300];int tc=0;
       for(int x=0;x<sc;x++){int ok=1;for(int j=0;j<n;j++)if(tooth(i,j,S[x].b[j])&&!notch(i,j,nt)){ok=0;break;}if(!ok)continue;any=1;
         int f[5];for(int j=0;j<n;j++)f[j]=fallbar(th,j,S[x].b[j],g);int fk=fallm(th,S[x].k,g);
         int nw=enc(th,f,fk,g),dup=0;for(int y=0;y<c;y++)if(out[y]==nw)dup=1;if(!dup)out[c++]=nw;
         if(!SKIP){Sub z;for(int j=0;j<3;j++)z.b[j]=j<n?f[j]:0;z.k=fk;tc=addsub(T,tc,z);}
         else{int mask=0;for(int j=0;j<n;j++)if(f[j]!=S[x].b[j])mask|=1<<j;if(fk!=S[x].k)mask|=1<<n;int u=mask;for(;;){Sub z=S[x];for(int j=0;j<n;j++)if(u>>j&1)z.b[j]=f[j];if(u>>n&1)z.k=fk;if(tc<290)tc=addsub(T,tc,z);if(!u)break;u=(u-1)&mask;}}}
       memcpy(S,T,sizeof(Sub)*tc);sc=tc;}
     th[i]=t0;}*mob+=any;}
  return c;}
static int bfs(int s0,int goalk,int*reach,int*gs,double*mob,int*far){for(int i=0;i<nst;i++)dist[i]=-1;int qh=0,qt=0;queue[qt++]=s0;dist[s0]=0;pred[s0]=-1;int best=-1;*gs=-1;long mb=0;static int o[4096];int mx=0;int sz=nst/(3*(m+1));
  while(qh<qt){int s=queue[qh++];mx=dist[s];int k=(s/sz)%(m+1);if(k==goalk&&best<0){best=dist[s];*gs=s;}int mm;int c=neigh(s,o,&mm);mb+=mm;for(int y=0;y<c;y++)if(dist[o[y]]<0){dist[o[y]]=dist[s]+1;pred[o[y]]=s;queue[qt++]=o[y];}}
  *reach=qt;*mob=(double)mb/qt;if(far)*far=mx;return best;}
static double randplay(int s0,int tr,int cap){static int o[4096];double tot=0;int sz=nst/(3*(m+1));for(int q=0;q<tr;q++){int s=s0,c=0;while(c<cap&&(s/sz)%(m+1)!=m){int mm;int cc=neigh(s,o,&mm);/* half the time flip, half the time a random twist */int y=(cc==1||rnd()%3==0)?0:1+rnd()%(cc-1);if(o[y]==s)continue;s=o[y];c++;}tot+=c;}return tot/tr;}
static int *eh,*en,*et;static int ecap=4000000,ec;static unsigned char*mk;
static int dead(int reach,int goalk){ /* uses queue[0..reach) from the last bfs; returns number of reachable states that can never get the marble to goalk */
  static int o[4096];int sz=nst/(3*(m+1));static int*st2=0;if(!st2)st2=malloc(4*nst);
  static int built=-1;(void)built;ec=0;for(int i=0;i<reach;i++)eh[queue[i]]=-1;for(int i=0;i<reach;i++){int mm,c=neigh(queue[i],o,&mm);for(int y=0;y<c;y++){if(ec>=ecap)return -1;en[ec]=eh[o[y]];et[ec]=queue[i];eh[o[y]]=ec++;}}
  int qt=0;for(int i=0;i<reach;i++){int s=queue[i];mk[s]=0;if((s/sz)%(m+1)==goalk){mk[s]=1;st2[qt++]=s;}}
  for(int h=0;h<qt;h++)for(int e=eh[st2[h]];e>=0;e=en[e])if(!mk[et[e]]){mk[et[e]]=1;st2[qt++]=et[e];}
  return reach-qt;}
/* worst-case cheat: every bar under separate hand control, tipping free; marble falls whenever the player likes.  Returns fewest moves to bring it from 0 to m (or back=1: from m's first state to 0) */
static int *fd,*dq;
static int freeb(int s0){int tot=m+1;for(int j=0;j<n;j++)tot*=B;for(int i=0;i<m;i++)tot*=Q;for(int i=0;i<tot;i++)fd[i]=1<<29;int th[5],b[5],k,g;dec(s0,th,b,&k,&g);int base=nst/3;(void)base;
  #define E0(T,BB,K) enc(T,BB,K,0)
  int S=E0(th,b,k);int h=tot*2,t=tot*2;dq[t++]=S;fd[S]=0;
  while(h<t){int s=dq[h++];int d=fd[s];dec(s,th,b,&k,&g);if(k==m)return d;
    if(k<m&&th[k]==hole[k]){int x=E0(th,b,k+1);if(fd[x]>d){fd[x]=d;dq[--h]=x;}}
    if(k>0&&th[k-1]==hole[k-1]){int x=E0(th,b,k-1);if(fd[x]>d){fd[x]=d;dq[--h]=x;}}
    for(int j=0;j<n;j++)for(int e=-1;e<=1;e+=2){int o=b[j];while(b[j]+e>=0&&b[j]+e<B&&okbar(th,j,b[j]+e)){b[j]+=e;int x=E0(th,b,k);if(fd[x]>d+1){fd[x]=d+1;dq[t++]=x;}}b[j]=o;}
    for(int i=0;i<m;i++)for(int e=-1;e<=1;e+=2){int o=th[i];for(int q=0;q<Q-1;q++){int nt=(th[i]+e+Q)%Q;int ok=1;for(int j=0;j<n;j++)if(tooth(i,j,b[j])&&!notch(i,j,nt)){ok=0;break;}if(!ok)break;th[i]=nt;int x=E0(th,b,k);if(fd[x]>d+1){fd[x]=d+1;dq[t++]=x;}}th[i]=o;}}
  return 999;}
static void show(int s){int th[5],b[5],k,g;dec(s,th,b,&k,&g);printf("%c","^v-"[g]);for(int q=0;q<m;q++)printf("%d",th[q]);printf("|");for(int q=0;q<n;q++)printf("%d",b[q]);printf(";%d ",k);}
static int start(){int th[5]={0},b[5]={0};for(int j=0;j<n;j++)b[j]=fallbar(th,j,0,1);for(int j=0;j<n;j++)if(!okbar(th,j,b[j])||!okbar(th,j,0))return -1;int k=fallm(th,0,1);return enc(th,b,k,1);}
int main(int c,char**v){int secs=atoi(v[1]);m=atoi(v[2]);n=atoi(v[3]);Q=atoi(v[4]);B=atoi(v[5]);rs^=(uint64_t)atoi(v[6])*0x9E3779B97F4A7C15ULL;int TG=atoi(v[7]);if(c>8)PT=atoi(v[8]);if(c>9)SKIP=atoi(v[9]);nst=3*(m+1);for(int j=0;j<n;j++)nst*=B;for(int i=0;i<m;i++)nst*=Q;dist=malloc(4*nst);queue=malloc(4*nst);pred=malloc(4*nst);int cb=PT*(m-1)+B;eh=malloc(4*nst);fd=malloc(4*nst);dq=malloc(4L*nst*8);en=malloc(4*ecap);et=malloc(4*ecap);mk=malloc(nst);use=(1u<<n)-1;
 time_t w0=time(0);long it=0;double gb=-1e9;int H[300]={0};int climbs=0;
 while(time(0)-w0<secs){climbs++;for(int i=0;i<m;i++){hole[i]=1+rnd()%(Q-1);rim[i]=1;for(int q=1;q<Q;q++)if(rnd()%100<45)rim[i]|=1u<<q;}for(int j=0;j<n;j++){comb[j]=0;for(int q=0;q<cb;q++)if(rnd()%100<35)comb[j]|=1u<<q;}
  int r,gs,far;double mb;int cur;int s0=start();cur=s0<0?-2:bfs(s0,m,&r,&gs,&mb,0);
  #define SC(cu,r,mb) ((cu==-2?-9000:cu<0?-4000+r/20.0:-abs(cu-TG)*200)+(cu==-2?0:r/200.0+mb*40))
  double sc=SC(cur,r,mb)-(cur>0?1000:0);int stall=0;
  while(stall<200&&time(0)-w0<secs){it++;unsigned a[5],t[5];int h[5];memcpy(a,rim,sizeof a);memcpy(t,comb,sizeof t);memcpy(h,hole,sizeof h);int k=1+rnd()%3;while(k--){int w=rnd()%10;if(w<4)rim[rnd()%m]^=1u<<(rnd()%Q);else if(w<8)comb[rnd()%n]^=1u<<(rnd()%cb);else hole[rnd()%m]=1+rnd()%(Q-1);}
   int r2,g2;double m2=0;s0=start();int cc=s0<0?-2:bfs(s0,m,&r2,&g2,&m2,0);double s2=SC(cc,r2,m2);if(cc>0&&s2>=sc-1900){int fb=freeb(s0);s2+=(fb>12?12:fb)*150;}if(cc>0&&s2>=sc-900){int dd=dead(r2,m);s2-=(dd<0?900:900.0*dd/r2+(dd>0?100:0));}if(s2>=sc){if(s2>sc)stall=0;else stall++;sc=s2;cur=cc;}else{memcpy(rim,a,sizeof a);memcpy(comb,t,sizeof t);memcpy(hole,h,sizeof h);stall++;}}
  s0=start();if(s0<0)continue;cur=bfs(s0,m,&r,&gs,&mb,&far);if(cur>0&&cur<300)H[cur]++;int lo[5]={0},d1=0,d2=0,d3=0,d4=0,c0=-1;double qual=-1e9;int p[400],L=0;if(cur>0){int s=gs;while(s>=0){p[L++]=s;s=pred[s];}int mxlo=0;for(int j=0;j<n;j++){use=((1u<<n)-1)&~(1u<<j);int r3,g3;double m3;int q0=start();lo[j]=q0<0?-2:bfs(q0,m,&r3,&g3,&m3,0);if(lo[j]<0)lo[j]=99;if(lo[j]>mxlo)mxlo=lo[j];}use=(1u<<n)-1;int rr,gg;double mm2;int bk=bfs(gs,0,&rr,&gg,&mm2,0);bfs(s0,m,&rr,&gg,&mm2,0);d1=dead(rr,m);d2=dead(rr,0);SKIP=0;SIDE=0;int r0,g0;double m0;c0=bfs(s0,m,&r0,&g0,&m0,0);d3=dead(r0,m);d4=dead(r0,0);SKIP=1;SIDE=1;int fb=freeb(s0);fbv=fb;qual=(d1||d2||d3||d4||c0<0?-1000:0)+(fb>12?12:fb)*3-(c0>0?abs(c0-cur)*2:0)-abs(cur-TG)*3-(mxlo>cur-2?50:0)-mxlo+mb-(bk<5?60:0)+(bk>9?9:bk);}
  if(qual>gb&&cur>0){gb=qual;if(qual>-900)printf("CLEAN plain-hands length %d ",c0);else printf("flawed(dead %d %d %d %d plain %d) ",d1,d2,d3,d4,c0);
   printf("cheat-bound %d ",fbv);printf("BOARD m%d n%d Q%d B%d PT%d skip%d moves %d reach %d farthest %d free discs %.2f rims",m,n,Q,B,PT,SKIP,cur,r,far,mb);for(int i=0;i<m;i++){printf(" ");for(int q=0;q<Q;q++)putchar(rim[i]>>q&1?'u':'-');}printf(" combs");for(int j=0;j<n;j++){printf(" ");for(int q=0;q<cb;q++)putchar(comb[j]>>q&1?'T':'.');}printf(" holes");for(int i=0;i<m;i++)printf(" %d",hole[i]);
   int fl=0;for(int i=L-1;i>0;i--){int th[5],b[5],k,g,g2;dec(p[i],th,b,&k,&g);dec(p[i-1],th,b,&k,&g2);fl+=g!=g2;}
   int r3,g3;double m3;int back=bfs(gs,0,&r3,&g3,&m3,0);
   printf(" | flips %d twists %d | way back %d | one bar removed",fl,cur-fl,back);for(int j=0;j<n;j++)printf(" %d",lo[j]);printf(" | random play %.0f\n  ",randplay(s0,60,20000));for(int i=L-1;i>=0;i--)show(p[i]);printf("\n");fflush(stdout);}}
 printf("iters %ld climbs %d hist",it,climbs);for(int i=0;i<300;i++)if(H[i])printf(" %d:%d",i,H[i]);printf("\n");}
