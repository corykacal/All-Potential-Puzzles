// Gimbal Lock. Searches the sturdy keyholes. Run: gimbal_lock_sturdy 4 19 4 1  (moving parts, turns, seconds, seed)
// Sturdy version: each axle has a plain bar flag at both ends (East, West). Keyholes only differ by having a left and/or right wide side,
// on two walls (+,-) and two halves (upper, lower): 8 bits per parent ring. Flag upright (up/down) always passes.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
static uint64_t rs=0x1234567ULL; static inline uint32_t rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs>>32;}
static int N; static uint8_t ch[8]; static uint8_t dE[8],dW[8]; static int d[1<<14],q[1<<14]; static double cnt[1<<14]; static uint8_t allow[8][4];
static inline int get(int s,int k){return s>>(2*k)&3;}
static int wide(int k,int wall,int half,int side){return ch[k]>>(wall*4+half*2+side)&1;}
static void comp(){ static const int E[4][2]={{0,0},{1,0},{1,1},{0,1}},W[4][2]={{1,1},{0,1},{0,0},{1,0}}; for(int k=0;k<N-1;k++)for(int e=0;e<4;e++){uint8_t a=0;for(int c=0;c<4;c++){int pe=(c+dE[k])&3,pw=(c+dW[k])&3,ok=1; if(pe==0&&!wide(k,E[e][0],E[e][1],0))ok=0; if(pe==2&&!wide(k,E[e][0],E[e][1],1))ok=0; if(dW[k]<4){ if(pw==0&&!wide(k,W[e][0],W[e][1],0))ok=0; if(pw==2&&!wide(k,W[e][0],W[e][1],1))ok=0;} if(ok)a|=1<<c;} allow[k][e]=a;} }
static inline int legal(int s,int k,int dir){int a=get(s,k);int e=dir>0?a:(a+3)&3;return k==N-1||(allow[k][e]>>get(s,k+1)&1);}
static int bfs(int src,int*far,int*fs,double*br){int M=1<<(2*N);for(int i=0;i<M;i++){d[i]=-1;cnt[i]=0;}int a=0,b=0;q[b++]=src;d[src]=0;cnt[src]=1;long deg=0;while(a<b){int s=q[a++];for(int k=0;k<N;k++)for(int dir=-1;dir<=1;dir+=2)if(legal(s,k,dir)){deg++;int v=(get(s,k)+dir)&3;int t=(s&~(3<<(2*k)))|(v<<(2*k));if(d[t]<0){d[t]=d[s]+1;q[b++]=t;}if(d[t]==d[s]+1)cnt[t]+=cnt[s];}}*far=d[q[b-1]];*fs=q[b-1];*br=(double)deg/b;return b;}
int main(int c,char**v){ N=atoi(v[1]);int target=atoi(v[2]);double tmax=atof(v[3]);rs^=strtoull(v[4],0,10)*0x9E3779B97F4A7C15ULL;clock_t t0=clock();long it=0;long hist[400]={0};int shown=0,mx=0;
 while((double)(clock()-t0)/CLOCKS_PER_SEC<tmax){it++;for(int k=0;k<N;k++){dE[k]=rn()&3;dW[k]=(dE[k]+1+2*(rn()&1))&3;ch[k]=rn()&255;}comp();int f,fs;double br;int r=bfs(0,&f,&fs,&br);if(r<(1<<(2*N)))continue;hist[f<399?f:399]++; if(f>mx){mx=f;} if(f>=target&&f<=target+6&&shown<3){shown++; int fr=0;for(int k=0;k<N;k++){int g=get(fs,k);fr+=g==3?1:g;} int s=fs,leave=0;while(d[s]>0){for(int k=0;k<N;k++){int done=0;for(int dir=-1;dir<=1;dir+=2)if(legal(s,k,dir)){int vv=(get(s,k)+dir)&3;int t=(s&~(3<<(2*k)))|(vv<<(2*k));if(d[t]==d[s]-1){if(get(s,k)==0)leave++;s=t;done=1;break;}}if(done)break;}} printf("N=%d reachable %d/%d farthest %d turns (free: %d) shortest routes %.0f moves/state %.2f flat rings disturbed %d | start",N,r,1<<(2*N),f,fr,cnt[fs],br,leave);for(int k=0;k<N;k++)printf(" %d",get(fs,k)*90);printf(" | keys");for(int k=0;k<N-1;k++)printf(" %d%d:%02x",dE[k],dW[k],ch[k]);printf("\n");}}
 long tot=0,cum=0;for(int i=0;i<400;i++)tot+=hist[i];printf("N=%d designs %ld well-connected %ld max depth %d percentiles:",N,it,tot,mx);int ps[6]={50,75,90,97,99,100},pi=0;for(int i=0;i<400&&pi<6;i++){cum+=hist[i];while(pi<6&&cum*100>=tot*ps[pi]){printf(" %d%%:%d",ps[pi],i);pi++;}}printf("\n");}
