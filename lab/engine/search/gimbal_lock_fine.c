// Gimbal Lock. Searches the three-part keyholes. Run: gimbal_lock_fine 4 28 4 1  (moving parts, turns, seconds, seed)
// Gimbal with physically cuttable keyholes. N moving rings. One key per axle, lobe angle phi = child angle + delta (quarter turns).
// Each of 4 half-crossings of ring k has 3 strips (side A, centre, side B) deep or shallow: allowed phi sets: A->{0}, centre->{1,3}, B->{2}.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
static uint64_t rs=0x1234567ULL; static inline uint32_t rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs>>32;}
static int N; static uint8_t strip[8][4],delta[8]; static int d[1<<14],q[1<<14]; static double cnt[1<<14];
static inline int get(int s,int k){return s>>(2*k)&3;}
static uint8_t allow[8][4];
static void comp(){ for(int k=0;k<N-1;k++)for(int e=0;e<4;e++){ uint8_t a=0; for(int c=0;c<4;c++){int phi=(c+delta[k])&3; int b= phi==0? (strip[k][e]&1) : phi==2? (strip[k][e]>>2&1) : (strip[k][e]>>1&1); if(b)a|=1<<c;} allow[k][e]=a; } }
static inline int legal(int s,int k,int dir){ int a=get(s,k); int e=dir>0?a:(a+3)&3; return k==N-1 || (allow[k][e]>>get(s,k+1)&1); }
static int bfs(int src,int*far,int*fs,double*br){ int M=1<<(2*N); for(int i=0;i<M;i++){d[i]=-1;cnt[i]=0;} int a=0,b=0;q[b++]=src;d[src]=0;cnt[src]=1; long deg=0; while(a<b){int s=q[a++];for(int k=0;k<N;k++)for(int dir=-1;dir<=1;dir+=2)if(legal(s,k,dir)){deg++;int v=(get(s,k)+dir)&3;int t=(s&~(3<<(2*k)))|(v<<(2*k)); if(d[t]<0){d[t]=d[s]+1;q[b++]=t;} if(d[t]==d[s]+1)cnt[t]+=cnt[s];}} *far=d[q[b-1]];*fs=q[b-1];*br=(double)deg/b;return b;}
int main(int c,char**v){ N=atoi(v[1]); int target=atoi(v[2]); double tmax=atof(v[3]); rs^=strtoull(v[4],0,10)*0x9E3779B97F4A7C15ULL; clock_t t0=clock(); long it=0; long hist[400]={0}; int shown=0; int mx=0;
  while((double)(clock()-t0)/CLOCKS_PER_SEC<tmax){ it++; for(int k=0;k<N;k++){delta[k]=rn()&1;for(int e=0;e<4;e++)strip[k][e]=rn()&7;} comp(); int f,fs;double br;int r=bfs(0,&f,&fs,&br); if(r<(1<<(2*N)))continue; hist[f<399?f:399]++; if(f>mx)mx=f; if(f>=target&&f<=target+4&&shown<4){ // deletion test: open each ring's keyholes fully
        int mnD=999; int del[8]; for(int k=0;k<N-1;k++){uint8_t sv[4];memcpy(sv,strip[k],4);for(int e=0;e<4;e++)strip[k][e]=7;comp();int f2,fs2;double b2;bfs(0,&f2,&fs2,&b2);del[k]=d[fs];memcpy(strip[k],sv,4);if(del[k]<mnD)mnD=del[k];} comp(); int f2,fs2;double b2;bfs(0,&f2,&fs2,&b2); int free_=0; for(int k=0;k<N;k++){int g=get(fs,k);free_+=g==3?1:g;} 
        // how often must a ring that is already flat be disturbed on a shortest path: count times any ring leaves 0
        int s=fs,leave=0; while(d[s]>0){ for(int k=0;k<N;k++){int done=0;for(int dir=-1;dir<=1;dir+=2)if(legal(s,k,dir)){int vv=(get(s,k)+dir)&3;int t=(s&~(3<<(2*k)))|(vv<<(2*k)); if(d[t]==d[s]-1){ if(get(s,k)==0)leave++; s=t;done=1;break;}} if(done)break;} }
        shown++; printf("N=%d reachable %d/%d farthest %d turns (would be %d if free), shortest routes %.0f, mean moves per state %.2f, flat rings disturbed %d times, without ring k's keyholes:",N,r,1<<(2*N),f,free_,cnt[fs],br,leave); for(int k=0;k<N-1;k++)printf(" %d",del[k]); printf(" | start"); for(int k=0;k<N;k++)printf(" %d",get(fs,k)*90); printf(" | strips"); for(int k=0;k<N-1;k++){printf(" %d:",delta[k]);for(int e=0;e<4;e++)printf("%d",strip[k][e]);} printf("\n"); } }
  long tot=0,cum=0; for(int i=0;i<400;i++)tot+=hist[i]; printf("N=%d designs %ld well-connected %ld, max depth %d; depth percentiles:",N,it,tot,mx); int ps[6]={50,75,90,97,99,100},pi=0; for(int i=0;i<400&&pi<6;i++){cum+=hist[i]; while(pi<6&&cum*100>=tot*ps[pi]){printf(" %d%%:%d",ps[pi],i);pi++;}} printf("\n"); }
