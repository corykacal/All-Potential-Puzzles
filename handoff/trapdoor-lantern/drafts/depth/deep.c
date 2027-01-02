/* Deepest crossed-slider boards, by exchange search or complete search.
   deep MODE OBJ K J N M SECONDS SEED [sites...]
   MODE rim  : one rim pattern per wheel, one tooth set per pair (the lantern)
        rect : one free rectangle S x T per pair
        free : any table per pair
        lrim : as rim, but the wheel is a straight strip with N stops and ends
        lfree: any table, straight strip
   OBJ  hand : largest hand-move distance between two settings
        click: the same counted in single steps
        gem  : hand moves until the marble is out, bars start at height 0
   SECONDS 0 means: complete search over all boards (rim, hand or click). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>
typedef unsigned char u8;
enum{RIM,RECT,FREE,LRIM,LFREE};
static int K,J,N,M,mode,obj,NB,NW,S,sites[8],line,PL;
static int PW[8],PB[8];static u8 *DW,*DB;
typedef struct{int rim[6];int S[6][6];int T[6][6];int F[6][6][6];}Bd;
static int A[6][1300];static short *dist[6];static int *que;static int *stamp;
static uint64_t rs;static uint32_t rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (uint32_t)(rs>>20);}
static double U(void){return (rnd()%1000003)/1000003.0;}
static int win(int rim,int j){int m=0;for(int w=0;w<N;w++){int q=line?sites[j]+N-1-w:((sites[j]-w)%N+N)%N;if(rim>>q&1)m|=1<<w;}return m;}
static void tables(Bd*B){for(int i=0;i<K;i++){int f[6][6];for(int j=0;j<J;j++){int w=(mode==RIM||mode==LRIM)?win(B->rim[i],j):B->S[i][j];for(int h=0;h<M;h++)f[j][h]=(mode==FREE||mode==LFREE)?B->F[i][j][h]:(B->T[i][j]>>h&1?w:0);}
  for(int b=0;b<NB;b++){int x=0;for(int j=0;j<J;j++)x|=f[j][DB[b*J+j]];A[i][b]=((1<<N)-1)&~x;}}}
static inline int ok(int c,int b){for(int i=0;i<K;i++)if(!(A[i][b]>>DW[c*K+i]&1))return 0;return 1;}
/* breadth-first search from the settings already in que[0..n), sorted by d; later sources are merged in */
static int nbr(int s,int*out,int single){int b=s%NB,c=s/NB,n=0;for(int i=0;i<K;i++){int w=DW[c*K+i],a=A[i][b];for(int d=-1;d<=1;d+=2){int v=w;for(int k=1;k<N;k++){v+=d;if(line){if(v<0||v>=N)break;}else v=(v+N)%N;if(!(a>>v&1))break;out[n++]=s+(v-w)*PW[i]*NB;if(single)break;}}}
  for(int j=0;j<J;j++){int h=DB[b*J+j];for(int d=-1;d<=1;d+=2)for(int v=h+d;v>=0&&v<M;v+=d){int e=b+(v-h)*PB[j];if(!ok(c,e))break;out[n++]=c*NB+e;if(single)break;}}return n;}
static int far_;static int bfs(int s,short*D,int single){memset(D,-1,S*sizeof(short));int n=0;que[n++]=s;D[s]=0;int o[200];for(int h=0;h<n;h++){int u=que[h],m=nbr(u,o,single);for(int k=0;k<m;k++)if(D[o[k]]<0){D[o[k]]=D[u]+1;que[n++]=o[k];}}far_=que[n-1];return n;}
static int bestA,bestB;
static int diam(int single,int exact){int best=0;memset(stamp,0,S*sizeof(int));int comps=0;
  int tries=exact?S:8;for(int t=0;t<tries;t++){int s=exact?t:(int)(rnd()%S);if(!ok(s/NB,s%NB))continue;if(!exact&&stamp[s])continue;
    int n=bfs(s,dist[0],single);if(!exact)for(int k=0;k<n;k++)stamp[que[k]]=1;int e=dist[0][far_];if(e>best){best=e;bestA=s;bestB=far_;}
    if(!exact&&n>best)for(int r=0;r<3;r++){int f=far_;bfs(f,dist[0],single);int e2=dist[0][far_];if(e2>best){best=e2;bestA=f;bestB=far_;}if(e2<=e&&r)break;e=e2;}}
  return best;}
static inline int off(int s,int f){int c=s/NB;return f<K-1?(DW[c*K+f]-DW[c*K+f+1]+N)%N:DW[c*K+f];}
/* exact solution length with the marble: start s, drop f happens when off(s,f)==st[f] */
static short*GD;static int*GQ;static int gem(int s0,const int*st){memset(GD,-1,(size_t)K*S*sizeof(short));int n=0;if(off(s0,0)==st[0])return -1;GQ[n++]=s0;GD[s0]=0;
  for(int h=0;h<n;h++){int id=GQ[h],f0=id/S,s=id%S,b=s%NB,c=s/NB;for(int p=0;p<K+J;p++)for(int d=-1;d<=1;d+=2){int f=f0,cur=s;int lim=p<K?2*N-1:M-1;int v=p<K?DW[c*K+p]:DB[b*J+p-K];
    for(int k=0;k<lim;k++){int o=v;v+=d;if(p<K){v=(v+N)%N;if(!(A[p][b]>>v&1))break;cur+=(v-o)*PW[p]*NB;}else{if(v<0||v>=M)break;cur+=(v-o)*PB[p-K];if(!ok(c,cur%NB))break;}
      while(f<K&&off(cur,f)==st[f])f++;if(f==K)return GD[id]+1;int t=f*S+cur;if(GD[t]<0){GD[t]=GD[id]+1;GQ[n++]=t;}}}}return -1;}
static int pick[6],bp[6],beam=2;static int gbest;
static int srcs[8][40000];
static void rec(int f,int s0){short*D=dist[f];int mn[16];for(int o=0;o<N;o++)mn[o]=999;for(int s=0;s<S;s++)if(D[s]>=0){int o=off(s,f);if(D[s]<mn[o])mn[o]=D[s];}
  int used=0;for(int r=0;r<(f==K-1?1:beam);r++){int o=-1;for(int q=0;q<N;q++)if(!(used>>q&1)&&mn[q]<999&&mn[q]>0&&(o<0||mn[q]>mn[o]))o=q;if(o<0)return;used|=1<<o;pick[f]=o;
    if(f==K-1){if(mn[o]>gbest-3){int v=gem(s0,pick);if(v>gbest){gbest=v;memcpy(bp,pick,sizeof bp);}}return;}
    /* multi-source pass */short*E=dist[f+1];memset(E,-1,S*sizeof(short));int nsrc=0;static int cnt[2000];memset(cnt,0,sizeof cnt);int mx=0;for(int s=0;s<S;s++)if(D[s]>=0&&off(s,f)==o){cnt[D[s]+1]++;if(D[s]>mx)mx=D[s];nsrc++;}
    for(int k=1;k<=mx+1;k++)cnt[k]+=cnt[k-1];for(int s=0;s<S;s++)if(D[s]>=0&&off(s,f)==o)srcs[f][cnt[D[s]]++]=s;
    int n=0,h=0,p=0,out[200];while(h<n||p<nsrc){if(h==n||(p<nsrc&&D[srcs[f][p]]<=E[que[h]])){int s=srcs[f][p++];if(E[s]<0||E[s]>D[s]){if(E[s]<0){/* keep queue sorted */memmove(que+h+1,que+h,(n-h)*sizeof(int));que[h]=s;n++;}E[s]=D[s];}continue;}
      int u=que[h++],m=nbr(u,out,0);for(int k=0;k<m;k++)if(E[out[k]]<0){E[out[k]]=E[u]+1;que[n++]=out[k];}}
    rec(f+1,s0);}}
static int gs;static int gemobj(void){gbest=0;int bestv=0,sb[6];for(int t=0;t<3;t++){int s=t==0&&gs>=0?gs:(int)(rnd()%NW)*NB;if(!ok(s/NB,0))continue;if(bfs(s,dist[0],0)<30)continue;int prev=gbest;rec(0,s);if(gbest>prev){bestv=gbest;bestA=s;memcpy(sb,bp,sizeof sb);}}memcpy(bp,sb,sizeof sb);return bestv;}
static int value(Bd*B,int ex){tables(B);return obj==2?gemobj():diam(obj==1,ex);}
static void rb(Bd*B){for(int i=0;i<K;i++){B->rim[i]=rnd()%(1<<PL);for(int j=0;j<J;j++){B->S[i][j]=rnd()%(1<<N);B->T[i][j]=1+rnd()%((1<<M)-1);if(rnd()%2)B->T[i][j]=1<<rnd()%M;for(int h=0;h<M;h++){B->F[i][j][h]=rnd()&rnd()&((1<<N)-1);}}}}
static void mut(Bd*B){int n=1+(rnd()%3==0)+(rnd()%6==0);while(n--){int i=rnd()%K,j=rnd()%J;if(mode>=FREE&&mode!=LRIM){B->F[i][j][rnd()%M]^=1<<rnd()%N;continue;}
   if(rnd()%5<2){if(mode==RECT)B->S[i][j]^=1<<rnd()%N;else B->rim[i]^=1<<rnd()%PL;}else B->T[i][j]^=1<<rnd()%M;if(rnd()%40==0&&K>1){int k=rnd()%K;int t=B->rim[i];B->rim[i]=B->rim[k];B->rim[k]=t;}}}
static void show(Bd*B,int v){printf("{\"mode\":%d,\"obj\":%d,\"K\":%d,\"J\":%d,\"n\":%d,\"m\":%d,\"value\":%d,\"sites\":[",mode,obj,K,J,N,M,v);for(int j=0;j<J;j++)printf("%s%d",j?",":"",sites[j]);printf("]");
  if(mode==RIM||mode==LRIM){printf(",\"solid\":[");for(int i=0;i<K;i++)printf("%s%d",i?",":"",B->rim[i]);printf("],\"teeth\":[");for(int i=0;i<K;i++){printf("%s[",i?",":"");for(int j=0;j<J;j++)printf("%s%d",j?",":"",B->T[i][j]);printf("]");}printf("]");}
  else if(mode==RECT){printf(",\"S\":[");for(int i=0;i<K;i++)for(int j=0;j<J;j++)printf("%s%d",i+j?",":"",B->S[i][j]);printf("],\"T\":[");for(int i=0;i<K;i++)for(int j=0;j<J;j++)printf("%s%d",i+j?",":"",B->T[i][j]);printf("]");}
  else{printf(",\"F\":[");for(int i=0;i<K;i++)for(int j=0;j<J;j++)for(int h=0;h<M;h++)printf("%s%d",i+j+h?",":"",B->F[i][j][h]);printf("]");}
  printf(",\"from\":[");for(int q=0;q<2;q++){int s=q?bestB:bestA;if(q)printf(",\"to\":[");for(int i=0;i<K;i++)printf("%d,",DW[s/NB*K+i]);for(int j=0;j<J;j++)printf("%d%s",DB[s%NB*J+j],j<J-1?",":"");printf("]");if(obj==2)break;}
  if(obj==2){printf(",\"step\":[");for(int f=0;f<K;f++)printf("%s%d",f?",":"",bp[f]);printf("]");}printf("}\n");fflush(stdout);}
int main(int c,char**v){const char*ms[]={"rim","rect","free","lrim","lfree"},*os[]={"hand","click","gem"};for(int i=0;i<5;i++)if(!strcmp(v[1],ms[i]))mode=i;for(int i=0;i<3;i++)if(!strcmp(v[2],os[i]))obj=i;
  K=atoi(v[3]);J=atoi(v[4]);N=atoi(v[5]);M=atoi(v[6]);double sec=atof(v[7]);rs=88172645463325252ULL^((uint64_t)atoi(v[8])*0x9E3779B97F4A7C15ULL);for(int i=0;i<50;i++)rnd();line=mode>=LRIM;int mx=0;for(int j=0;j<J;j++){sites[j]=c>9+j?atoi(v[9+j]):2*j;if(sites[j]>mx)mx=sites[j];}PL=line?N+mx:N;
  NB=NW=1;for(int i=0;i<K;i++){PW[i]=NW;NW*=N;}for(int j=0;j<J;j++){PB[j]=NB;NB*=M;}S=NW*NB;DW=malloc(NW*K);DB=malloc(NB*J);for(int x=0;x<NW;x++)for(int i=0;i<K;i++)DW[x*K+i]=x/PW[i]%N;for(int x=0;x<NB;x++)for(int j=0;j<J;j++)DB[x*J+j]=x/PB[j]%M;
  for(int f=0;f<6;f++)dist[f]=malloc(S*sizeof(short));que=malloc(2*S*sizeof(int)+64);stamp=malloc(S*sizeof(int));GD=malloc((size_t)6*S*sizeof(short));GQ=malloc((size_t)6*S*sizeof(int));
  if(sec==0){/* complete: rims up to rotation (circle), wheels as a sorted list, teeth any */
    int nr=0,rims[4096];for(int r=0;r<(1<<PL);r++){int least=1;if(!line)for(int k=1;k<N;k++){int q=((r>>k)|(r<<(N-k)))&((1<<N)-1);if(q<r)least=0;}if(least)rims[nr++]=r;}
    int TT=1;for(int j=0;j<J;j++)TT*=1<<M;long tot=nr*(long)TT,best=-1,cnt=0;Bd B,G;memset(&B,0,sizeof B);long ix[6]={0};
    while(1){for(int i=0;i<K;i++){B.rim[i]=rims[ix[i]/TT];int t=ix[i]%TT;for(int j=0;j<J;j++){B.T[i][j]=t%(1<<M);t/=1<<M;}}cnt++;
      tables(&B);int q=diam(obj==1,1);if(q>best){best=q;G=B;show(&B,q);}int p=0;while(p<K&&++ix[p]==tot)p++;if(p==K)break;for(int i=p-1;i>=0;i--)ix[i]=ix[i+1];}
    printf("complete %ld boards, largest %ld\n",cnt,best);return 0;}
  clock_t t0=clock();int top=-1;long looks=0;Bd B,C,G;
  while(1){rb(&B);gs=-1;int x=value(&B,0);int cs=bestA;int loc=x;double T0=1.5;long L=S>20000?6000:S>3000?12000:30000;
    for(long it=0;it<L;it++){if((double)(clock()-t0)/CLOCKS_PER_SEC>sec)goto end;double T=T0*(1-(double)it/L)+0.15;C=B;mut(&C);gs=cs;int y=value(&C,0);looks++;if(y>=x||U()<exp((y-x)/T)){B=C;x=y;cs=bestA;if(y>loc){loc=y;it=it>L/10?it-L/10:0;}if(y>top){top=y;G=C;if(obj<2){tables(&C);}show(&C,y);}}}}
  end:printf("end best %d looks %ld\n",top,looks);return 0;}
