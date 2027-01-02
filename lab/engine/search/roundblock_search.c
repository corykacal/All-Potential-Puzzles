// Round the Block. Exact distances from the solved board. Run: roundblock_search 2 2 - 1,1 22  (blocks across, blocks down, shut streets or -, home block, table size)
// Half-moons with half-street stops. Cells are one street width; a street is 2 cells, a crossing 1 cell; a moon covers 2 cells in line.
// A moon slides one cell along its street line, or, when its middle is at a corner of the block it leans on, swings 90 degrees about that corner.
// usage: moon_cells4 nx ny shut|- bx,by,bx,by log2cap   exact distances, two kinds. All stops of one picked-up moon form one group; each level is gather into groups, then scatter.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef uint64_t u64; typedef uint32_t u32; typedef struct{int c0,c1,f,street;}P; // f: 0 leans N,1 leans S (horizontal); 2 leans W,3 leans E (vertical)
static int nx,ny,W,H,cellid[40][40],NC=0,N=0; static P pos[200]; static int at[40][40][4]; static u64 occ[200]; static int adj[200][6],na[200]; static u64 need[200][6];
static int streetOf[40][40],shut[64];
static inline u64 hsh(u64 x){x^=x>>31;x*=0x9E3779B97F4A7C15ULL;x^=x>>29;x*=0xBF58476D1CE4E5B9ULL;x^=x>>32;return x;}
static u64 cap;
static int blockAt(int x,int y){ return x>=0&&y>=0&&x<W&&y<H&&x%3&&y%3; }
int main(int c,char**v){ nx=atoi(v[1]);ny=atoi(v[2]);W=3*nx+1;H=3*ny+1; memset(at,-1,sizeof at); memset(cellid,-1,sizeof cellid);
 if(v[3][0]!='-'){char*p=strtok(strdup(v[3]),",");while(p){shut[atoi(p)]=1;p=strtok(0,",");}}
 int S=0; memset(streetOf,-1,sizeof streetOf); for(int j=0;j<=ny;j++)for(int i=0;i<nx;i++){streetOf[3*i+1][3*j]=streetOf[3*i+2][3*j]=S++;} for(int j=0;j<ny;j++)for(int i=0;i<=nx;i++){streetOf[3*i][3*j+1]=streetOf[3*i][3*j+2]=S++;}
 for(int y=0;y<H;y++)for(int x=0;x<W;x++) if(!blockAt(x,y)&&!(streetOf[x][y]>=0&&shut[streetOf[x][y]]))cellid[x][y]=NC++;
 #define FREE(x,y) ((x)>=0&&(y)>=0&&(x)<W&&(y)<H&&cellid[x][y]>=0)
 for(int y=0;y<H;y+=3)for(int x=0;x+1<W;x++)if(FREE(x,y)&&FREE(x+1,y))for(int f=0;f<2;f++){int by=f?y+1:y-1; if(blockAt(x,by)||blockAt(x+1,by)){at[x][y][f]=N;pos[N]=(P){cellid[x][y],cellid[x+1][y],f,(x%3==1)?streetOf[x][y]:-1};occ[N]=1ULL<<pos[N].c0|1ULL<<pos[N].c1;N++;}}
 for(int x=0;x<W;x+=3)for(int y=0;y+1<H;y++)if(FREE(x,y)&&FREE(x,y+1))for(int f=2;f<4;f++){int bx=f==3?x+1:x-1; if(blockAt(bx,y)||blockAt(bx,y+1)){at[x][y][f]=N;pos[N]=(P){cellid[x][y],cellid[x][y+1],f,(y%3==1)?streetOf[x][y]:-1};occ[N]=1ULL<<pos[N].c0|1ULL<<pos[N].c1;N++;}}
 #define LK(a,b) do{int A=(a),B=(b); if(A>=0&&B>=0){adj[A][na[A]++]=B;adj[B][na[B]++]=A;}}while(0)
 for(int y=0;y<H;y+=3)for(int x=0;x+2<W;x++)for(int f=0;f<2;f++)LK(at[x][y][f],at[x+1][y][f]);
 for(int x=0;x<W;x+=3)for(int y=0;y+2<H;y++)for(int f=2;f<4;f++)LK(at[x][y][f],at[x][y+1][f]);
 // swings at crossing (X,Y): about each of the four block corners
 for(int Y=0;Y<H;Y+=3)for(int X=0;X<W;X+=3){
   if(X>0&&Y>0)LK(at[X-1][Y][0],at[X][Y-1][2]);      // block up-left
   if(X+1<W&&Y>0)LK(at[X][Y][0],at[X][Y-1][3]);      // block up-right
   if(X>0&&Y+1<H)LK(at[X-1][Y][1],at[X][Y][2]);      // block down-left
   if(X+1<W&&Y+1<H)LK(at[X][Y][1],at[X][Y][3]); }    // block down-right
 printf("streets %d cells %d moon places (incl. half steps) %d\n",S,NC,N);
 u64 g=0; char*p=strtok(strdup(v[4]),","); int m=0; while(p){int bx=atoi(p);p=strtok(0,",");int by=atoi(p);p=strtok(0,","); int a[4]={at[3*bx+1][3*by][1],at[3*bx+1][3*by+3][0],at[3*bx][3*by+1][3],at[3*bx+3][3*by+1][2]}; for(int i=0;i<4;i++){if(a[i]<0){printf("bad flower\n");return 1;}g|=1ULL<<a[i];m++;}}


 typedef unsigned __int128 u128; cap=1ULL<<atoi(v[5]); clock_t t0=clock(); size_t qt=0,qh=0;
 #define SEC ((double)(clock()-t0)/CLOCKS_PER_SEC)
 u32*ht=malloc(4*cap); memset(ht,255,4*cap); size_t mx=cap*3/5; u64*q=malloc(8*mx);
 #define FIND(k,i) for(i=hsh(k)&(cap-1);ht[i]!=0xffffffffu&&q[ht[i]]!=(k);i=(i+1)&(cap-1));
 u64 i0; FIND(g,i0); ht[i0]=0; q[qt++]=g;
 while(qh<qt){u64 s=q[qh++]; u64 oc=0; for(u64 r=s;r;r&=r-1)oc|=occ[__builtin_ctzll(r)]; u64 nk[40]; int n=0; // single steps are enough to list every shape
  for(u64 r=s;r;r&=r-1){int i=__builtin_ctzll(r); u64 o=oc&~occ[i]; for(int e=0;e<na[i];e++){int w=adj[i][e]; if(occ[w]&o)continue; nk[n]=(s&~(1ULL<<i))|1ULL<<w; __builtin_prefetch(&ht[hsh(nk[n])&(cap-1)]); n++; }}
  for(int z=0;z<n;z++){u64 h; FIND(nk[z],h); if(ht[h]==0xffffffffu){ if(qt>=mx){printf("FULL\n");return 0;} ht[h]=qt; q[qt++]=nk[z];}}}
 printf("%zu shapes %.1f s\n",qt,SEC); fflush(stdout);
 // groups: a shape without one moon, plus the connected set of places that moon can reach. Named by its lowest place.
 u32*CL=malloc(4*8*qt); uint8_t*SL=malloc(8*qt); u32 ng=0; u64*rp=malloc(8*8*(size_t)256);
 for(size_t c=0;c<qt;c++){u64 s=q[c]; u64 oc=0; for(u64 r=s;r;r&=r-1)oc|=occ[__builtin_ctzll(r)]; int sl=0; for(u64 r=s;r;r&=r-1,sl++){int i=__builtin_ctzll(r); u64 o=oc&~occ[i],seen=1ULL<<i; int st[64],sp=0; st[sp++]=i; while(sp){int u=st[--sp]; for(int e=0;e<na[u];e++){int w=adj[u][e]; if(seen>>w&1||occ[w]&o)continue; seen|=1ULL<<w; st[sp++]=w;}} int lo=__builtin_ctzll(seen); if(lo==i)CL[8*c+sl]=ng++; else {CL[8*c+sl]=0x80000000u|lo;} }}
 printf("%u groups %.1f s\n",ng,SEC); fflush(stdout);
 enum{BL=32}; for(size_t c0=0;c0<qt;c0+=BL){ u64 k[BL*8]; size_t w[BL*8]; int n=0; for(size_t c=c0;c<qt&&c<c0+BL;c++){u64 s=q[c]; int sl=0; for(u64 r=s;r;r&=r-1,sl++){u32 x=CL[8*c+sl]; if(x>>31){int i=__builtin_ctzll(r),lo=x&255; k[n]=(s&~(1ULL<<i))|1ULL<<lo; w[n]=8*c+sl; __builtin_prefetch(&ht[hsh(k[n])&(cap-1)]); n++; }}}
   for(int z=0;z<n;z++){u64 h; FIND(k[z],h); size_t rc=ht[h]; u64 df=k[z]&~q[w[z]/8]; int lo=__builtin_ctzll(df); int j=__builtin_popcountll(k[z]&((1ULL<<lo)-1)); CL[w[z]]=CL[8*rc+j]; if(CL[w[z]]>>31){printf("bad group\n");return 1;} } }
 free(ht); (void)SL; free(SL); free(rp); printf("linked %.1f s\n",SEC); fflush(stdout);
 if(c>6&&v[6][0]=='o'){ // one kind: plain distances
  u64 pk=0; for(int i=0;i<N;i++)if(pos[i].street>=0)pk|=1ULL<<i; uint8_t*D=malloc(qt),*A=malloc(ng); memset(D,255,qt);memset(A,0,ng); D[0]=0; u64 nn=0,sm=0; int far=0; printf("one kind, parked positions per move:");
  for(int d=0;;d++){ u64 cn=0,cp=0; for(size_t i=0;i<qt;i++)if(D[i]==d){cn++;cp+=!(q[i]&~pk);for(int z=0;z<8;z++)A[CL[8*i+z]]=1;} if(!cn)break; if(cp)far=d; nn+=cp;sm+=cp*d; printf(" %llu",(unsigned long long)cp); for(size_t i=0;i<qt;i++)if(D[i]==255)for(int z=0;z<8;z++)if(A[CL[8*i+z]]){D[i]=d+1;break;} }
  printf("\nparked %llu farthest %d mean %.2f %.1f s\n",(unsigned long long)nn,far,(double)sm/nn,SEC); return 0; }
 int pat[70],pi[256],np=0; memset(pi,-1,sizeof pi); for(int a=0;a<256;a++)if(__builtin_popcount(a)==4){pi[a]=np;pat[np++]=a;}
 static u128 UP[8][9][256],DN[8][9][256]; for(int i=0;i<8;i++){ int mp[72],iv[72]; for(int a=0;a<72;a++)mp[a]=iv[a]=-1; for(int a=0;a<70;a++){int b=pat[a]; int n=(b&((1<<i)-1))|((b>>(i+1))<<i)|((b>>i&1)<<7); mp[a]=pi[n]; iv[pi[n]]=a;}
   for(int k=0;k<9;k++)for(int b=0;b<256;b++){u128 o=0,y=0; for(int z=0;z<8;z++)if(b>>z&1&&8*k+z<70){o|=(u128)1<<mp[8*k+z];y|=(u128)1<<iv[8*k+z];} UP[i][k][b]=o;DN[i][k][b]=y;}}
 u64 park=0; for(int i=0;i<N;i++)if(pos[i].street>=0)park|=1ULL<<i;
 u128*V=calloc(qt,16),*F=calloc(qt,16),*G=calloc(ng,16); const u128 ALL=(((u128)1)<<70)-1;
 int g0=0; { int sl=0; u64 A=0; int a4[4]; char*z=strdup(v[4]); int bx=atoi(strtok(z,",")),by=atoi(strtok(0,",")); a4[0]=at[3*bx+1][3*by][1];a4[1]=at[3*bx+1][3*by+3][0];a4[2]=at[3*bx][3*by+1][3];a4[3]=at[3*bx+3][3*by+1][2]; for(int i=0;i<4;i++)A|=1ULL<<a4[i]; for(u64 r=g;r;r&=r-1,sl++)if(A>>__builtin_ctzll(r)&1)g0|=1<<sl; }
 F[0]=V[0]=(u128)1<<pi[g0];
 #define PC(x) (__builtin_popcountll((u64)(x))+__builtin_popcountll((u64)((x)>>64)))
 u64 tot=0,ptot=0,last=0,sum=0; int d=0,pd=0; u64 fs=0; int fb=0; printf("parked positions per move:");
 for(;;d++){ u64 cn=0,cp=0; memset(G,0,16*(size_t)ng);
  for(size_t c=0;c<qt;c++){ u128 f=F[c]; if(c+8<qt&&F[c+8])for(int z=0;z<8;z++)__builtin_prefetch(&G[CL[8*(c+8)+z]],1); if(!f)continue; int k=PC(f); cn+=k; if(!(q[c]&~park)){cp+=k; if(pd<d||!fs){fs=q[c]; u64 lo=(u64)f; fb=pat[lo?__builtin_ctzll(lo):64+__builtin_ctzll((u64)(f>>64))];pd=d;}}
    for(int z=0;z<8;z++){u128 y=0,ff=f; for(int k2=0;ff;k2++,ff>>=8){int b=(int)(ff&255); if(b)y|=UP[z][k2][b];} G[CL[8*c+z]]|=y;} }
  if(!cn)break; tot+=cn;ptot+=cp;sum+=cp*d; if(cp)last=cp; printf(" %llu",(unsigned long long)cp); fflush(stdout); if(SEC>57){printf(" TIME LIMIT\n");break;}
  for(size_t c=0;c<qt;c++){ if(c+8<qt&&V[c+8]!=ALL)for(int z=0;z<8;z++)__builtin_prefetch(&G[CL[8*(c+8)+z]]); if(V[c]==ALL){F[c]=0;continue;} u128 x=0; for(int z=0;z<8;z++){u128 ff=G[CL[8*c+z]]; for(int k2=0;ff;k2++,ff>>=8){int b=(int)(ff&255); if(b)x|=DN[z][k2][b];}} F[c]=x&~V[c]; V[c]|=F[c]; } }
 printf("\ncell states %llu, parked positions %llu, farthest parked %d moves (%llu of them), mean %.2f, %.1f s\n",(unsigned long long)tot,(unsigned long long)ptot,pd,(unsigned long long)last,(double)sum/ptot,SEC);
 printf("one farthest start (street:leans:kind):"); int sl=0; const char*nm="NSWE"; for(u64 r=fs;r;r&=r-1,sl++){int z=__builtin_ctzll(r); printf(" %d:%c:%c",pos[z].street,nm[pos[z].f],(fb>>sl&1)?'R':'P');} printf("\n"); }
