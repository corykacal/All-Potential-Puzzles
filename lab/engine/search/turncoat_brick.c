// Turncoat. Hinge and brick geometry used by turncoat_check.c. Run: included, not run
// Edge-hinged chain of n cubes (box BX x BY x BZ). Count hinge settings (0/90/180 each) whose result is again the full box.
// Keep chains with exactly two box states A (start, rough) and B (goal, smooth). Report how different the outsides are.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
static uint64_t rs=0x9876543ULL; static inline uint32_t rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs>>32;}
typedef struct{int m[3][3];int t[3];}T; static void mul(const T*a,const T*b,T*c){ for(int i=0;i<3;i++){for(int j=0;j<3;j++){c->m[i][j]=0;for(int k=0;k<3;k++)c->m[i][j]+=a->m[i][k]*b->m[k][j];} c->t[i]=a->t[i];for(int k=0;k<3;k++)c->t[i]+=a->m[i][k]*b->t[k];}}
static T rotAbout(int axis,int dir,const int p[3]){ T r; memset(&r,0,sizeof r); int a=axis,b=(axis+1)%3,c=(axis+2)%3; r.m[a][a]=1; r.m[b][c]=-dir; r.m[c][b]=dir; for(int i=0;i<3;i++){r.t[i]=p[i];for(int k=0;k<3;k++)r.t[i]-=r.m[i][k]*p[k];} return r; }
static int BD[3],n; static int cell[64][3]; static int path[64]; static int C[64][3]; // doubled centres (odd numbers)
static T id1; static T R[64][3]; static int idx(int x,int y,int z){return x+BD[0]*(y+BD[1]*z);}
static int hampath(){ // random Hamiltonian path by randomized DFS w/ restarts
  for(int tr=0;tr<200;tr++){ int used=0; int cur=rn()%n; path[0]=cur; used|=1<<cur; int d=1; while(d<n){ int opt[6],m=0; int x=cur%BD[0],y=(cur/BD[0])%BD[1],z=cur/BD[0]/BD[1]; int q[6][3]={{x+1,y,z},{x-1,y,z},{x,y+1,z},{x,y-1,z},{x,y,z+1},{x,y,z-1}}; for(int k=0;k<6;k++)if(q[k][0]>=0&&q[k][0]<BD[0]&&q[k][1]>=0&&q[k][1]<BD[1]&&q[k][2]>=0&&q[k][2]<BD[2]){int j=idx(q[k][0],q[k][1],q[k][2]); if(!(used>>j&1))opt[m++]=j;} if(!m)break; cur=opt[rn()%m]; path[d++]=cur; used|=1<<cur; } if(d==n)return 1; } return 0; }
static long nodes,sol; static T tr[64]; static int pos[64][3]; static int ang[64]; static int solAng[8][64]; static long near1; 
static void rec(int d){ nodes++; if(sol>6) return; if(d==n){ if(sol<8)memcpy(solAng[sol],ang,sizeof ang); sol++; return;} 
  for(int a=0;a<3;a++){ mul(&tr[d-1],&R[d][a],&tr[d]); for(int i=0;i<3;i++){pos[d][i]=tr[d].t[i];for(int k=0;k<3;k++)pos[d][i]+=tr[d].m[i][k]*C[d][k];} int ok=1; for(int j=0;j<d&&ok;j++)if(pos[j][0]==pos[d][0]&&pos[j][1]==pos[d][1]&&pos[j][2]==pos[d][2])ok=0; if(!ok)continue; // bounding box must fit in some orientation of the box
    int e[3]; for(int k=0;k<3;k++){int mn=99,mx=-99;for(int j=0;j<=d;j++){if(pos[j][k]<mn)mn=pos[j][k];if(pos[j][k]>mx)mx=pos[j][k];} e[k]=(mx-mn)/2+1;} for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)if(e[j]<e[i]){int t=e[i];e[i]=e[j];e[j]=t;} int b[3]={BD[0],BD[1],BD[2]}; for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)if(b[j]<b[i]){int t=b[i];b[i]=b[j];b[j]=t;} if(e[0]>b[0]||e[1]>b[1]||e[2]>b[2])continue; if(d==n-2) near1++; ang[d]=a; rec(d+1);} }
static uint64_t outside(const int*A){ // bitmask of local faces outside for a solution (n<=10 uses 60 bits; use 128 for 12)
  return 0; }
static unsigned __int128 outmask(const int*A){ T t=id1; T tt[64]; tt[0]=id1; int ps[64][3]; for(int d=0;d<n;d++){ if(d){mul(&tt[d-1],&R[d][A[d]],&tt[d]);} for(int i=0;i<3;i++){ps[d][i]=tt[d].t[i];for(int k=0;k<3;k++)ps[d][i]+=tt[d].m[i][k]*C[d][k];} } (void)t; unsigned __int128 m=0; for(int d=0;d<n;d++)for(int k=0;k<3;k++)for(int s=0;s<2;s++){ int nb[3]; for(int a=0;a<3;a++)nb[a]=ps[d][a]+2*tt[d].m[a][k]*(s?-1:1); int hit=0; for(int j=0;j<n;j++)if(ps[j][0]==nb[0]&&ps[j][1]==nb[1]&&ps[j][2]==nb[2])hit=1; if(!hit)m|=(unsigned __int128)1<<(6*d+2*k+s);} return m; }
static int pc(unsigned __int128 m){return __builtin_popcountll((uint64_t)m)+__builtin_popcountll((uint64_t)(m>>64));}
int main(int c,char**v){ BD[0]=atoi(v[1]);BD[1]=atoi(v[2]);BD[2]=atoi(v[3]);n=BD[0]*BD[1]*BD[2]; double tmax=atof(v[4]); rs^=strtoull(v[5],0,10)*0x9E3779B97F4A7C15ULL; memset(&id1,0,sizeof id1);for(int i=0;i<3;i++)id1.m[i][i]=1; clock_t t0=clock(); long ch=0; long hist[9]={0}; int best=0; double sumnodes=0; long two=0; long hid[129]={0};
  while((double)(clock()-t0)/CLOCKS_PER_SEC<tmax){ if(!hampath())continue; ch++; for(int i=0;i<n;i++){int j=path[i];C[i][0]=2*(j%BD[0])+1;C[i][1]=2*((j/BD[0])%BD[1])+1;C[i][2]=2*(j/BD[0]/BD[1])+1;} int code[64];
    for(int i=1;i<n;i++){ int nx=-1; for(int k=0;k<3;k++)if(C[i][k]!=C[i-1][k])nx=k; int w=rn()&3; code[i]=w; int e=(nx+1+(w&1))%3,f=3-nx-e; int o=(w>>1)?-1:1; int p[3]={C[i][0],C[i][1],C[i][2]}; p[nx]=(C[i][nx]+C[i-1][nx])/2; p[f]=C[i][f]+o; int dir=1; for(int dd=-1;dd<=1;dd+=2){T r=rotAbout(e,dd,p); int q=r.t[f];for(int k=0;k<3;k++)q+=r.m[f][k]*C[i][k]; if((C[i][f]-p[f])*(q-p[f])<0)dir=dd;} R[i][0]=id1; R[i][1]=rotAbout(e,dir,p); mul(&R[i][1],&R[i][1],&R[i][2]); }
    nodes=0;sol=0;near1=0; tr[0]=id1; for(int k=0;k<3;k++)pos[0][k]=C[0][k]; rec(1); hist[sol>7?8:sol]++; sumnodes+=nodes; if(sol==2){ two++; unsigned __int128 A=outmask(solAng[0]),B=outmask(solAng[1]); int rough=pc(A&~B); hid[rough]++; if(rough>best){best=rough; printf("two-state chain: start faces outside %d, of which hidden in the other brick %d | hinges to change:",pc(A),rough); int q=0; for(int i=1;i<n;i++){q+=solAng[1][i]!=solAng[0][i];} printf(" %d of %d | search nodes %ld near %ld\n",q,n-1,nodes,near1); fflush(stdout);} } }
  printf("box %dx%dx%d chains %ld | number with k box states: ",BD[0],BD[1],BD[2],ch); for(int i=0;i<9;i++)printf("%d:%ld ",i,hist[i]); printf("| mean search nodes %.0f\nrough-face histogram for two-state chains:",sumnodes/ch); for(int i=0;i<60;i++)if(hid[i])printf(" %d:%ld",i,hid[i]); printf("\n"); }
