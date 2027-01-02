#include "herd.h"
#include <time.h>
static int rn(int n){return rand()%n;}
static int edges(const Board*b){int n=0; for(int c=0;c<b->C;c++)for(int r=0;r<b->R;r++) n+=b->h[c][r]+b->v[c][r]; return n;}
static int stok(const Board*b){ St s; startst(b,&s); int x[3],y[3]; for(int i=0;i<3;i++)x[i]=s.x[i],y[i]=s.y[i];
  for(int i=0;i<3;i++)for(int j=i+1;j<3;j++) if(hit(i,j,x,y)||(x[i]==x[j]&&y[i]==y[j])) return 0; return 1;}
// search all tilts from everywhere reachable, no end states; then the shortest safe word that sends every state to one place
static int nall; 
static int graph(const Board*b){stamp++; St s; startst(b,&s); int nw; find(&s,&nw,0); q[0]=s; nst=1; for(int a=0;a<nst;a++) for(int d=0;d<4;d++){ s=q[a]; if(tilt(b,&s,d,0)){nx_[a][d]=-2;continue;} int id=find(&s,&nw,nst); if(nw){ if(nst>=3000) return 0; q[nst++]=s;} nx_[a][d]=id;} return 1;}
static int cur[9][3000],cn[9]; static int seen_[3000],sst=0; static int bestL,bestS; static char bestW[10],W[10];
static int ds[3000],qq[3000];
static int depthfrom(const Board*b,int a){ for(int i=0;i<nst;i++)ds[i]=-1; int h=0,t=0; qq[t++]=a; ds[a]=0; while(h<t){int u=qq[h++]; if(won(b,&q[u])) return ds[u]; for(int d=0;d<4;d++){int v=nx_[u][d]; if(v>=0&&ds[v]<0){ds[v]=ds[u]+1;qq[t++]=v;}}} return -1;}
static void words(const Board*b,int k,int K){ if(cn[k]==1){ int a=cur[k][0]; int L=depthfrom(b,a); if(L>bestL){bestL=L;bestS=a;memcpy(bestW,W,10);bestW[k]=0;} return;} if(k==K) return;
  for(int d=0;d<4;d++){ sst++; int m=0,bad=0; for(int i=0;i<cn[k];i++){int v=nx_[cur[k][i]][d]; if(v<0){bad=1;break;} if(seen_[v]!=sst){seen_[v]=sst;cur[k+1][m++]=v;}} if(bad) continue; if(k&&m==cn[k]&&"RLUD"[d]==W[k-1]) continue; cn[k+1]=m; W[k]="RLUD"[d]; words(b,k+1,K);} }
// with halfway stops allowed
static int lazyL(const Board*b,int s0,int cap){ St s=q[s0]; stamp++; int nw; static St qz[MS]; static int dz[MS]; int n=1; qz[0]=s; dz[0]=0; find(&s,&nw,0); for(int a=0;a<n;a++){ if(won(b,&qz[a])) return dz[a]; for(int d=0;d<4;d++) for(int t=1;t<=6;t++){ s=qz[a]; if(tilt(b,&s,d,t*P)) break; find(&s,&nw,n); if(nw){ if(n>=MS) return -1; qz[n]=s; dz[n++]=dz[a]+1;} } } return -1;}
int main(int ac,char**av){ int C=atoi(av[1]),R=atoi(av[2]),riv=atoi(av[3]),secs=atoi(av[4]); srand(atoi(av[5])); int cross=atoi(av[6]); int Lmin=atoi(av[7]),Lmax=atoi(av[8]),K=atoi(av[9]); load(); time_t t0=time(0);
  while(time(0)-t0<secs){ Board b; memset(&b,0,sizeof b); b.C=C;b.R=R;b.riv=riv; int rows[2]; rows[0]=rn(R); do rows[1]=rn(R); while(rows[1]==rows[0]);
    for(int c=0;c<riv-1;c++)for(int r=0;r<R;r++) b.h[c][r]=rn(2); for(int c=0;c<riv;c++)for(int r=0;r<R-1;r++) b.v[c][r]=rn(2);
    for(int k=0;k<cross;k++) for(int c=riv-1;c<C-1;c++) b.h[c][rows[k]]=1;
    double cu=-1e9; int stall=0; int fL=0; Board keep; char kw[10]="";
    while(stall<700&&time(0)-t0<secs){ Board n=b; int k=1+rn(3); while(k--){ int w=rn(8); if(w<4) n.h[rn(riv-1)][rn(R)]^=1; else n.v[rn(riv)][rn(R-1)]^=1; } 
      int g=0; for(int t=0;t<12&&!g;t++){ for(int i=0;i<3;i++) n.s[i]=rn(riv)*8+rn(R); g=stok(&n);} if(!g){stall++;continue;}
      if(!graph(&n)||nst<8){stall++;continue;} bestL=-1; cn[0]=nst; for(int i=0;i<nst;i++)cur[0][i]=i; words(&n,0,K);
      if(bestL<0){stall++; if(cu<-1e8){b=n;} continue;}
      St z=q[bestS]; for(int i=0;i<3;i++) if(z.x[i]%P||z.y[i]%P) bestL=0; 
      double sc=(bestL>Lmax?2*Lmax-bestL:bestL)-0.2*edges(&n)-.3*strlen(bestW); if(sc>=cu){ if(sc>cu)stall=0; else stall++; cu=sc; for(int i=0;i<3;i++) n.s[i]=(z.x[i]/P)*8+z.y[i]/P; b=n; fL=bestL; strcpy(kw,bestW);} else stall++; }
    if(cu>-1e8) fprintf(stderr,"cu %.1f L%d st%d %s\n",cu,fL,nst,kw); if(fL>=Lmin){ int g,L=bfs(&b,1,&g); St s; int lz; q[0]=q[0]; lz=lazyL(&b,0,0); int off=0; for(int a=g;a>0;a=par[a]) for(int i=0;i<3;i++) if(q[a].x[i]%P||q[a].y[i]%P){off++;break;}
      printf("L%d lazy%d st%d e%d off%d reset %s | ",L,lz,nst,edges(&b),off,kw); for(int r=0;r<R;r++){for(int c=0;c<C-1;c++)printf("%d",b.h[c][r]);printf(",");} printf(" "); for(int r=0;r<R-1;r++){for(int c=0;c<C;c++)printf("%d",b.v[c][r]);printf(",");} printf(" %d %d %d ",b.s[0],b.s[1],b.s[2]); char rt[200]; int m=L; rt[m]=0; for(int a=g;a>0;a=par[a]) rt[--m]="RLUD"[pd[a]]; printf("%s\n",rt); fflush(stdout);} }
}
