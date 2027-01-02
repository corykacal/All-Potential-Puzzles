#include "herd.h"
#include <time.h>
static int rn(int n){return rand()%n;}
static int ok(const Board*b){ for(int i=0;i<3;i++) for(int j=i+1;j<3;j++) if(b->s[i]==b->s[j]) return 0; St s; startst(b,&s); int x[3],y[3]; for(int i=0;i<3;i++)x[i]=s.x[i],y[i]=s.y[i];
  for(int i=0;i<3;i++)for(int j=i+1;j<3;j++) if(hit(i,j,x,y)) return 0; 
  for(int i=0;i<3;i++) for(int j=0;j<3;j++) if(i!=j&&link_(x,y,i,j)) return 0; return 1;}
static int edges(const Board*b){int n=0; for(int c=0;c<b->C;c++)for(int r=0;r<b->R;r++) n+=b->h[c][r]+b->v[c][r]; return n;}
int main(int ac,char**av){ int C=atoi(av[1]),R=atoi(av[2]),riv=atoi(av[3]),secs=atoi(av[4]); srand(atoi(av[5])); int cross=atoi(av[6]); load(); time_t t0=time(0); double top=-1;
  while(time(0)-t0<secs){ Board b; memset(&b,0,sizeof b); b.C=C;b.R=R;b.riv=riv; 
    int rows[2]; rows[0]=rn(R); do rows[1]=rn(R); while(rows[1]==rows[0]);
    for(int c=0;c<riv-1;c++)for(int r=0;r<R;r++) b.h[c][r]=rn(2); for(int c=0;c<riv;c++)for(int r=0;r<R-1;r++) b.v[c][r]=rn(2);
    for(int k=0;k<cross;k++) for(int c=riv-1;c<C-1;c++) b.h[c][rows[k]]=1;
    for(int i=0;i<3;i++) b.s[i]=rn(riv)*8+rn(R); double cur=-1e9; int stall=0;
    while(stall<1500&&time(0)-t0<secs){ Board n=b; int k=1+rn(3); while(k--){ int w=rn(10); if(w<4) n.h[rn(riv-1)][rn(R)]^=1; else if(w<8) n.v[rn(riv)][rn(R-1)]^=1; else n.s[rn(3)]=rn(riv)*8+rn(R);} 
      if(!ok(&n)){stall++;continue;} int g; int L=bfs(&n,0,&g); if(L<0){stall++; if(cur<-1e8) b=n; continue;}
      // count tilts on the route where a turn is a choice, and one-body-at-a-time use
      double sc=L-0.15*edges(&n); if(sc>=cur){ if(sc>cur)stall=0; else stall++; cur=sc; b=n;} else stall++; }
    if(cur>top||cur>atof(av[7])){ if(cur>top)top=cur; int g,L=bfs(&b,1,&g); printf("%.2f %d st%d e%d | ",cur,L,nst,edges(&b)); for(int r=0;r<R;r++){for(int c=0;c<C-1;c++)printf("%d",b.h[c][r]);printf(",");} printf(" "); for(int r=0;r<R-1;r++){for(int c=0;c<C;c++)printf("%d",b.v[c][r]);printf(",");} printf(" %d %d %d\n",b.s[0],b.s[1],b.s[2]); fflush(stdout);} }
}
