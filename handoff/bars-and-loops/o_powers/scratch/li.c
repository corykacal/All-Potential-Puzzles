// low index search for  G~ = < b, r0, r1 | involutions, (b r_t)^3 for t in T, optional (r0r1)^n >, r_t = (r1 r0)^t r0
// generators 0=b,1=r0,2=r1, all involutions.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 80
#define MAXL 400
static int N,nrel; static int rel[40][MAXL],len[40];
// rotations grouped by first generator
static int *rot[3][4000]; static int rotlen[3][4000]; static int nrot[3];
static signed char tab[MAXN][3]; static int ncos;
static int stk[MAXN*3*2][2]; static int sp;
static long nodes,found,foundnon; static long perN[MAXN];
static int T[10],nT,nper; static int minN;
static void addrel(int *w,int L){ memcpy(rel[nrel],w,L*sizeof(int)); len[nrel]=L;
  // distinct rotations
  for(int s=0;s<L;s++){ int dup=0; for(int s2=0;s2<s&&!dup;s2++){ int k; for(k=0;k<L;k++) if(w[(s+k)%L]!=w[(s2+k)%L]) break; if(k==L) dup=1; } if(dup) break;
    int *r=malloc(L*sizeof(int)); for(int k=0;k<L;k++) r[k]=w[(s+k)%L]; int g=r[0]; rot[g][nrot[g]]=r; rotlen[g][nrot[g]]=L; nrot[g]++; }
  nrel++; }
static inline int setedge(int p,int g,int q){ // returns 0 on conflict
  if(tab[p][g]>=0) return tab[p][g]==q; if(tab[q][g]>=0) return 0;
  tab[p][g]=q; tab[q][g]=p; stk[sp][0]=p; stk[sp][1]=g; sp++; return 1; }
static int propagate(int from){ // process deductions from stack index
  for(int i=from;i<sp;i++){ int p=stk[i][0],g=stk[i][1]; int q=tab[p][g];
    for(int side=0;side<2;side++){ int a= side?q:p; if(side&&q==p) break;
      for(int k=0;k<nrot[g];k++){ int *w=rot[g][k]; int L=rotlen[g][k];
        int f=a,fi=0; while(fi<L){ int t=tab[f][w[fi]]; if(t<0) break; f=t; fi++; }
        if(fi==L){ if(f!=a) return 0; continue; }
        int b=a,bi=L; while(bi>fi){ int t=tab[b][w[bi-1]]; if(t<0) break; b=t; bi--; }
        if(bi==fi){ if(f!=b) return 0; continue; }
        if(bi==fi+1){ if(!setedge(f,w[fi],b)) return 0; }
      } } }
  return 1; }
static int canon(){ // is table lexicographically minimal among rebasings? compares as far as defined
  static int num[MAXN],inv[MAXN];
  for(int s=1;s<ncos;s++){ for(int i=0;i<ncos;i++) num[i]=-1; int c=0; num[s]=c; inv[c]=s; c++; int dec=0;
    for(int i=0;i<ncos&&!dec;i++){ if(i>=c) break; for(int g=0;g<3;g++){ int o=tab[i][g]; int y=tab[inv[i]][g]; if(o<0||y<0){dec=1;break;} if(num[y]<0){ num[y]=c; inv[c]=y; c++; } int z=num[y]; if(z<o) return 0; if(z>o){dec=1;break;} } } }
  return 1; }
static int ordX(){ // lcm of cycle lengths of X = r1 r0 
  long l=1; static char v[MAXN]; memset(v,0,ncos); for(int i=0;i<ncos;i++) if(!v[i]){ int c=0,j=i; do{ v[j]=1; j=tab[tab[j][1]][2]; c++; }while(j!=i); long a=l,b=c; while(b){long t=a%b;a=b;b=t;} l=l/a*c; } return l>2000000000?-1:(int)l; }
static void report(){ perN[ncos]++; found++; 
  // nonabelian image of <X,Y>?  commuting iff b r_2 has order 3 on all points (D(2)=1)
  int non=0; for(int i=0;i<ncos&&!non;i++){ int j=i; for(int k=0;k<3;k++){ int w[4]={2,1,2,0}; for(int m=0;m<4;m++) j=tab[j][w[m]]; } if(j!=i) non=1; }
  if(non){ foundnon++; printf("N=%d ordX=%d b=",ncos,ordX()); for(int i=0;i<ncos;i++)printf("%d,",tab[i][0]); printf(" r0="); for(int i=0;i<ncos;i++)printf("%d,",tab[i][1]); printf(" r1="); for(int i=0;i<ncos;i++)printf("%d,",tab[i][2]); printf("\n"); fflush(stdout);} }
static void dfs(int p,int g){ nodes++;
  while(p<ncos){ if(tab[p][g]<0) break; g++; if(g==3){g=0;p++;} }
  if(p==ncos){ report(); return; }
  int base=sp; int save=ncos;
  for(int q=p;q<=ncos&&q<N;q++){ int isnew=(q==save); if(q>save) break; if(!isnew && tab[q][g]>=0) continue;
    if(isnew){ ncos=save+1; tab[q][0]=tab[q][1]=tab[q][2]=-1; }
    if(setedge(p,g,q) && propagate(base) && canon()) dfs(p,g);
    while(sp>base){ sp--; int a=stk[sp][0],h=stk[sp][1]; int b=tab[a][h]; tab[a][h]=-1; tab[b][h]=-1; }
    ncos=save; if(isnew) break; }
}
int main(int argc,char**argv){ // li N n t1 t2 ...   n=0 for no exponent relation
  N=atoi(argv[1]); nper=atoi(argv[2]); for(int i=3;i<argc;i++) T[nT++]=atoi(argv[i]);
  for(int i=0;i<nT;i++){ int t=T[i]; int w[MAXL],L=0; for(int k=0;k<3;k++){ w[L++]=0; if(t==0) w[L++]=1; else { for(int m=0;m<t-1;m++){w[L++]=2;w[L++]=1;} w[L++]=2; } } addrel(w,L); }
  if(nper){ int w[MAXL],L=0; for(int i=0;i<nper;i++){w[L++]=1;w[L++]=2;} addrel(w,L); }
  ncos=1; tab[0][0]=tab[0][1]=tab[0][2]=-1; dfs(0,0);
  printf("N<=%d n=%d nodes %ld transitive %ld noncommuting %ld :",N,nper,nodes,found,foundnon); for(int i=1;i<=N;i++) if(perN[i]) printf(" %d:%ld",i,perN[i]); printf("\n"); }
