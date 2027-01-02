// cyclically symmetric triples: R_xy=R_yz=R_zx=R on n*n. thin flag. print max b1
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static int n,thin,strong;
static int hf(unsigned m,int p,int q){
  if(thin)for(int i=0;i+1<p;i++)for(int j=0;j+1<q;j++) if((m>>(i*q+j)&1)&&(m>>(i*q+j+1)&1)&&(m>>((i+1)*q+j)&1)&&(m>>((i+1)*q+j+1)&1)) return 0;
  // flood complement with border
  unsigned full=(q*p==32)?~0u:((1u<<(p*q))-1), cm=full&~m; if(!cm)return 1;
  static unsigned border=0,nl,nr; static int init=0; if(!init){init=1;for(int i=0;i<p;i++)for(int j=0;j<q;j++){unsigned b=1u<<(i*q+j); if(!i||!j||i==p-1||j==q-1)border|=b; if(j)nl|=b; if(j<q-1)nr|=b;}}
  unsigned s=cm&border,o; do{o=s; unsigned h=s|((s&nr)<<1)|((s&nl)>>1); if(strong) s=h|(s<<q)|(s>>q); else s=h|(h<<q)|(h>>q); s&=cm;}while(s!=o); return s==cm;}
int main(int c,char**v){n=atoi(v[1]);thin=atoi(v[2]);strong=atoi(v[3]);int K=atoi(v[4]);
 long long cnt[50]={0},hfc=0; int seen[50][130]; memset(seen,0,sizeof seen);
 for(unsigned m=1;m<1u<<(n*n);m++){ if(!hf(m,n,n))continue; hfc++;
  unsigned char P[7][7][7];memset(P,0,sizeof P);int V=0;
  unsigned row[7],col[7]; for(int i=0;i<n;i++){row[i]=(m>>(i*n))&((1<<n)-1);} for(int j=0;j<n;j++){col[j]=0;for(int i=0;i<n;i++)if(row[i]>>j&1)col[j]|=1<<i;}
  // P: (x,y) in R: row[x] bit y ; (y,z): row[y] bit z; (z,x): row[z] bit x => z in col[x]
  for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(row[x]>>y&1){unsigned z=row[y]&col[x]; while(z){int k=__builtin_ctz(z);z&=z-1;P[x+1][y+1][k+1]=1;V++;}}
  if(V<12)continue; int E=0,F=0,C=0;
  for(int x=1;x<=n;x++)for(int y=1;y<=n;y++)for(int z=1;z<=n;z++)if(P[x][y][z]){int a=x<n&&P[x+1][y][z],b=y<n&&P[x][y+1][z],d=z<n&&P[x][y][z+1];E+=a+b+d; int f=a&&b&&P[x+1][y+1][z],g=a&&d&&P[x+1][y][z+1],h=b&&d&&P[x][y+1][z+1];F+=f+g+h; if(f&&g&&h&&P[x+1][y+1][z+1])C++;}
  int nc=0; int st[400][3],t; for(int x=1;x<=n;x++)for(int y=1;y<=n;y++)for(int z=1;z<=n;z++)if(P[x][y][z]==1){nc++;t=0;st[t][0]=x;st[t][1]=y;st[t++][2]=z;P[x][y][z]=2;while(t){t--;int a=st[t][0],b=st[t][1],d=st[t][2]; static int D[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}}; for(int i=0;i<6;i++){int p=a+D[i][0],q=b+D[i][1],r=d+D[i][2]; if(P[p][q][r]==1){P[p][q][r]=2;st[t][0]=p;st[t][1]=q;st[t++][2]=r;}}}}
  int b1=nc-(V-E+F-C); if(b1>=K){cnt[b1]++; if(!seen[b1][V]){seen[b1][V]=1; printf("b1=%d V=%d comps=%d F=%d m=%x\n",b1,V,nc,F,m); for(int i=0;i<n;i++){for(int j=0;j<n;j++)putchar(row[i]>>j&1?'o':'.');putchar('\n');} fflush(stdout);}}
 }
 printf("n=%d thin=%d holefree masks %lld\n",n,thin,hfc); for(int i=0;i<50;i++)if(cnt[i])printf("b1=%d: %lld\n",i,cnt[i]);}
