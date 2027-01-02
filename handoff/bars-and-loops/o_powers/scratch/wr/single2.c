// search transitive pairs (x,y) on m sheets; charges n_A,n_B,n_C (solve mod p); separated supports
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define P 1000003LL
static long long pw(long long a,long long e){long long r=1;a%=P;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}
int m,G; int x[16],y[16],z[16],xi[16],yi[16]; int cx[16],cy[16],cz[16];
long cnt=0,ok=0,found=0;
static int cyc(int*f,int*c,int base){int k=0;for(int i=0;i<m;i++)c[i]=-1;for(int i=0;i<m;i++)if(c[i]<0){int j=i;do{c[j]=base+k;j=f[j];}while(j!=i);k++;}return k;}
static int trans(void){int seen=1,ch=1;while(ch){ch=0;for(int i=0;i<m;i++)if(seen>>i&1){if(!(seen>>x[i]&1)){seen|=1<<x[i];ch=1;}if(!(seen>>y[i]&1)){seen|=1<<y[i];ch=1;}}}return seen==(1<<m)-1;}
static int solve(int V,int nx,int ny,long long sol[3][40],int*rk){
  // rows: m equations, V unknowns, 3 rhs
  static long long a[20][48]; int R=0;
  for(int i=1;i<m;i++){memset(a[R],0,sizeof a[R]);a[R][cx[i]]+=1;a[R][cy[i]]+=1;a[R][cz[i]]+=1;R++;}
  for(int k=0;k<3;k++){memset(a[R],0,sizeof a[R]);int v=k==0?cx[0]:k==1?cy[0]:cz[0];a[R][v]=1;a[R][V+k]=1;R++;}
  int r=0;int piv[40];memset(piv,-1,sizeof piv);
  for(int c=0;c<V&&r<R;c++){int p=-1;for(int i=r;i<R;i++)if(a[i][c]){p=i;break;}if(p<0)continue;
    if(p!=r)for(int k=0;k<V+3;k++){long long t=a[p][k];a[p][k]=a[r][k];a[r][k]=t;}
    long long iv=pw(a[r][c],P-2);for(int k=c;k<V+3;k++)a[r][k]=a[r][k]*iv%P;
    for(int i=0;i<R;i++)if(i!=r&&a[i][c]){long long f=a[i][c];for(int k=c;k<V+3;k++)a[i][k]=((a[i][k]-f*a[r][k])%P+P)%P;}
    piv[c]=r++;}
  *rk=r;
  for(int i=r;i<R;i++)for(int k=0;k<3;k++)if(a[i][V+k])return 0;
  for(int k=0;k<3;k++)for(int c=0;c<V;c++)sol[k][c]=piv[c]>=0?a[piv[c]][V+k]:0;
  return 1;}
static void test(void){
  for(int i=0;i<m;i++){xi[x[i]]=i;yi[y[i]]=i;}
  for(int i=0;i<m;i++)z[i]=yi[xi[i]];
  int a=cyc(x,cx,0),b=cyc(y,cy,a),c=cyc(z,cz,a+b);int V=a+b+c;
  if(V!=m+2-2*G)return; if(!trans())return; cnt++;
  long long s[3][40];int rk; if(!solve(V,a,b,s,&rk))return; ok++;
  int good=0;for(int k=0;k<3;k++){int bad=0,nz=0;for(int i=1;i<m;i++){int t=(s[k][cx[i]]||s[k][cy[i]]||s[k][cz[i]]);if(t)nz=1;int o=(k!=0&&cx[i]==cx[0])||(k!=1&&cy[i]==cy[0])||(k!=2&&cz[i]==cz[0]);if(t&&o)bad=1;}{int len=0;for(int i=0;i<m;i++)if((k==0&&cx[i]==cx[0])||(k==1&&cy[i]==cy[0])||(k==2&&cz[i]==cz[0]))len++;if(!bad&&len>1)good|=1<<k;}}if(good){found++;if(found<=6){printf("m=%d g=%d good=%d x=",m,G,good);for(int i=0;i<m;i++)printf("%d ",x[i]);printf(" y=");for(int i=0;i<m;i++)printf("%d ",y[i]);printf("\n");for(int k=0;k<3;k++){printf("  n%c:",65+k);for(int v=0;v<V;v++){long long q=s[k][v];if(q>P/2)q-=P;printf(" %lld",q);}printf("\n");}}}return;
  for(int i=1;i<m;i++){int col=0;for(int k=0;k<3;k++)if(s[k][cx[i]]||s[k][cy[i]]||s[k][cz[i]])col++;if(col>1)return;}
  found++;
  if(found<=12){printf("m=%d g=%d V=%d rk=%d x=",m,G,V,rk);for(int i=0;i<m;i++)printf("%d ",x[i]);printf(" y=");for(int i=0;i<m;i++)printf("%d ",y[i]);printf(" z=");for(int i=0;i<m;i++)printf("%d ",z[i]);printf("\n");
   for(int k=0;k<3;k++){printf("  n%c:",'A'+k);for(int v=0;v<V;v++){long long q=s[k][v];if(q>P/2)q-=P;printf(" %lld",q);}printf("\n");}fflush(stdout);}
}
static int used;
static void rec(int i){if(i==m){test();return;}for(int v=0;v<m;v++)if(!(used>>v&1)){used|=1<<v;y[i]=v;rec(i+1);used&=~(1<<v);}}
static void parts(int pos,int left,int mx){ // x with cycles; sheet 0 may lie in any cycle length: try first cycle arbitrary, rest nonincreasing
  if(!left){used=0;rec(0);return;}
  for(int l=1;l<=left&&l<=mx;l++){for(int i=0;i<l;i++)x[pos+i]=pos+(i+1)%l;parts(pos+l,left-l,l);}
}
int main(int c,char**v){m=atoi(v[1]);G=atoi(v[2]);
  for(int l=1;l<=m;l++){for(int i=0;i<l;i++)x[i]=(i+1)%l;parts(l,m-l,m);}
  printf("m=%d g=%d pairs=%ld solvable=%ld separated=%ld\n",m,G,cnt,ok,found);}
