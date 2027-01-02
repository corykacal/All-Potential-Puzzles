// simulated annealing over hole-free faces in box a b c (cells). objective: b1 of P (total) ; prints best with faces
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
static int a,b,c; static uint64_t rs=88172645463325252ull; static inline uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;} static double U(){return (rnd()>>11)*(1.0/9007199254740992.0);}
static char R[3][16][16],B[3][16][16]; static int P0[3],Q0[3];
static int hf(int f){int p=P0[f],q=Q0[f];static char s[18][18];memset(s,0,sizeof s);int st[400],n=0,cnt=0,tot=0;for(int i=0;i<p;i++)for(int j=0;j<q;j++)if(!R[f][i][j]){tot++;if(!i||!j||i==p-1||j==q-1){s[i][j]=1;st[n++]=i*16+j;cnt++;}} while(n){int t=st[--n],i=t/16,j=t%16;for(int k=i-1;k<=i+1;k++)for(int l=j-1;l<=j+1;l++)if(k>=0&&l>=0&&k<p&&l<q&&!R[f][k][l]&&!s[k][l]){s[k][l]=1;cnt++;st[n++]=k*16+l;}} return cnt==tot;}
static int par[4096]; static int fd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
static int VV,EE,FF,CC,NC,bcomp; static char P[17][17][17]; static int cv[4096];
static double score(){memset(P,0,sizeof P);VV=EE=FF=CC=0;for(int x=0;x<a;x++)for(int y=0;y<b;y++)if(R[0][x][y])for(int z=0;z<c;z++)if(R[1][x][z]&&R[2][y][z]){P[x][y][z]=1;VV++;int n=(x*b+y)*c+z;par[n]=n;cv[n]=0;}
 for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++)if(P[x][y][z]){int n=(x*b+y)*c+z;int i=P[x+1][y][z]&&x+1<a,j=P[x][y+1][z]&&y+1<b,k=P[x][y][z+1]&&z+1<c; if(i)par[fd(n)]=fd(n+b*c); if(j)par[fd(n)]=fd(n+c); if(k)par[fd(n)]=fd(n+1);}
 for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++)if(P[x][y][z]){int n=(x*b+y)*c+z;int i=x+1<a&&P[x+1][y][z],j=y+1<b&&P[x][y+1][z],k=z+1<c&&P[x][y][z+1];EE+=i+j+k;int ij=i&&j&&P[x+1][y+1][z],ik=i&&k&&P[x+1][y][z+1],jk=j&&k&&P[x][y+1][z+1];int cc=ij&&ik&&jk&&P[x+1][y+1][z+1];FF+=ij+ik+jk;CC+=cc; cv[fd(n)]+=1-(i+j+k)+(ij+ik+jk)-cc;}
 NC=0;bcomp=0;for(int n=0;n<a*b*c;n++){int x=n/(b*c),y=n/c%b,z=n%c;if(P[x][y][z]&&par[n]==n){NC++;if(1-cv[n]>bcomp)bcomp=1-cv[n];}}
 int b1=NC-(VV-EE+FF-CC);return 1.0*b1+0.5*bcomp-0.02*NC-0.01*FF;}
int main(int n,char**v){a=atoi(v[1]);b=atoi(v[2]);c=atoi(v[3]);rs^=(uint64_t)atoi(v[4])*0x9E3779B97F4A7C15ull;for(int i=0;i<10;i++)rnd();double sec=atof(v[5]);P0[0]=a;Q0[0]=b;P0[1]=a;Q0[1]=c;P0[2]=b;Q0[2]=c;int gb=0;double gs=-1;long tot=(long)(sec*3e7/(a*b*c));int reps=12;
 for(int r=0;r<reps;r++){for(int f=0;f<3;f++)do{for(int i=0;i<P0[f];i++)for(int j=0;j<Q0[f];j++)R[f][i][j]=rnd()%4!=0;}while(!hf(f));double s=score();for(long k=0;k<tot/reps;k++){double T=0.6*pow(0.05,(double)k/(tot/reps));char old[3][16][16];memcpy(old,R,sizeof R);int m=1+rnd()%3;int ok=1;for(int q=0;q<m;q++){int f=rnd()%3;int i=rnd()%P0[f],j=rnd()%Q0[f];R[f][i][j]^=1;} for(int f=0;f<3&&ok;f++)ok=hf(f); if(!ok){memcpy(R,old,sizeof R);continue;}double t=score();if(t>=s||U()<exp((t-s)/T)){s=t;if(s>gs){gs=s;memcpy(B,R,sizeof R);gb=NC-(VV-EE+FF-CC);printf("%d %d %d: b1 %d comp %d V %d NC %d F %d\n",a,b,c,gb,bcomp,VV,NC,FF);fflush(stdout);}}else memcpy(R,old,sizeof R);}}
 for(int f=0;f<3;f++){printf("%s\n",f==0?"xy":f==1?"xz":"yz");for(int i=0;i<P0[f];i++){for(int j=0;j<Q0[f];j++)putchar(B[f][i][j]?'o':'.');putchar('\n');}}}
