#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// k bars of m places, cyclic rules R1(x_i,x_{i+1}), R2(x_i,x_{i+2}) ; on-set S (bitmask); exact for "at least one on"?
// comp=0: every legal pose counts. comp=1: only a component
int k,m,comp;int pw[8];int N;static int lab[1<<12],rd[1<<12],leg[1<<12],q[1<<12];
int main(int c,char**v){k=atoi(v[1]);m=atoi(v[2]);comp=atoi(v[3]);int part=atoi(v[4]),parts=atoi(v[5]);
 pw[0]=1;for(int i=1;i<8;i++)pw[i]=pw[i-1]*m;N=pw[k];int mm=m*m;
 int sym=m*(m+1)/2; long found=0;
 int nR2=(k>=4)?((k==4)?(1<<sym):(1<<mm)):1;
 static unsigned char X[1<<12][8];for(int p=0;p<N;p++)for(int i=0;i<k;i++)X[p][i]=p/pw[i]%m;
 for(int S=1;S<(1<<m)-1;S++){
  for(int p=0;p<N;p++){rd[p]=0;for(int i=0;i<k;i++)if(S>>X[p][i]&1)rd[p]|=1<<i;}
  for(unsigned R1=part;R1<(1u<<mm);R1+=parts){
   int L1=0;static int l1[1<<12];int bad=0;
   for(int p=0;p<N;p++){int ok=1;for(int i=0;i<k&&ok;i++)ok=R1>>(X[p][i]*m+X[p][(i+1)%k])&1;if(ok)l1[L1++]=p;}
   if(!L1)continue;
   for(int r=nR2-1;r<nR2;r++){unsigned R2=~0u;
    if(k==4){R2=0;int b=0;for(int x=0;x<m;x++)for(int y=x;y<m;y++,b++)if(r>>b&1)R2|=(1u<<(x*m+y))|(1u<<(y*m+x));}
    if(k>=5)R2=r;
    memset(leg,0,sizeof(int)*N);int ok=1,n=0;static int L[1<<12];unsigned mask=0;
    for(int j=0;j<L1&&ok;j++){int p=l1[j];int g=1;if(k>=4)for(int i=0;i<k&&g;i++)g=R2>>(X[p][i]*m+X[p][(i+2)%k])&1;
     if(g){if(!rd[p]&&!comp){ok=0;break;}leg[p]=1;L[n++]=p;}}
    if(!ok||n<(1<<k)-1)continue;
    // components
    static int seen[1<<12];for(int j=0;j<n;j++)seen[L[j]]=0;
    for(int j=0;j<n;j++)if(!seen[L[j]]){ // flood
      int h=0,t=0;q[t++]=L[j];seen[L[j]]=1;while(h<t){int p=q[h++];for(int i=0;i<k;i++)for(int d=-1;d<=1;d+=2){int y=X[p][i]+d;if(y<0||y>=m)continue;int z=p+d*pw[i];if(leg[z]&&!seen[z]){seen[z]=1;q[t++]=z;}}}
      if(!comp&&t<n)break;
      // check component: readings all nonzero, each fibre connected, exits
      int good=1;static int cnt[256];memset(cnt,0,sizeof cnt);for(int a=0;a<t;a++)cnt[rd[q[a]]]++;
      if(cnt[0])good=0;for(int y=1;y<(1<<k);y++)if(!cnt[y])good=0;
      if(!good){if(!comp)break;continue;}
      static int ex[256][8];memset(ex,0,sizeof ex);static int f[1<<12];
      static int s2[1<<12];for(int a=0;a<t;a++)s2[q[a]]=0;int fib=0;
      for(int a=0;a<t;a++){int p0=q[a];if(s2[p0])continue;fib++;int h2=0,t2=0;f[t2++]=p0;s2[p0]=1;
        while(h2<t2){int p=f[h2++];for(int i=0;i<k;i++)for(int d=-1;d<=1;d+=2){int y=X[p][i]+d;if(y<0||y>=m)continue;int z=p+d*pw[i];if(!leg[z])continue;if(rd[z]==rd[p]){if(!s2[z]){s2[z]=1;f[t2++]=z;}}else ex[rd[p]][i]=1;}}}
      if(fib!=(1<<k)-1)good=0;
      for(int y=1;y<(1<<k)&&good;y++)for(int i=0;i<k;i++)if((y^(1<<i))&&!ex[y][i])good=0;
      if(good){found++;if(found<=5)printf("S=%d R1=%u R2=%u poses=%d of %d\n",S,R1,R2,t,n);}
      if(!comp)break;
    }
   }}}
 printf("k=%d m=%d comp=%d part %d/%d found %ld\n",k,m,comp,part,parts,found);
}
