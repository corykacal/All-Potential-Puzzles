#include "hs.h"
/* all rims and holes obeying the nested (gray=0) or one-bar (gray=1) rule, original bars or few tooth edits */
typedef struct{int rim,hole,d,g;}RW;static RW L[3][512*9];static int nl[3];
static int badw(const Bd*b,int i,int gray){int n=0;for(int t=0;t<9;t++){int p=closed(b,i,t,1),q=closed(b,i,(t+1)%9,1);if(gray)n+=pop(p^q)>1;else n+=(p&~q)&&(q&~p);}return n;}
static int cmp(const void*a,const void*b){return ((RW*)a)->d-((RW*)b)->d;}
int main(int a,char**v){init();int gray=atoi(v[1]),maxd=atoi(v[2]),goal=atoi(v[3]);Bd b0;base(&b0);long tested=0;int H[60]={0};int shown=0;
 int ce=a>4?atoi(v[4]):0; /* tooth edits allowed 0 or 1 */
 for(int e=-1;e<(ce?33:0);e++){Bd b=b0;if(e>=0)b.comb[e/11]^=1<<(e%11);
 for(int i=0;i<3;i++){nl[i]=0;for(int r=0;r<512;r++)for(int h=0;h<9;h++){Bd c=b;c.rim[i]=r;c.hole[i]=h;if(badw(&c,i,gray))continue;int d=pop(r^b0.rim[i])+(h!=b0.hole[i]);L[i][nl[i]++]=(RW){r,h,d};}qsort(L[i],nl[i],sizeof(RW),cmp);}
 if(e<0)fprintf(stderr,"allowed rims with holes per wheel %d %d %d, nearest %d %d %d\n",nl[0],nl[1],nl[2],L[0][0].d,L[1][0].d,L[2][0].d);
 for(int x=0;x<nl[0];x++)for(int y=0;y<nl[1];y++)for(int z=0;z<nl[2];z++){int d=L[0][x].d+L[1][y].d+L[2][z].d+(e>=0);if(d>maxd)break;Bd c=b;c.rim[0]=L[0][x].rim;c.hole[0]=L[0][x].hole;c.rim[1]=L[1][y].rim;c.hole[1]=L[1][y].hole;c.rim[2]=L[2][z].rim;c.hole[2]=L[2][z].hole;
  int n,n2;tested++;int p=solve(&c,0,0,1,&n,0,0);H[p<0?59:p]++;if(p<goal)continue;int f=solve(&c,0,1,1,&n2,0,0);int h=solve(&c,1,0,1,&n2,0,0),hf=solve(&c,1,1,1,&n2,0,0);
  printf("d %d ",d);show(&c);printf(" | plain %d fast %d half %d half+fast %d\n",p,f,h,hf);}}
 fprintf(stderr,"tested %ld plain:",tested);for(int i=0;i<60;i++)if(H[i])fprintf(stderr," %d:%d",i,H[i]);fprintf(stderr,"\n");}
