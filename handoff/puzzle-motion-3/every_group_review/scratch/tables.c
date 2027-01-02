// Complete search: which groups have a whole table in one pass on N slots?  N <= 9
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <tmmintrin.h>
typedef __m128i P; typedef uint64_t K;
static int N; static P ID;
static inline P mul(P a,P b){return _mm_shuffle_epi8(a,b);}            // b first, then a
static inline K key(P a){return (K)_mm_cvtsi128_si64(a);}              // first 8 places fix a permutation of at most 9 slots
static P inv(P a){uint8_t x[16],r[16];_mm_storeu_si128((P*)x,a);for(int i=0;i<16;i++)r[x[i]]=i;return _mm_loadu_si128((P*)r);}
static int ord(P a){int k=1;P q=a;while(key(q)!=key(ID)){q=mul(q,a);k++;}return k;}
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
#define H 16384
static K hk[H];static int ht[H];static uint32_t hs[H];static uint32_t stamp=0;
static inline uint32_t hf(K k){return (uint32_t)((k*0x9E3779B97F4A7C15ull)>>50);}
static inline int get(K k){uint32_t h=hf(k);while(hs[h]==stamp){if(hk[h]==k)return ht[h];h=(h+1)&(H-1);}return -1;}
static inline void put(K k,int t){uint32_t h=hf(k);while(hs[h]==stamp){if(hk[h]==k)return;h=(h+1)&(H-1);}hs[h]=stamp;hk[h]=k;ht[h]=t;}
typedef struct{int n,sig[16],maxt,count;uint8_t x[16],y[16];int t[512];}Rec;static Rec rec[400];static int nr=0;
static long long pairs=0;
static P D[8192];
static void test(P x,P y){
  P z=inv(mul(x,y));int a=ord(x),b=ord(y),c=ord(z);int L=a/gcd(a,b)*b;L=L/gcd(L,c)*c;pairs++;
  if(L>8000)return; stamp++;
  P p=ID,q=ID,r=ID;int m=0;static P el[8192];static int at[8192];
  for(int t=0;t<L;t++){P d=mul(mul(p,q),r);if(get(key(d))<0){put(key(d),t);el[m]=d;at[m]=t;m++;}p=mul(p,x);q=mul(q,y);r=mul(r,z);}
  // elements all of whose powers are present
  static P E[8192];int e=0;
  for(int i=0;i<m;i++){P g=el[i];if(key(g)==key(ID))continue;P h=mul(g,g);int ok=1;while(key(h)!=key(ID)){if(get(key(h))<0){ok=0;break;}h=mul(h,g);}if(ok)E[e++]=g;}
  if(e>60)e=60;
  for(int i=0;i<e;i++)for(int j=i+1;j<e;j++){
    P s=E[i],u=E[j];P su=mul(s,u);if(get(key(su))<0)continue;P us=mul(u,s);if(key(su)==key(us))continue;if(get(key(us))<0)continue;
    // closure inside the set
    P G[512];int n=1;G[0]=ID;int ok=1;
    for(int k=0;k<n&&ok;k++)for(int w=0;w<2;w++){P v=mul(G[k],w?u:s);int f=0;for(int l=0;l<n;l++)if(key(G[l])==key(v)){f=1;break;}
      if(!f){if(n>=500||get(key(v))<0){ok=0;break;}G[n++]=v;}}
    if(!ok)continue;
    int sig[16]={0},mt=0;for(int k=0;k<n;k++){int o=ord(G[k]);sig[o<15?o:15]++;int t=get(key(G[k]));if(t>mt)mt=t;}
    int f=-1;for(int k=0;k<nr;k++)if(rec[k].n==n&&!memcmp(rec[k].sig,sig,sizeof sig)){f=k;break;}
    if(f<0){f=nr++;rec[f].n=n;memcpy(rec[f].sig,sig,sizeof sig);rec[f].maxt=1<<30;rec[f].count=0;}
    rec[f].count++;
    if(mt<rec[f].maxt){rec[f].maxt=mt;_mm_storeu_si128((P*)rec[f].x,x);_mm_storeu_si128((P*)rec[f].y,y);int c2=0;for(int k=0;k<n;k++)rec[f].t[c2++]=get(key(G[k]));}
  }
}
static uint8_t X[16];static uint8_t Y[16];
static void perms(int k,P x){if(k==N){test(x,_mm_loadu_si128((P*)Y));return;}for(int i=k;i<N;i++){uint8_t s=Y[k];Y[k]=Y[i];Y[i]=s;perms(k+1,x);s=Y[k];Y[k]=Y[i];Y[i]=s;}}
static int part[16];static int from,to,cls=0;
static void parts(int left,int mn,int np){
  if(!left){if(cls>=from&&cls<to){int i=0;for(int k=0;k<np;k++){for(int j=0;j<part[k];j++)X[i+j]=i+(j+1)%part[k];i+=part[k];}for(;i<16;i++)X[i]=i;for(int j=0;j<16;j++)Y[j]=j;perms(0,_mm_loadu_si128((P*)X));}cls++;return;}
  for(int k=mn;k<=left;k++){part[np]=k;parts(left-k,k,np+1);}}
int cmp(const void*a,const void*b){return *(int*)a-*(int*)b;}
int main(int c,char**v){N=atoi(v[1]);from=c>2?atoi(v[2]):0;to=c>3?atoi(v[3]):999;uint8_t id[16];for(int i=0;i<16;i++)id[i]=i;ID=_mm_loadu_si128((P*)id);
  parts(N,1,0);printf("N=%d pairs %lld classes %d\n",N,pairs,cls);
  for(int k=0;k<nr;k++){printf("order %d, element orders",rec[k].n);for(int o=1;o<16;o++)if(rec[k].sig[o])printf(" %d:%d",o,rec[k].sig[o]);
    printf(" hits %d longest %d X",rec[k].count,rec[k].maxt);for(int i=0;i<N;i++)printf(" %d",rec[k].x[i]+1);printf(" Y");for(int i=0;i<N;i++)printf(" %d",rec[k].y[i]+1);
    qsort(rec[k].t,rec[k].n,sizeof(int),cmp);printf(" lengths");for(int i=0;i<rec[k].n;i++)printf(" %d",rec[k].t[i]);printf("\n");}
}
