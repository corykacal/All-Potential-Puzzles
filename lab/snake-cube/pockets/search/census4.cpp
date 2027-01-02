// every 4x4 board with p posts up to turning, mirroring and twist: exact par. AVX-512 dense sweep.
// word R[cell][pose] has bit M set when the cube can be there having taken the pegs in M (pegs 1..5 -> bits 0..4)
#include "x.hpp"
#include <immintrin.h>
typedef unsigned u32;
enum{CC=16};
int TO[16][4];__m512i P0[4],P1[4];u32 HAS[6],SH[6];__mmask16 DNlo[6],DNhi[6];
static inline int parfast(const signed char*at,int home,int cap,int only=-1){
 alignas(64) static u32 R[16][32];for(int c=0;c<16;c++){_mm512_store_si512(R[c],_mm512_setzero_si512());_mm512_store_si512(R[c]+16,_mm512_setzero_si512());}
 for(int k=0;k<4;k++)if(only<0||k==only)R[home][TW[k]]=1;int col=((home&3)+(home>>2))&1;
 static int lst[2][8],ln[2];ln[0]=ln[1]=0;for(int c=0;c<16;c++)if(at[c]!=6){int q=((c&3)+(c>>2))&1;lst[q][ln[q]++]=c;}
 const __m512i full=_mm512_set1_epi32(0x80000000u);int same=0;
 for(int t=1;t<=cap;t++){int q=(col+t)&1;__mmask16 win=0,chg=0;for(int i=0;i<ln[q];i++){int k=lst[q][i];__m512i a=_mm512_setzero_si512(),b=a;for(int d=0;d<4;d++){int c=TO[k][d];if(c<0||at[c]==6)continue;__m512i x=_mm512_load_si512(R[c]),y=_mm512_load_si512(R[c]+16);a=_mm512_or_si512(a,_mm512_permutex2var_epi32(x,P0[d],y));b=_mm512_or_si512(b,_mm512_permutex2var_epi32(x,P1[d],y));}
   int id=at[k];if(id>0){__m512i h=_mm512_set1_epi32(HAS[id]);__m512i ah=_mm512_and_si512(a,h),bh=_mm512_and_si512(b,h);__m512i as=_mm512_maskz_slli_epi32(DNlo[id],_mm512_andnot_si512(h,a),SH[id]),bs=_mm512_maskz_slli_epi32(DNhi[id],_mm512_andnot_si512(h,b),SH[id]);a=_mm512_or_si512(ah,as);b=_mm512_or_si512(bh,bs);}
   __m512i oa=_mm512_load_si512(R[k]),ob=_mm512_load_si512(R[k]+16);__m512i na=_mm512_or_si512(a,oa),nb=_mm512_or_si512(b,ob);chg|=_mm512_cmpneq_epi32_mask(na,oa)|_mm512_cmpneq_epi32_mask(nb,ob);win|=_mm512_test_epi32_mask(na,full)|_mm512_test_epi32_mask(nb,full);_mm512_store_si512(R[k],na);_mm512_store_si512(R[k]+16,nb);}
  if(win)return t;if(!chg){if(++same==2)return -1;}else same=0;}
 return 999;}
void initf(){int dx[4]={1,0,-1,0},dy[4]={0,1,0,-1};for(int y=0;y<4;y++)for(int x=0;x<4;x++)for(int d=0;d<4;d++){int u=x+dx[d],v=y+dy[d];TO[y*4+x][d]=(u<0||v<0||u>=4||v>=4)?-1:v*4+u;}
 // the cube on k came from neighbour TO[k][d] by rolling in direction (d+2)%4 ; pose q there was p=TIP[q][d]
 for(int d=0;d<4;d++){int a[16],b[16];for(int q=0;q<16;q++)a[q]=TIPP[q][d];for(int q=0;q<16;q++)b[q]=q<8?TIPP[q+16][d]:31;P0[d]=_mm512_loadu_si512(a);P1[d]=_mm512_loadu_si512(b);}
 for(int id=1;id<6;id++){HAS[id]=0;for(int M=0;M<32;M++)if(M>>(id-1)&1)HAS[id]|=1u<<M;SH[id]=1<<(id-1);DNlo[id]=DNhi[id]=0;for(int q=0;q<24;q++)if(DN[q]==id){if(q<16)DNlo[id]|=1<<q;else DNhi[id]|=1<<(q-16);}}}
int main(int ac,char**av){initc();initf();string w=av[1];
 if(w=="test"){Rng r(5);static Lab<4> L;int bad=0;double tf=0;for(int i=0;i<20000;i++){signed char a[16];int p=r(5);vector<int> dk;for(int k=0;k<16;k++)dk.push_back(k<6?k:k<6+p?6:-1);int home=0;for(int c=15;c>=0;c--){int j=r(c+1);a[c]=dk[j];dk[j]=dk[c];if(a[c]==0)home=c;}int x=L.par(a,home,TW,4);auto t0=chrono::steady_clock::now();int y=parfast(a,home,250);tf+=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if(x!=y){bad++;if(bad<5)printf("%s %d %d\n",L.show(a).c_str(),x,y);}}printf("bad %d, %.2f us each\n",bad,tf/20000*1e6);return 0;}
 int p=atoi(av[2]);int keep=atoi(av[3]);int part=ac>4?atoi(av[4]):0,parts=ac>5?atoi(av[5]):1;FILE*f=fopen(av[6],"wb");
 // star on corner, edge or centre. label 2 takes the lowest of the four side pegs. one of two mirror images for corner and centre
 long n=0,ok=0,dis=0,good=0,some=0;map<int,long> h;auto t0=chrono::steady_clock::now();
 auto diag=[](int c){return (c&3)*4+(c>>2);};
 vector<u32> posts;for(u32 m=0;m<65536;m++)if(__builtin_popcount(m)==p)posts.push_back(m);
 int combo=0;for(int home:{0,1,5})for(int a1=0;a1<16;a1++)if(a1!=home)for(int a2=0;a2<16;a2++)if(a2!=home&&a2!=a1)for(int a3=a2+1;a3<16;a3++)if(a3!=home&&a3!=a1)for(int a4=a2+1;a4<16;a4++)if(a4!=home&&a4!=a1&&a4!=a3)for(int a5=a2+1;a5<16;a5++)if(a5!=home&&a5!=a1&&a5!=a3&&a5!=a4){
  if(combo++%parts!=part)continue;int pos[6]={home,a1,a2,a3,a4,a5};signed char at[16];u32 occ=0;for(int i=0;i<6;i++)occ|=1u<<pos[i];
  int symcmp=0;int mp[6];if(home!=1){ // mirror on the diagonal: east<->north (4<->2), west<->south (5<->3)
    mp[0]=home;mp[1]=diag(a1);mp[4]=diag(a2);mp[2]=diag(a4);mp[5]=diag(a3);mp[3]=diag(a5);
    // turn labels so that label 2 is lowest: cyc 2->5->3->4->2 (north,west,south,east)
    int cyc[4]={2,5,3,4};int b=0;for(int i=1;i<4;i++)if(mp[cyc[i]]<mp[cyc[b]])b=i;int z[6]={mp[0],mp[1]};for(int i=0;i<4;i++)z[cyc[i]]=mp[cyc[(i+b)%4]];for(int i=0;i<6&&!symcmp;i++)symcmp=z[i]-pos[i];}
  if(symcmp<0)continue;
  for(u32 m:posts){if(m&occ)continue;
   if(home!=1&&symcmp==0){u32 mm=0;for(int c=0;c<16;c++)if(m>>c&1)mm|=1u<<diag(c);if(mm<m)continue;}
   n++;u32 fl=1u<<home,open=~m&0xffff,o;do{o=fl;fl|=((fl&0x7777)<<1|(fl&0xeeee)>>1|fl<<4|fl>>4)&open;}while(fl!=o);if((fl&occ)!=occ){dis++;continue;}
   for(int c=0;c<16;c++)at[c]=m>>c&1?6:-1;for(int i=0;i<6;i++)at[pos[i]]=i;
   int v=parfast(at,home,250);if(v<0)continue;ok++;int q=0;for(;q<4;q++)if(parfast(at,home,250,q)<0)break;if(q<4){some++;continue;}h[v]++;good++;if(v>=keep){fputc(v,f);fwrite(at,1,16,f);}}}
 fclose(f);printf("posts %d part %d/%d: boards %ld (disconnected %ld) solvable from some twist %ld, from all four %ld, %.0f s\n",p,part,parts,n,dis,ok,good,chrono::duration<double>(chrono::steady_clock::now()-t0).count());for(auto&x:h)printf("%d:%ld ",x.first,x.second);puts("");}
