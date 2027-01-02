// every m x n wall maze: tilts needed until the place of the ball is known, and trap search
// usage: know m n
#include <bits/stdc++.h>
using namespace std; int m,n,N,E; typedef vector<array<int,4>> Tab;
Tab one(int mz){Tab t(N);int e=0;for(int i=0;i<N;i++)for(int d=0;d<4;d++)t[i][d]=i;
 for(int r=0;r<m;r++)for(int c=0;c+1<n;c++,e++)if(mz>>e&1){t[r*n+c][0]=r*n+c+1;t[r*n+c+1][1]=r*n+c;}
 for(int r=0;r+1<m;r++)for(int c=0;c<n;c++,e++)if(mz>>e&1){t[r*n+c][2]=r*n+c+n;t[r*n+c+n][3]=r*n+c;}return t;}
// answers: sil/feel/dist ; table of next and ans
// depth to singletons, 255 = never
int depth(const vector<array<int,4>>&nx,const vector<array<int,4>>&an,int top,vector<unsigned char>&D,unsigned goalmask,bool know){
  // know: target = sets of size<=1. else: target = empty set after removing goal cells
  int F=1<<N; D.assign(F,255);
  // precompute splits by recursion on lowest bit is costly; do directly
  static vector<array<vector<int>,4>> sp; sp.assign(F,{});
  for(int B=0;B<F;B++){ if(know&&__builtin_popcount(B)<=1){D[B]=0;continue;} if(!know&&B==0){D[B]=0;continue;} if(B&~top&&0)continue;
    for(int d=0;d<4;d++){int key[16],img[16],k=0;for(int b=B;b;b&=b-1){int i=__builtin_ctz(b);if(nx[i][d]<0)continue;int a=an[i][d],q=0;for(;q<k&&key[q]!=a;q++);if(q==k){key[k]=a;img[k++]=0;}img[q]|=1<<nx[i][d];}
      auto&v=sp[B][d];v.assign(img,img+k);} }
  bool ch=true;int lev=1;for(;ch;lev++){ch=false;vector<int>add;for(int B=0;B<F;B++)if(D[B]==255){for(int d=0;d<4;d++){bool ok=true;for(int x:sp[B][d])if(D[x]>lev-1){ok=false;break;}if(ok){add.push_back(B);break;}}}
    for(int B:add)D[B]=lev;ch=!add.empty();}
  return D[top];}
int main(int c,char**v){m=atoi(v[1]);n=atoi(v[2]);N=m*n;E=m*(n-1)+(m-1)*n;int full=(1<<N)-1;
 map<array<int,3>,pair<int,int>> tal1,tal2; // silent,feel,dist
 map<array<int,4>,pair<int,array<int,2>>> trap; 
 vector<unsigned char>D; long conn=0;
 for(int z=0;z<(1<<E);z++){Tab t=one(z);int seen=1;vector<int>st{0};while(st.size()){int x=st.back();st.pop_back();for(int d=0;d<4;d++)if(!(seen>>t[x][d]&1)){seen|=1<<t[x][d];st.push_back(t[x][d]);}}if(seen!=full)continue;conn++;
  Tab z0(N),f(N),ro(N),ds(N);for(int i=0;i<N;i++)for(int d=0;d<4;d++){z0[i][d]=0;f[i][d]=t[i][d]!=i;int x=i,k=0;while(t[x][d]!=x)x=t[x][d],k++;ro[i][d]=x;ds[i][d]=k;}
  Tab rf(N);for(int i=0;i<N;i++)for(int d=0;d<4;d++)rf[i][d]=ds[i][d]>0;
  {array<int,3>a={depth(t,z0,full,D,0,true),depth(t,f,full,D,0,true),0};auto&p=tal1[a];if(!p.first)p.second=z;p.first++;}
  {array<int,3>a={depth(ro,z0,full,D,0,true),depth(ro,rf,full,D,0,true),depth(ro,ds,full,D,0,true)};auto&p=tal2[a];if(!p.first)p.second=z;p.first++;}
  if(N<=9)for(int g=0;g<N;g++)for(int over=0;over<2;over++){ Tab q=ro;
    for(int i=0;i<N;i++)for(int d=0;d<4;d++){ if(i==g){q[i][d]=-1;continue;} if(over){int x=i;while(t[x][d]!=x){x=t[x][d];if(x==g){q[i][d]=-1;break;}}} else if(ro[i][d]==g)q[i][d]=-1;}
    int W=1<<g;bool ch=true;while(ch){ch=false;for(int i=0;i<N;i++)if(!(W>>i&1))for(int d=0;d<4;d++)if(q[i][d]<0||(W>>q[i][d]&1)){W|=1<<i;ch=true;break;}}
    int S=W&~(1<<g); if(S==(full&~(1<<g)))continue; // no trap
    int a=depth(q,z0,S,D,0,false);
    // smallest failing set
    vector<unsigned char>A=D;int b=depth(q,rf,S,D,0,false);vector<unsigned char>B=D;int e=depth(q,ds,S,D,0,false);
    int best[3]={99,99,99};for(int X=1;X<=full;X++)if((X&~S)==0){int pc=__builtin_popcount(X);if(A[X]==255)best[0]=min(best[0],pc);if(B[X]==255)best[1]=min(best[1],pc);if(D[X]==255)best[2]=min(best[2],pc);}
    array<int,4>k={over,best[0],best[1],best[2]};auto&p=trap[k];if(!p.first)p.second={z,g};p.first++;}
 }
 printf("== %dx%d connected mazes %ld\n",m,n,conn);
 auto pr=[&](map<array<int,3>,pair<int,int>>&T,const char*s){puts(s);for(auto&x:T)printf("  silent %d click %d dist %d : count %d seed %d\n",x.first[0],x.first[1],x.first[2],x.second.first,x.second.second);};
 pr(tal1,"one step");pr(tal2,"full roll");
 for(auto&x:trap)printf("trap over=%d smallest failing start set silent %d click %d dist %d : count %d seed %d exit %d\n",x.first[0],x.first[1],x.first[2],x.first[3],x.second.first,x.second.second[0],x.second.second[1]);
}
