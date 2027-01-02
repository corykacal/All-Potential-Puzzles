#include <bits/stdc++.h>
using namespace std; int n; int B[16]; int T[20]; int H; long cnt=0,ca=0,cb=0; 
int best(int h){vector<char>c(1<<n,0),d;vector<int>cur{0};int full=(1<<n)-1,r=0;if(!n)return 0;
 while(1){r++;vector<int>nx;vector<char>s(1<<n,0);for(int D:cur){int av=0;for(int i=0;i<n;i++)if(!(D>>i&1)&&!(B[i]&~D))av|=1<<i;int m=min(h,__builtin_popcount(av));
  for(int z=av;z;z=(z-1)&av)if(__builtin_popcount(z)==m){int q=D|z;if(!s[q]){s[q]=1;nx.push_back(q);}}}
  if(s[full])return r;cur=nx;}}
// order dfs: state: done, per h: k rounds used, current block mask
struct S{int k[20],b[20];};
bool dfs(int D,const S&s){if(D==(1<<n)-1)return true;for(int i=0;i<n;i++)if(!(D>>i&1)&&!(B[i]&~D)){S t=s;bool ok=1;int left=n-__builtin_popcount(D)-1;for(int h=2;h<=H&&ok;h++){if(t.k[h]==0||__builtin_popcount(t.b[h])==h||(B[i]&t.b[h])){t.k[h]++;t.b[h]=0;}t.b[h]|=1<<i;int room=h-__builtin_popcount(t.b[h]);int need=max(0,left-room);if(t.k[h]+(need+h-1)/h>T[h])ok=0;}if(ok&&dfs(D|1<<i,t))return true;}return false;}
bool lists(){vector<int>w(n);iota(w.begin(),w.end(),0);int full=(1<<n)-1;do{bool ok=1;for(int h=2;h<=H&&ok;h++){int D=0,k=0;while(D!=full){int t=0,c=0;for(int x:w)if(!(D>>x&1)&&!(B[x]&~D)){t|=1<<x;if(++c==h)break;}D|=t;if(++k>T[h]){ok=0;break;}}}if(ok)return true;}while(next_permutation(w.begin(),w.end()));return false;}
void show(const char*s){printf("%s n=%d:",s,n);for(int j=0;j<n;j++)for(int i=0;i<n;i++)if(B[j]>>i&1){bool cov=1;for(int k=0;k<n;k++)if((B[j]>>k&1)&&(B[k]>>i&1))cov=0;if(cov)printf(" %d<%d",i,j);}printf(" T:");for(int h=1;h<=H;h++)printf(" %d",h==1?n:T[h]);puts("");fflush(stdout);}
void test(){cnt++;H=n;for(int h=2;h<=n;h++)T[h]=best(h);S s;memset(&s,0,sizeof s);if(!dfs(0,s)){ca++;if(ca<4)show("no order");if(ca<2000&&!lists()){cb++;if(cb<4)show("no list");}}}
int N;
void gen(int i){if(i==N){test();return;}for(int z=0;z<(1<<i);z++){bool ok=1;for(int k=0;k<i&&ok;k++)if((z>>k&1)&&(B[k]&~z))ok=0;if(ok){B[i]=z;gen(i+1);}}}
int main(int c,char**v){N=n=atoi(v[1]);if(c==2){gen(0);}else{mt19937 g(atoi(v[3]));long m=atol(v[2]);for(long q=0;q<m;q++){int p=2+g()%8; if(q%2){int lay=2+g()%4;vector<int>lv(n);for(auto&x:lv)x=g()%lay;sort(lv.begin(),lv.end());int pr=4+g()%6;for(int i=0;i<n;i++){int z=0;for(int k=0;k<i;k++)if(lv[k]<lv[i]&&(lv[k]+1<lv[i]?(int)(g()%10)<9:(int)(g()%10)<pr))z|=1<<k|B[k];B[i]=z;}test();continue;}for(int i=0;i<n;i++){int z=0;for(int k=0;k<i;k++)if((int)(g()%10)<(p<5?1:p-3))z|=1<<k|B[k];B[i]=z;}test();}}
 printf("n %d posets %ld no order %ld no list(first 2000) %ld\n",n,cnt,ca,cb);}
