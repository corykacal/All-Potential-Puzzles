// Two floors of 5 places, 8 slices a b c d (cat) A B C D (dog). Positions in steps of 1/f place.
// usage: solve f rungs push random table start...   table: 8x8 blocks of (2f-1) digits, 1 = upper slice u and lower slice v collide at that offset (u minus v)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long S; const int K=8;
int f,M,push_; string rg,tb; 
inline int P(S s,int k){return (s>>(5*k))&31;} inline S put(S s,int k,int p){return (s&~(31ull<<(5*k)))|((S)p<<(5*k));}
// position index: 0..M-1 lower, M..2M-1 upper
bool pairok(int a,int pa,int b,int pb){ int fa=pa/M,fb=pb/M,xa=pa%M,xb=pb%M; if(fa==fb)return abs(xa-xb)>=f; if(!fa){swap(a,b);swap(xa,xb);} int d=xa-xb; if(abs(d)>=f)return 1; return tb[(a*K+b)*(2*f-1)+d+f-1]=='0';}
bool okp(S s,int k,int p){for(int j=0;j<K;j++)if(j!=k&&!pairok(k,p,j,P(s,j)))return 0;return 1;}
void nexts(S s,vector<S>&o){o.clear();for(int k=0;k<K;k++){int p0=P(s,k);bool seen[64]={};seen[p0]=1;int st[64],n=0;st[n++]=p0;
  while(n){int p=st[--n],x=p%M;int c[3],m=0;if(x)c[m++]=p-1;if(x<M-1)c[m++]=p+1;if(x%f==0&&rg[x/f]=='1')c[m++]=(p+M)%(2*M);
   for(int i=0;i<m;i++)if(!seen[c[i]]&&okp(s,k,c[i])){seen[c[i]]=1;st[n++]=c[i];o.push_back(put(s,k,c[i]));}}}
 if(push_)for(int k=0;k<K;k++)for(int dir=-1;dir<=1;dir+=2){S t=s;for(;;){ // push k and everything it touches
    unsigned g=1u<<k;bool go=1,ch=1;while(ch){ch=0;for(int a=0;a<K;a++)if(g>>a&1)for(int b=0;b<K;b++)if(!(g>>b&1)&&P(t,a)/M==P(t,b)/M&&P(t,b)-P(t,a)==dir*f){g|=1u<<b;ch=1;}}
    S u=t;for(int a=0;a<K;a++)if(g>>a&1){int x=P(t,a)%M+dir;if(x<0||x>=M){go=0;break;}u=put(u,a,P(t,a)+dir);}
    if(!go)break;for(int a=0;a<K&&go;a++)if(g>>a&1)go=okp(u,a,P(u,a));if(!go)break;t=u;if(__builtin_popcount(g)>1)o.push_back(t);}}}
S parse(string t){S s=0;for(int i=0;i<(int)t.size();i++){size_t k=string("abcdABCD").find(t[i]);if(k==string::npos)continue;int p=i<5?M+i*f:(i-6)*f;s=put(s,k,p);}return s;}
string show(S s){string r(11,'.');r[5]='/';for(int k=0;k<K;k++){int p=P(s,k);r[p>=M?(p-M)/f:6+p/f]="abcdABCD"[k];}return r;}
int main(int a,char**v){f=atoi(v[1]);rg=v[2];push_=atoi(v[3]);int rnd=atoi(v[4]);tb=v[5];M=4*f+1;
 unordered_map<S,unsigned char>d;d.reserve(1<<21);vector<S>q,o;
 auto legal=[&](S s){for(int k=0;k<K;k++)if(!okp(s,k,P(s,k)))return false;return true;};
 for(int fa=0;fa<2;fa++)for(int x=0;x<=f;x++)for(int y=0;y<=f;y++){S s=0;for(int i=0;i<4;i++){s=put(s,i,fa*M+x+i*f);s=put(s,4+i,(1-fa)*M+y+i*f);}if(legal(s)&&d.emplace(s,0).second)q.push_back(s);}
 size_t goals=q.size();double sum=0,br=0;
 for(size_t i=0;i<q.size();i++){S s=q[i];int z=d[s];sum+=z;nexts(s,o);sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());br+=o.size();for(S t:o)if(d.emplace(t,z+1).second)q.push_back(t);}
 printf("solved forms %zu, arrangements that can be solved %zu, farthest %d moves (%s), average %.1f, choices %.1f\n",goals,q.size(),d[q.back()],show(q.back()).c_str(),sum/q.size(),br/q.size());
 if(f==1){size_t L=0;function<void(int,S)>rec=[&](int k,S s){if(k==K){L++;return;}for(int p=0;p<2*M;p++){bool g=1;for(int j=0;j<k&&g;j++)g=pairok(k,p,j,P(s,j));if(g)rec(k+1,put(s,k,p));}};rec(0,0);printf("legal arrangements %zu\n",L);}
 mt19937 R(1);for(int i=6;i<a;i++){S s=parse(v[i]);if(!legal(s)||!d.count(s)){printf("%s cannot be solved\n",v[i]);continue;}printf("%s %d moves\n",v[i],(int)d[s]);
  if(rnd==1||rnd==3){S t=s;int forced=0;for(;;){nexts(t,o);sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());int g=0;S nx=0;for(S u:o)if(d[u]+1==d[t]){g++;if(!nx)nx=u;}printf("  %2d %s  legal moves %zu, on a shortest way %d\n",(int)d[t],show(t).c_str(),o.size(),g);if(!d[t])break;t=nx;}}
  if(rnd>=2){vector<int>r;for(int j=0;j<101;j++){S t=s,last=0;int n=0;while(d[t]&&n<20000){nexts(t,o);S u;int tr=0;do u=o[R()%o.size()];while(u==last&&o.size()>1&&++tr<50);last=t;t=u;n++;}r.push_back(n);}sort(r.begin(),r.end());int lt=0;for(int x:r)lt+=x<=1000;printf("  random moves: median %d, solved within 1000: %d of 101 (stopped at 20000)\n",r[50],lt);}}
}
