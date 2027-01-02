// Largest number of loops over all triples of hole-free faces in an a x b x c box.
// For each yz face, sweep along x. Keeps, per state, loops of every open part.
// usage: sweep a b c rule(8|4) corridor(0|1) mode(part|all)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <vector>
#include <array>
#include <algorithm>
#include <functional>
#include <string>
using namespace std;
typedef unsigned U;
int a,b,c,rule,corr,allm;
struct DSU{int p[64];void init(int n){for(int i=0;i<n;i++)p[i]=i;}int f(int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;}bool u(int x,int y){x=f(x);y=f(y);if(x==y)return false;p[y]=x;return true;}};
bool holefree(U R,int h,int w){ // closed cells reach rim
  U seen=0;vector<int>st;
  for(int i=0;i<h*w;i++){int r=i/w,k=i%w;if(!(R>>i&1)&&(r==0||k==0||r==h-1||k==w-1)){seen|=1u<<i;st.push_back(i);}}
  while(!st.empty()){int i=st.back();st.pop_back();int r=i/w,k=i%w;
    for(int dr=-1;dr<=1;dr++)for(int dk=-1;dk<=1;dk++){if(!dr&&!dk)continue;if(rule==4&&dr&&dk)continue;int R2=r+dr,k2=k+dk;if(R2<0||k2<0||R2>=h||k2>=w)continue;int j=R2*w+k2;if(!(R>>j&1)&&!(seen>>j&1)){seen|=1u<<j;st.push_back(j);}}}
  return (seen|R)==(h*w==32?~0u:(1u<<(h*w))-1);
}
bool room(U R,int h,int w){for(int r=0;r+1<h;r++)for(int k=0;k+1<w;k++){U m=(3u<<(r*w+k))|(3u<<((r+1)*w+k));if((R&m)==m)return true;}return false;}
// wall state for a row of width w: label per column: 0 open, 1 anchored, >=2 pending group
typedef unsigned char Bt;
bool wallstep(const array<Bt,8>&o,int w,U open,bool last,array<Bt,8>&n){
  DSU d;d.init(32);int A=31; // 0..7 old cols, 8..15 new cols, 16+label old groups
  for(int i=0;i<w;i++)if(o[i]){if(o[i]==1)d.u(A,i);else d.u(16+o[i],i);}
  for(int i=0;i<w;i++)if(!(open>>i&1)){
    if(i==0||i==w-1||last)d.u(A,8+i);
    if(i&&!(open>>(i-1)&1))d.u(8+i,8+i-1);
    for(int j=max(0,i-1);j<=min(w-1,i+1);j++){if(rule==4&&j!=i)continue;if(o[j])d.u(8+i,j);}
  }
  for(int i=0;i<w;i++)if(o[i]&&d.f(i)!=d.f(A)){bool ok=false;for(int j=0;j<w;j++)if(!(open>>j&1)&&d.f(8+j)==d.f(i))ok=true;if(!ok)return false;}
  int nx=2;map<int,int>m;n.fill(0);
  for(int i=0;i<w;i++)if(!(open>>i&1)){int r=d.f(8+i);if(r==d.f(A))n[i]=1;else{if(!m.count(r))m[r]=nx++;n[i]=m[r];}}
  return true;
}
int comps(U L,int h,int w,vector<U>&out){out.clear();while(L){U s=L&-L,p=0;U lm=0;for(int r=0;r<h;r++)lm|=1u<<(r*w);U rm=lm<<(w-1);while(s!=p){p=s;s|=((s&~rm)<<1|(s&~lm)>>1|s<<w|s>>w)&L;}out.push_back(s);L&=~s;}return out.size();}
U canon(U R,int h,int w){U best=~0u;for(int t=0;t<(h==w?8:4);t++){U x=0;for(int r=0;r<h;r++)for(int k=0;k<w;k++)if(R>>(r*w+k)&1){int p=r,q=k;if(t&1)p=h-1-p;if(t&2)q=w-1-q;if(t&4)swap(p,q);x|=1u<<(p*w+q);}best=min(best,x);}return best;}
int main(int n,char**v){
  a=atoi(v[1]);b=atoi(v[2]);c=atoi(v[3]);rule=atoi(v[4]);corr=atoi(v[5]);allm=!strcmp(v[6],"all");
  vector<int>best(a+1,0);long faces=0;
  int lim=n>7?atoi(v[7]):-1;
  for(U R=1;R<(1u<<(b*c));R++){
    if(canon(R,b,c)!=R)continue; if(!holefree(R,b,c))continue; if(corr&&room(R,b,c))continue; faces++;
    U full=0;
    vector<array<U,1<<12>>dummy;
    // layer table
    int NA=1<<b,NB=1<<c;
    vector<U>Lay(NA*NB);
    for(int p=0;p<NA;p++)for(int q=0;q<NB;q++){U m=0;for(int y=0;y<b;y++)if(p>>y&1)m|=(U)q<<(y*c);Lay[p*NB+q]=m&R;}
    map<U,vector<U>>cmp; auto C=[&](U L)->vector<U>&{auto it=cmp.find(L);if(it!=cmp.end())return it->second;vector<U>o;comps(L,b,c,o);return cmp[L]=o;};
    // state: p,q,wall y(8),wall z(8),cells label/loops as string
    typedef map<string,int> M; M cur;
    auto pack=[&](int p,int q,array<Bt,8>&wy,array<Bt,8>&wz,vector<int>&lab,vector<int>&lo){string s;s+=(char)p;s+=(char)q;s.append((char*)wy.data(),b);s.append((char*)wz.data(),c);map<int,int>re;for(size_t i=0;i<lab.size();i++){if(!re.count(lab[i])){int k=re.size();re[lab[i]]=k;}s+=(char)re[lab[i]];if(!allm)s+=(char)lo[lab[i]];}return s;};
    for(int p=!allm;p<NA;p++)for(int q=!allm;q<NB;q++){array<Bt,8>wy,wz;wy.fill(0);wz.fill(0);for(int i=0;i<b;i++)if(!(p>>i&1))wy[i]=1;for(int i=0;i<c;i++)if(!(q>>i&1))wz[i]=1;
      if(!allm&&!Lay[p*NB+q])continue;auto&k=C(Lay[p*NB+q]);vector<int>lab(k.size()),lo(k.size(),0);for(size_t i=0;i<k.size();i++)lab[i]=i;cur[pack(p,q,wy,wz,lab,lo)]=0;}
    for(int x=1;x<a;x++){M nx;
      // wall transitions cached by (old wall, new open)
      map<pair<string,int>,pair<bool,array<Bt,8>>>wc;
      for(auto&kv:cur){const string&s=kv.first;int p=(Bt)s[0],q=(Bt)s[1];array<Bt,8>wy,wz;wy.fill(0);wz.fill(0);for(int i=0;i<b;i++)wy[i]=s[2+i];for(int i=0;i<c;i++)wz[i]=s[2+b+i];
        auto&k=C(Lay[p*NB+q]);int K=k.size();vector<int>lab(K),lo(K,0);for(int i=0;i<K;i++){if(allm)lab[i]=(Bt)s[2+b+c+i];else{lab[i]=(Bt)s[2+b+c+2*i];lo[lab[i]]=(Bt)s[3+b+c+2*i];}}
        vector<pair<int,array<Bt,8>>>Y,Z,YL,ZL;
        for(int p2=!allm;p2<NA;p2++){if(corr){int t=p&p2;if(t&(t>>1))continue;}array<Bt,8>o;if(wallstep(wy,b,p2,false,o))Y.push_back({p2,o});if(wallstep(wy,b,p2,true,o))YL.push_back({p2,o});}
        for(int q2=!allm;q2<NB;q2++){if(corr){int t=q&q2;if(t&(t>>1))continue;}array<Bt,8>o;if(wallstep(wz,c,q2,false,o))Z.push_back({q2,o});if(wallstep(wz,c,q2,true,o))ZL.push_back({q2,o});}
        for(int last=0;last<2;last++){ if(!last&&x==a-1)continue;
        for(auto&yy:last?YL:Y)for(auto&zz:last?ZL:Z){U L2=Lay[yy.first*NB+zz.first];U J=Lay[p*NB+q]&L2;if(!allm&&!J)continue;
          auto&k2=C(L2);int K2=k2.size();DSU d;d.init(K+K2);int l2[64];for(int i=0;i<K;i++)l2[i]=lo[i];for(int i=0;i<K2;i++)l2[K+i]=0;int tot=kv.second;int mx=allm?0:kv.second;
          for(U e:C(J)){int i=0;while(!(k[i]&e))i++;int j=0;while(!(k2[j]&e))j++;int r=d.f(lab[i]),t=d.f(K+j);if(r==t){l2[r]++;tot++;}else{d.u(r,t);int f=d.f(r);int sum=l2[r]+l2[t];l2[f]=sum;}}
          if(!allm){for(int i=0;i<K;i++)mx=max(mx,l2[d.f(lab[i])]);}
          int val=allm?tot:mx; if(last)best[x+1]=max(best[x+1],val);
          else{vector<int>lb(K2),l3(K+K2,0);for(int i=0;i<K2;i++){lb[i]=d.f(K+i);l3[lb[i]]=l2[lb[i]];}string t=pack(yy.first,zz.first,yy.second,zz.second,lb,l3);auto it=nx.find(t);if(it==nx.end())nx[t]=val;else it->second=max(it->second,val);}
        }}
      }
      cur.swap(nx);
    }
  }
  printf("yz %dx%d rule %d corridor %d %s: %ld faces up to symmetry; max loops by x:",b,c,rule,corr,allm?"all parts":"one part",faces);
  for(int x=2;x<=a;x++)printf(" %d:%d",x,best[x]);puts("");
}
