#include "eng.h"
// mode 0: end-marked arbitrary +-1 strings in [0,H] (theorem 1). mode 1: target marks inside the line. mode 2: targets with one spur
// sources: pairs of members of the same class (or single members)
int main(int c,char**v){int mode=atoi(v[1]),H=atoi(v[2]),L=atoi(v[3]),ks=atoi(v[4]);int fh=c>5?atoi(v[5]):0;int lim=c>6?atoi(v[6]):5; vector<Mech>P;
 if(mode<2){for(int n=1;n<=L;n++){ for(int h0=0;h0<=H;h0++)for(int b=0;b<(1<<n);b++){vector<int>h{h0};bool ok=1;for(int i=0;i<n;i++){h.push_back(h.back()+((b>>i&1)?1:-1));ok&=h.back()>=0&&h.back()<=H;}if(!ok)continue;string s;for(int x:h)s+=char('0'+x);
   if(mode==0){if(h[0]==0&&h[n]==H)P.push_back(pathOf(h,s));}
   else for(int i=0;i<=n;i++)for(int j=0;j<=n;j++)if(h[i]==0&&h[j]==H&&i<j){auto m=pathOf(h,s+":"+to_string(i)+">"+to_string(j));m.start=i;m.goal=j;P.push_back(m);}}}}
 else {vector<vector<int>>t;genTurns(H,L,t);for(auto&x:t){auto h=expandT(x,H);P.push_back(pathOf(h,tname(x)));for(size_t i=1;i+1<h.size();i++){function<void(vector<int>)>rec=[&](vector<int>s){if(s.size()){Mech m=pathOf(h,tname(x)+"+"+to_string(i)+":"+[&]{string q;for(int y:s)q+=char('0'+y);return q;}());int p=i;for(int y:s){int z=m.add(y);m.edge(p,z);p=z;}P.push_back(m);}if((int)s.size()<lim){int l=s.empty()?h[i]:s.back();for(int d:{-1,1})if(l+d>=1&&l+d<H){auto r=s;r.push_back(l+d);rec(r);}}};rec({});}}}
 long cases=0,inc=0,bad=0;int n=P.size();printf("mode %d H %d members %d\n",mode,H,n);fflush(stdout);int best=1e9;
 auto test=[&](vector<const Mech*>S){Gr g=prod(S);for(auto&T:P){cases++;auto a=incl(g,T,H,0,fh);if(!a.inc)continue;inc++;auto b=incl(g,T,H,1,fh);if(!b.inc){bad++;int sz=T.n;for(auto s:S)sz+=s->n;if(sz<best||(bad<5)){best=min(best,sz);printf("SEP size %d S=",sz);for(auto s:S)printf("%s ",s->name.c_str());printf("T=%s word %s\n",T.name.c_str(),b.word.c_str());fflush(stdout);}}}};
 for(int i=0;i<n;i++){if(ks==1)test({&P[i]});else for(int j=i+1;j<n;j++)test({&P[i],&P[j]});}
 printf("cases %ld included %ld separated only by probes %ld\n",cases,inc,bad);}
