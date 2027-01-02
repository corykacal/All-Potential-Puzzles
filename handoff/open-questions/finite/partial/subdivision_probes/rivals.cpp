#include "eng.h"
// tracks = end-marked +-1 strings in [0,H], start level a, goal level b; free play. Sources: pairs, rivals: pairs.
int both(const Gr&S,const Mech&A,const Mech&B,bool probes,string*w=0){struct N{int v;u64 a,b;int par;char c;};static vector<N>q;q.clear();set<tuple<int,u64,u64>>seen;auto push=[&](int v,u64 a,u64 b,int p,char c){if(seen.insert({v,a,b}).second)q.push_back({v,a,b,p,c});};
 push(S.start,1,1,-1,0);for(size_t i=0;i<q.size();i++){N x=q[i];if(x.v==S.goal&&!(x.a>>A.goal&1)&&!(x.b>>B.goal&1)){if(w){w->clear();for(int k=i;k>0;k=q[k].par)*w+=q[k].c;reverse(w->begin(),w->end());}return 1;}
  for(int d=0;d<2;d++){auto&E=(d?S.up:S.dn)[x.v];if(E.empty())continue;for(int y:E)push(y,mv(A,x.a,d),mv(B,x.b,d),i,d?'U':'D');if(probes)push(x.v,pr(A,x.a,d),pr(B,x.b,d),i,d?'u':'d');}}return 0;}
int main(int c,char**v){int H=atoi(v[1]),L=atoi(v[2]),part=c>3?atoi(v[3]):0,parts=c>4?atoi(v[4]):1;long quad=0,pos=0,gap=0;int best=1e9;mt19937 rng(1);
 for(int a=0;a<=H;a++)for(int b=a;b<=H;b++){if(a+b>H)continue;vector<Mech>P;for(int n=1;n<=L;n++)for(int m=0;m<(1<<n);m++){vector<int>h{a};bool ok=1;for(int i=0;i<n;i++){h.push_back(h.back()+((m>>i&1)?1:-1));ok&=h.back()>=0&&h.back()<=H;}if(ok&&h.back()==b){string s;for(int x:h)s+=char('0'+x);P.push_back(pathOf(h,s));}}
  int n=P.size();printf("levels %d to %d: %d tracks\n",a,b,n);long cnt=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){if((cnt++)%parts!=part)continue;Gr g=prod({&P[i],&P[j]});if(g.goal<0)continue;vector<int>R;for(int k=0;k<n;k++)if(!incl(g,P[k],H,0,0).inc)R.push_back(k);
   for(size_t x=0;x<R.size();x++)for(size_t y=x+1;y<R.size();y++){quad++;const Mech&A=P[R[x]],&B=P[R[y]];if(both(g,A,B,0)){pos++;continue;}string w;if(both(g,A,B,1,&w)){gap++;int sz=P[i].n+P[j].n+A.n+B.n;if(sz<best){best=sz;printf("GAP size %d pass %s %s fail %s %s word %s\n",sz,P[i].name.c_str(),P[j].name.c_str(),A.name.c_str(),B.name.c_str(),w.c_str());fflush(stdout);}}}}}
 printf("H %d length<=%d source pairs with two separable rivals %ld, one ordinary record suffices %ld, only with peeks %ld\n",H,L,quad,pos,gap);}
