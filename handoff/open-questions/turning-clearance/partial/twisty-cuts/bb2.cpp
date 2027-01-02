// branch and bound: paths of cap centres. args n m alpha_deg maxlen
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef array<D,3> V; typedef array<V,3> M;
D dot(const V&a,const V&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V cr(const V&a,const V&b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
V nz(V a){D r=sqrt(dot(a,a));return {a[0]/r,a[1]/r,a[2]/r};}
M rot(V a,D t){D c=cos(t),s=sin(t),C=1-c;return {V{c+a[0]*a[0]*C,a[0]*a[1]*C-a[2]*s,a[0]*a[2]*C+a[1]*s},V{a[1]*a[0]*C+a[2]*s,c+a[1]*a[1]*C,a[1]*a[2]*C-a[0]*s},V{a[2]*a[0]*C-a[1]*s,a[2]*a[1]*C+a[0]*s,c+a[2]*a[2]*C}};}
M mul(const M&a,const M&b){M r;for(int i=0;i<3;i++)for(int j=0;j<3;j++){r[i][j]=0;for(int k=0;k<3;k++)r[i][j]+=a[i][k]*b[k][j];}return r;}
V ap(const M&a,const V&v){return {dot(a[0],v),dot(a[1],v),dot(a[2],v)};}
const D E=1e-11;
// smallest enclosing cap: returns cos radius, centre p; incremental (cap <90)
D c3(const V&a,const V&b,const V&c,V&p){V u={b[0]-a[0],b[1]-a[1],b[2]-a[2]},w={c[0]-a[0],c[1]-a[1],c[2]-a[2]};V q=cr(u,w);D r=dot(q,q);if(r<1e-22){p=a;return -1;}p=nz(q);if(dot(p,a)<0)p={-p[0],-p[1],-p[2]};return dot(p,a);}
D mid(const V&a,const V&b,V&p){V s={a[0]+b[0],a[1]+b[1],a[2]+b[2]};if(dot(s,s)<1e-20)return -1;p=nz(s);return dot(p,a);}
D enc(const vector<V>&P,int k,V&p,D cs,D c){ // P[0..k-1], newest P[k-1], current p,cs for first k-1
  const V&v=P[k-1]; if(dot(v,p)>=cs-E) return cs;
  p=v;cs=1; for(int i=k-2;i>=0;i--) if(dot(P[i],p)<cs-E){cs=mid(v,P[i],p); if(cs<c)return -1;
    for(int j=k-2;j>i;j--) if(dot(P[j],p)<cs-E){cs=c3(v,P[i],P[j],p); if(cs<c)return -1;}}
  return cs;}
int n,m;D al;V X={1,0,0},Y;vector<M>RA,RB;int L;
struct W{D cs;vector<int>w;};
// shortest simple path count at level c; also best periodic
long long nodes;int deepest;vector<int> cur,deepw;
bool inf(const M&h){ // infinite order? test powers up to 2000
  D t=(h[0][0]+h[1][1]+h[2][2]-1)/2; D w=acos(max(-1.0,min(1.0,t)))/(2*M_PI); for(int q=1;q<=3000;q++){D x=w*q; if(fabs(x-round(x))<1e-9)return false;}return true;}
D best; vector<int> bw; 
// path state: g coset; vertices: type A at g: centre gX.
vector<pair<M,int>> hist;
bool sameco(const M&a,const M&b,int type){ // a^-1 b is a listed rotation about type axis
  auto&R=type?RB:RA; M t=mul(M{V{a[0][0],a[1][0],a[2][0]},V{a[0][1],a[1][1],a[2][1]},V{a[0][2],a[1][2],a[2][2]}},b);
  for(auto&r:R){D e=0;for(int i=0;i<3;i++)for(int j=0;j<3;j++)e+=fabs(r[i][j]-t[i][j]);if(e<1e-8)return true;}return false;}
void dfs(const M&g,int type,vector<V>&P,V p,D cs,D c,int start){
  nodes++; int k=P.size(); if((int)cur.size()>deepest){deepest=cur.size();deepw=cur;}
  // periodic closure test: even number of turns, h=g (starting g=I,type start)
  if(cur.size()>0&&cur.size()%2==0){V ax={g[2][1]-g[1][2],g[0][2]-g[2][0],g[1][0]-g[0][1]};D r=dot(ax,ax);if(r>1e-16){ax=nz(ax);D a=1,b=1;for(int i=0;i<(int)cur.size();i++){D d=dot(ax,P[i]);a=min(a,d);b=min(b,-d);}D cc=max(a,b);if(cc>best+1e-12&&inf(g)){best=cc;bw=cur;}}}
  if((int)cur.size()>=L||nodes>200000000)return;
  auto&R=type?RB:RA; 
  for(int q=1;q<(int)R.size();q++){ M h=mul(g,R[q]); bool rep=false; for(auto&z:hist) if(z.second==1-type&&sameco(z.first,h,1-type)){rep=true;break;} if(rep)continue; V v=ap(h,type?X:Y); P.push_back(v); V p2=p; D c2=enc(P,P.size(),p2,cs,c);
    if(c2>=c&&c2>0){cur.push_back(q);hist.push_back({h,1-type});dfs(h,1-type,P,p2,c2,c,start);hist.pop_back();cur.pop_back();} P.pop_back();}
}
long long run(D c,int len,int st){L=len;nodes=0;deepest=0;M I={V{1,0,0},V{0,1,0},V{0,0,1}};vector<V>P;P.push_back(st?Y:X);
  // path starts at vertex st having come from other side: add the previous centre too
  vector<V>Q; Q.push_back(st?X:Y); V p=Q[0]; Q.push_back(st?Y:X); D cs=mid(Q[0],Q[1],p); if(cs<c)return 0; 
  // P indices: use Q order; periodic test uses first cur.size() entries = prev centre + ... fine since periodic
  hist.clear();hist.push_back({I,0});hist.push_back({I,1});dfs(I,st,Q,p,cs,c,st);return nodes;}
int main(int ac,char**av){n=atoi(av[1]);m=atoi(av[2]);al=atof(av[3])*M_PI/180;int len=atoi(av[4]);Y={cos(al),sin(al),0};
  for(int i=0;i<n;i++)RA.push_back(rot(X,2*M_PI*i/n));for(int i=0;i<m;i++)RB.push_back(rot(Y,2*M_PI*i/m));
  best=-1; D hi=89.9; // upper bound by growing length
  for(int l=2;l<=len;l+=2){ D c=max(best,cos(hi*M_PI/180)); run(c-1e-9,l,0); printf("len %d nodes %lld deepest %d best %.9f word",l,nodes,deepest,best>0?acos(best)*180/M_PI:0.0);for(int x:bw)printf(" %d",x);puts("");fflush(stdout);if(nodes>20000000)break;}
  // lower bound: bisect on level where dfs dies out
  D lo=0,up=best>0?acos(best)*180/M_PI:90; int LL=ac>5?atoi(av[5]):60; for(int it=0;it<30;it++){D md=it==0?up-1e-6:(lo+up)/2; run(cos(md*M_PI/180),LL,0); bool dead=nodes<200000000&&deepest<LL; if(dead){lo=md; if(it==0)break;}else up=md; if(up-lo<1e-4)break;}
  printf("dead at %.7f\n",lo); run(cos(lo*M_PI/180),LL,0);printf("nodes %lld deepest %d\n",nodes,deepest);
}
