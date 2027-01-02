// flood fill of the centre region near one contact, to see when the window lets a ball through
#include <bits/stdc++.h>
using namespace std; typedef array<double,3> V;
int main(int c,char**v){double dl=atof(v[1]),st=atof(v[2]);int through=atoi(v[3]);double r=14,rho=r+dl;double h=c>4?atof(v[4]):8,k=c>5?atof(v[5]):12;
 vector<pair<V,V>> S;S.push_back({V{-34,0,0},V{through?34.:0.,0,0}});S.push_back({V{0,h,k},V{0,34,k}});
 int N=6000;vector<V>U;for(int i=0;i<N;i++){double ph=acos(1-2*(i+.5)/N),th=M_PI*(1+sqrt(5))*(i+.5);U.push_back({r*cos(th)*sin(ph),r*sin(th)*sin(ph),r*cos(ph)});}
 auto ok=[&](V p){for(auto&u:U){bool g=false;for(auto&s:S){double d2=0,t=0,l=0;for(int j=0;j<3;j++){double d=s.second[j]-s.first[j];t+=(p[j]+u[j]-s.first[j])*d;l+=d*d;}t=max(0.,min(1.,t/l));for(int j=0;j<3;j++){double w=p[j]+u[j]-s.first[j]-t*(s.second[j]-s.first[j]);d2+=w*w;}if(d2<=rho*rho){g=true;break;}}if(!g)return false;}return true;};
 typedef array<int,3> I;set<I> seen;deque<I>q;auto P=[&](I i){return V{i[0]*st,h+4+i[1]*st,k+i[2]*st};};
 I s{0,0,0};q.push_back(s);seen.insert(s);V lo{9,99,99},hi{-9,-9,-9};
 while(q.size()){I i=q.front();q.pop_front();V p=P(i);for(int j=0;j<3;j++){lo[j]=min(lo[j],p[j]);hi[j]=max(hi[j],p[j]);}
  if(p[2]<k/2){printf("PASSED at %.2f %.2f %.2f\n",p[0],p[1],p[2]);break;}
  for(int a=-1;a<2;a++)for(int b=-1;b<2;b++)for(int e=-1;e<2;e++){I n{i[0]+a,i[1]+b,i[2]+e};if(seen.count(n))continue;V t=P(n);if(t[1]>h+6)continue;if(ok(t)){seen.insert(n);q.push_back(n);}}}
 printf("dl %.2f cells %zu x[%.2f,%.2f] y-h[%.2f..] z-k[%.2f,%.2f]\n",dl,seen.size(),lo[0],hi[0],lo[1]-h,lo[2]-k,hi[2]-k);}
