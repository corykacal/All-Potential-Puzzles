// signed brick in 3 runs, bidirectional BFS for shortest script to every balanced target
#include <bits/stdc++.h>
using namespace std;
typedef array<signed char,3> F; // not used
struct S{array<int8_t,3> f;array<int16_t,6> c;bool operator==(const S&o)const{return f==o.f&&c==o.c;}};
struct H{size_t operator()(const S&s)const{size_t h=1469598103934665603ull;for(auto x:s.f)h=(h^(x+7))*1099511628211ull;for(auto x:s.c)h=(h^(x+5000))*1099511628211ull;return h;}};
int len[3][4];
S tip(const S&s,int m){ // frame f=(east,north,up) signed labels 1..3
 S t=s;int ax=m<2?0:1,sg=(m%2==0)?1:-1; // 0 E 1 W 2 N 3 S
 int a=s.f[ax],u=s.f[2]; // E: new east = old up, new up = -old east
 if(sg>0){t.f[ax]=u;t.f[2]=-a;}else{t.f[ax]=-u;t.f[2]=a;}
 for(int r=0;r<3;r++)t.c[2*r+ax]+=sg*(len[r][abs(a)]+len[r][abs(u)]);return t;}
int main(int c,char**v){int a=atoi(v[1]),b=atoi(v[2]),d=atoi(v[3]),K=atoi(v[4]);int l[3]={a,b,d};
 for(int r=0;r<3;r++)for(int j=0;j<3;j++)len[r][j+1]=l[(j+r)%3];
 unordered_map<S,int8_t,H>D;S s0{{1,2,3},{0,0,0,0,0,0}};D[s0]=0;vector<S>lay{s0};
 for(int k=1;k<=K;k++){vector<S>n;for(auto&s:lay)for(int m=0;m<4;m++){S t=tip(s,m);if(D.emplace(t,k).second)n.push_back(t);}lay.swap(n);}
 fprintf(stderr,"states %zu\n",D.size());
 // script w=uv. state after u = (f,c). v from fresh start with frame f... use inverse: target g, reverse walk from target = tips undone
 int r=b-a,s=d-b,g=__gcd(r,s);r/=g;s/=g;long DD=g*(long)(r*r+r*s+s*s);
 // direct targets within K, all balanced states with restored labels
 map<pair<int,int>,int>dir;long wrong=0;for(auto&x:D){auto&q=x.first;if(q.f!=s0.f)continue;auto&z=q.c;if(z[4]||z[5]||z[0]+z[2]||z[1]+z[3])continue;
  if(z[0]%(2*DD)||z[1]%(2*DD)){wrong++;continue;}dir[{z[0]/(2*DD),z[1]/(2*DD)}]=x.second;}
 auto meet=[&](long t,long u){int best=99;array<long,6>G={2*DD*t,2*DD*u,-2*DD*t,-2*DD*u,0,0};
  // w = u1 v1 ; state after u1 = x ; running reverse of v1 from target: state y with same frame, c = G + displacement of reversed v1 from start frame
  for(auto&x:D){S y=x.first;bool o=true;for(int i=0;i<6;i++){long z=y.c[i]-G[i];if(abs(z)>30000){o=false;break;}y.c[i]=z;}if(!o)continue;auto it=D.find(y);if(it!=D.end())best=min(best,x.second+it->second);}return best;};
 printf("brick %d %d %d r=%d s=%d D=%ld direct wrong %ld\n",a,b,d,r,s,DD,wrong);
 for(auto&x:dir)printf("  direct (%d,%d) %d\n",x.first.first,x.first.second,x.second);
 for(auto p:vector<pair<int,int>>{{1,1},{1,-1},{2,0},{0,2},{1,0},{2,2},{3,1}}){int t=p.first,u=p.second;int w=4*(r+s)*(abs(t)+abs(u))+((t==0)!=(u==0)?4:0);int m=meet(t,u);printf("  target (%d,%d) found %d formula %d parity %s\n",t,u,m,w,((t+u)%2==0)?"ok":"odd, should fail");}
}
