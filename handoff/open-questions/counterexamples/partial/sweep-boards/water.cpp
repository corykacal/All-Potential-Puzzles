// Breakwater census for (2n+1)^2 minus centre. r(T)= fewest deletions that free the big puck.
#include <bits/stdc++.h>
using namespace std;
int n,N;double R2;vector<vector<int>>id;struct P{int x,y;};vector<P>post;map<pair<int,int>,int>dummy;
long tot=0,cntmax=0,cntsmall=0;map<int,long>hist;vector<vector<P>>mx;
int cross(P a,P b){ // segment vs ray from origin in direction (1, 0.0137) generic
 const double m=0.0137;double fa=a.y-m*a.x,fb=b.y-m*b.x;if((fa>0)==(fb>0))return 0;double t=fa/(fa-fb);double x=a.x+t*(b.x-a.x);return x>0;}
struct E{int a,b,c;};
bool blocked(const vector<E>&e,int k,int d1,int d2){static int p[64],q[64];for(int i=0;i<k;i++)p[i]=i,q[i]=0;
 auto fd=[&](int x,int&par){par=0;while(p[x]!=x){par^=q[x];x=p[x];}return x;};
 for(auto&z:e){if(z.a==d1||z.a==d2||z.b==d1||z.b==d2)continue;int pa,pb;int a=fd(z.a,pa),b=fd(z.b,pb);if(a==b){if(pa^pb^z.c)return true;}else{p[a]=b;q[a]=pa^pb^z.c;}}return false;}
void edges(vector<E>&e,double R){e.clear();int k=post.size();for(int i=0;i<k;i++)for(int j=0;j<i;j++){int dx=post[i].x-post[j].x,dy=post[i].y-post[j].y;if(dx*dx+dy*dy<=4*R*R)e.push_back({i,j,cross(post[i],post[j])});}}
void leaf(){tot++;vector<E>e;edges(e,2.06);int k=post.size();int r;
 if(!blocked(e,k,-1,-1))r=0;else{r=99;for(int i=0;i<k&&r==99;i++)if(!blocked(e,k,i,-1))r=1;if(r==99)for(int i=0;i<k&&r==99;i++)for(int j=0;j<i&&r==99;j++)if(!blocked(e,k,i,j))r=2;if(r==99)r=3;}
 hist[r]++;if(r==n){cntmax++;vector<E>s;edges(s,1.8);if(!blocked(s,k,-1,-1))cntsmall++;mx.push_back(post);}}
vector<char>used;
void rec(int c){while(c<N*N&&used[c])c++;if(c==N*N){leaf();return;}int r=c/N,q=c%N;
 auto go=[&](int d){used[c]=used[d]=1;int r2=d/N,q2=d%N;post.push_back({(q-n)+(q2-n),(n-r)+(n-r2)});rec(c+1);post.pop_back();used[c]=used[d]=0;};
 if(q+1<N&&!used[c+1])go(c+1);if(r+1<N&&!used[c+N])go(c+N);}
int main(int a,char**v){n=atoi(v[1]);N=2*n+1;used.assign(N*N,0);used[N*N/2]=1;rec(0);
 printf("n=%d tilings %ld r=n %ld passing small %ld :",n,tot,cntmax,cntsmall);for(auto&h:hist)printf(" r=%d:%ld",h.first,h.second);puts("");
 // is each maximal tiling in the list: rings n>=3 self contained?
 long inl=0;for(auto&t:mx){bool ok=true;for(auto&p:t){/*domino midpoint: cells differ*/int X=abs(p.x),Y=abs(p.y);int mm=max(X,Y);/*radial iff the long coordinate is odd along its own axis*/bool radial=(mm%2==1)&&((X==mm&&(X%2))||(Y==mm&&(Y%2)));
   if(radial&&mm>3)ok=false;}inl+=ok;}printf("maximal tilings with rings >=3 closed: %ld\n",inl);}
