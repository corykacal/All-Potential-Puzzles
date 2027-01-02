// hill climbing: worst adaptive cost for u units (a unit is a partial injection with its inverse); honest option; counts pushes
#include <bits/stdc++.h>
using namespace std; int N,uu; bool honest; typedef vector<int> P; mt19937 R;
vector<int> v,A,B;
int solve(const vector<P>&ps){int F=1<<N,d=ps.size();v.assign(F,-1);for(int i=0;i<N;i++)v[1<<i]=0;v[0]=0;A.assign(F*d,0);B.assign(F*d,0);
 for(int U=1;U<F;U++){int l=__builtin_ctz(U),Q=U&(U-1);for(int k=0;k<d;k++){A[U*d+k]=A[Q*d+k];B[U*d+k]=B[Q*d+k];int t=ps[k][l];if(t<0)A[U*d+k]|=1<<l;else B[U*d+k]|=1<<t;}}
 vector<int> todo;for(int U=1;U<F;U++)if(v[U]<0)todo.push_back(U);
 for(int c=1;;c++){vector<int> nw,rest;for(int U:todo){bool ok=false;for(int k=0;k<d&&!ok;k++)ok=v[A[U*d+k]]>=0&&v[B[U*d+k]]>=0;(ok?nw:rest).push_back(U);}
  if(nw.empty())return -1;for(int U:nw)v[U]=c;if(v[F-1]>=0)return c;todo.swap(rest);}}
bool good(const P&p){vector<int> u(N,0);for(int i=0;i<N;i++)if(p[i]>=0){if(honest&&p[i]==i)return false;if(u[p[i]]++)return false;}return true;}
P inv(const P&p){P r(N,-1);for(int i=0;i<N;i++)if(p[i]>=0)r[p[i]]=i;return r;}
int invol; // number of units forced to be involutions
P rnd(bool iv){for(;;){P p(N);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),R);if(iv){P q(N);for(int i=0;i+1<N;i+=2)q[p[i]]=p[i+1],q[p[i+1]]=p[i];if(N&1)q[p[N-1]]=honest?-1:p[N-1];p=q;}if(honest)for(int i=0;i<N;i++)if(p[i]==i)p[i]=-1;if(R()%2){int i=R()%N;int j=p[i];if(!iv||j==i||j<0)p[i]=-1;else p[i]=p[j]=-1;}if(good(p))return p;}}
P mut(P p,bool iv){for(int it=0;it<50;it++){P q=p;int i=R()%N,j=R()%N;if(iv){auto rel=[&](int x){if(q[x]>=0&&q[x]!=x)q[q[x]]=honest?-1:q[x];q[x]=honest?-1:x;};rel(i);rel(j);if(i!=j&&R()%3){q[i]=j;q[j]=i;}else if(R()%2)q[i]=-1;}
 else {int r=R()%4;if(r<2)swap(q[i],q[j]);else if(r==2)q[i]=-1;else{vector<int>u(N,0);for(int x:q)if(x>=0)u[x]=1;if(q[i]<0){vector<int>f;for(int x=0;x<N;x++)if(!u[x])f.push_back(x);if(f.size())q[i]=f[R()%f.size()];}}}
 if(q!=p&&good(q))return q;}return p;}
int main(int c,char**a){N=atoi(a[1]);honest=atoi(a[2]);uu=atoi(a[3]);invol=atoi(a[4]);double secs=atof(a[5]);R.seed(c>6?atoi(a[6]):1);int gb=-1;vector<P> gB;auto t0=chrono::steady_clock::now();
 auto full=[&](const vector<P>&B){vector<P> ps;for(int i=0;i<uu;i++){ps.push_back(B[i]);if(i>=invol)ps.push_back(inv(B[i]));}return ps;};
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){vector<P> B;for(int i=0;i<uu;i++)B.push_back(rnd(i<invol));int s=solve(full(B));int stall=0;while(stall<400){auto C=B;int i=R()%uu;C[i]=mut(C[i],i<invol);if(R()%3==0){int j=R()%uu;C[j]=mut(C[j],j<invol);}int t=solve(full(C));if(t>s)stall=0;else stall++;if(t>=s||(t>0&&t==s-1&&R()%60==0)){s=t;B=C;}if(s>gb){gb=s;gB=B;}}}
 printf("N=%d honest=%d units=%d involutions=%d pushes=%d best=%d  N(N-1)/2=%d :",N,honest,uu,invol,invol+2*(uu-invol),gb,N*(N-1)/2);for(auto&p:gB){printf(" [");for(int x:p)printf("%s%s",x<0?"-":to_string(x+1).c_str(),N>9?",":"");printf("]");}puts("");}
