// p=1. bitmask states: z position + bell mask. Test which move sets lower Dlim always.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int N1,c1,N2,c2,n; vector<int>A,B,IA,IB;
struct St{int z;u32 b;}; // b: bells mask ; z plain ; others mush
inline char at(const St&s,int i){return i==s.z?'.':(s.b>>i&1)?'b':'m';}
St rot(const St&s,const vector<int>&Q,int d){St t=s;int N=Q.size();d=((d%N)+N)%N;u32 cl=0;for(int q:Q)cl|=1u<<q;t.b&=~cl;for(int k=0;k<N;k++){int to=Q[k+d>=N?k+d-N:k+d];if(s.b>>Q[k]&1)t.b|=1u<<to;if(Q[k]==s.z)t.z=to;}return t;}
int Dz(const St&s){int d=0;for(int i=c1+1;i<N1;i++)d+=at(s,A[i])=='b';for(int i=c2+1;i<N2;i++)d+=at(s,B[i])=='m';char x=at(s,0),y=at(s,c1);return d+(x!='.'&&y!='.'&&x!=y);}
int W(const St&s){int d=0;for(int x:IA)d+=at(s,x)=='b';for(int x:IB)d+=at(s,x)=='m';return d;}
St pol(const St&s){char x=at(s,0);if(x=='.')x=at(s,c1);return x=='b'?rot(s,B,1):rot(s,A,1);}
int main(int c,char**v){int lo=atoi(v[1]),hi=atoi(v[2]),mode=atoi(v[3]);int diff=c>4?atoi(v[4]):1;
 for(n=lo;n<=hi;n++)for(N1=4;N1<=n;N1++){N2=n+2-N1;if(N2<4||N2>N1||N1-N2>diff)continue;
 for(c1=2;c1<=N1-2;c1++)for(c2=2;c2<=N2-2;c2++)for(int cs=0;cs<2;cs++){ if((mode==1)&&(2*c1>=N1||2*c2>=N2))continue; if((2*c2==N2&&2*c1<=N1)||(2*c1==N1&&2*c2<=N2))continue;
  if(N1==N2&&cs==1)continue; if(N1==N2&&0)continue;
  A.clear();B.clear();int q=N1;for(int i=0;i<N1;i++)A.push_back(i);for(int i=0;i<N2;i++)B.push_back(i==0?0:i==c2?c1:q++);
  IA.clear();IB.clear();for(int i=1;i<N1;i++)if(i!=c1)IA.push_back(A[i]);for(int i=1;i<N2;i++)if(i!=c2)IB.push_back(B[i]);
  int b=cs==0?N2-1:N2-2; vector<int> id((size_t)n<<n,-1); vector<St>V; for(int z=0;z<n;z++)for(u32 x=0;x<(1u<<n);x++)if(!(x>>z&1)&&__builtin_popcount(x)==b){id[((size_t)z<<n)|x]=V.size();V.push_back({z,x});}
  auto I=[&](const St&s){return id[((size_t)s.z<<n)|s.b];}; int M=V.size(); vector<int>nx(M),DL(M,-1);for(int i=0;i<M;i++)nx[i]=I(pol(V[i]));
  vector<int> mark(M,-1); for(int i=0;i<M;i++){if(DL[i]>=0)continue;vector<int>path;int x=i;while(DL[x]<0&&mark[x]!=i){mark[x]=i;path.push_back(x);x=nx[x];}int d;if(DL[x]>=0)d=DL[x];else{d=Dz(V[x]);for(int y=nx[x];y!=x;y=nx[y])d=min(d,Dz(V[y]));}for(int y:path)DL[y]=d;}
  // directed "can go to": forward policy, T, and (bit) E/F with w not rising. compute set good = can reach lower level, all along Dlim<=level
  vector<vector<int>> rad[3]; for(auto&r:rad)r.assign(M,{});
  for(int i=0;i<M;i++){const St&s=V[i];rad[0][nx[i]].push_back(i); if(s.z==0){ 
     if(at(s,A[1])!='b'&&at(s,B[N2-1])!='m'){int j=I(rot(rot(s,IA,-1),IB,1));rad[1][j].push_back(i);rad[1][i].push_back(j);}
     int w=W(s); // E = a b a^-1 legal iff A[-1]!=m ; F iff B[-1]!=b ; inverses
     auto add=[&](St t){ if(W(t)<=w)rad[2][I(t)].push_back(i);};
     St ea=rot(s,A,1),eb=rot(s,B,1);
     if(at(ea,0)!='m')add(rot(rot(ea,B,1),A,-1)); if(at(ea,B[1])!='m')add(rot(rot(ea,B,-1),A,-1));
     if(at(eb,0)!='b')add(rot(rot(eb,A,1),B,-1)); if(at(eb,A[1])!='b')add(rot(rot(eb,A,-1),B,-1)); } }
  auto test=[&](int mask){int mx=*max_element(DL.begin(),DL.end());vector<char>good(M,0);int bad=0;for(int i=0;i<M;i++)good[i]=DL[i]==0;for(int L=1;L<=mx;L++){vector<int>st;vector<char>seen(good);for(int i=0;i<M;i++)if(seen[i])st.push_back(i);while(!st.empty()){int y=st.back();st.pop_back();for(int k=0;k<3;k++)if(mask>>k&1)for(int x:rad[k][y])if(!seen[x]&&DL[x]<=L){seen[x]=1;st.push_back(x);}}for(int i=0;i<M;i++){if(DL[i]==L&&!seen[i])bad++;if(DL[i]<=L&&seen[i])good[i]=1;}}return bad;};
  printf("%d %d %d %d b%d states %d | f %d  f+T %d  f+T+EF %d\n",N1,c1,N2,c2,b,M,test(1),test(3),test(7));fflush(stdout);} } }
