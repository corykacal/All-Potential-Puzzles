// Dlim = disorder of the eventual forward orbit. Is Dlim reducible by steps T^{+-1}, alpha/beta forward with raise <= r ?
#include <bits/stdc++.h>
using namespace std;
int N1,c1,N2,c2,n; vector<int>A,B,IA,IB;
typedef string S;
S rot(const S&s,const vector<int>&Q,int d){S t=s;int N=Q.size();for(int k=0;k<N;k++)t[Q[((k+d)%N+N)%N]]=s[Q[k]];return t;}
int Dz(const S&s){int d=0;for(int i=c1+1;i<N1;i++)d+=s[A[i]]=='b';for(int i=c2+1;i<N2;i++)d+=s[B[i]]=='m';char x=s[0],y=s[c1];return d+(x!='.'&&y!='.'&&x!=y);}
S pol(const S&s){char x=s[0];if(x=='.'){x=s[c1]; if(x=='.')x='m';} return x=='b'?rot(s,B,1):rot(s,A,1);}
bool inR(const S&s){for(int i=1;i<c1;i++)if(s[A[i]]=='b')return false;for(int i=1;i<c2;i++)if(s[B[i]]=='m')return false;return true;}
int main(int c,char**v){int lo=atoi(v[1]),hi=atoi(v[2]),p=atoi(v[3]),all=atoi(v[4]);
 for(N1=5;N1<=hi;N1++)for(N2=5;N2<=N1;N2++){n=N1+N2-2;if(n<lo||n>hi||N1-N2>1)continue;
 for(c1=2;c1<=N1-2;c1++)for(c2=2;c2<=N2-2;c2++){ if(N1==N2&&c2<c1)continue; if(!all&&(2*c1>=N1||2*c2>=N2))continue; if((2*c2==N2&&2*c1<=N1)||(2*c1==N1&&2*c2<=N2))continue;
  A.clear();B.clear();int q=N1;for(int i=0;i<N1;i++)A.push_back(i);for(int i=0;i<N2;i++)B.push_back(i==0?0:i==c2?c1:q++);
  IA.clear();IB.clear();for(int i=1;i<N1;i++)if(i!=c1)IA.push_back(A[i]);for(int i=1;i<N2;i++)if(i!=c2)IB.push_back(B[i]);
  int b=p==1?N2-1:N1-2,m=n-p-b; S s=S(p,'.')+S(b,'b')+S(m,'m'); unordered_map<S,int>id;vector<S>V;do{id[s]=V.size();V.push_back(s);}while(next_permutation(s.begin(),s.end()));
  int M=V.size(); vector<int> nx(M),DL(M,-1); for(int i=0;i<M;i++)nx[i]=id[pol(V[i])];
  for(int i=0;i<M;i++){ if(DL[i]>=0)continue; vector<int>path;int x=i; unordered_set<int>on; while(DL[x]<0&&!on.count(x)){on.insert(x);path.push_back(x);x=nx[x];} int d=DL[x]>=0?DL[x]:Dz(V[x]); 
     if(DL[x]<0){int y=x;int mn=d; y=nx[x]; while(y!=x){ if(Dz(V[y])!=d){/*non const*/ mn=min(mn,Dz(V[y]));} y=nx[y];} d=mn;} for(int y:path)DL[y]=d; }
  // edges: forward policy, both forward options at plain, T+-1
  vector<vector<int>> adj(M); auto link=[&](int a,int b){adj[a].push_back(b);adj[b].push_back(a);};
  for(int i=0;i<M;i++){ link(i,nx[i]); const S&s=V[i]; if(s[0]=='.'&&s[A[1]]!='b'&&s[B[N2-1]]!='m'){S t=rot(rot(s,IA,-1),IB,1);link(i,id[t]);} }
  // full edges
  vector<vector<int>> adj2=adj; for(int i=0;i<M;i++){const S&s=V[i]; if(s[0]=='.'){int a=id[rot(s,A,1)],b=id[rot(s,B,1)];adj2[i].push_back(a);adj2[a].push_back(i);adj2[i].push_back(b);adj2[b].push_back(i);} }
  auto test=[&](vector<vector<int>>&G,int r){ int mx=*max_element(DL.begin(),DL.end()); vector<char> good(M,0);for(int i=0;i<M;i++)good[i]=DL[i]==0; int bad=0; for(int L=1;L<=mx;L++){ vector<char> seen=good; vector<int>st;for(int i=0;i<M;i++)if(seen[i])st.push_back(i); while(!st.empty()){int y=st.back();st.pop_back();for(int x:G[y])if(!seen[x]&&DL[x]<=L+r){seen[x]=1;st.push_back(x);}} for(int i=0;i<M;i++)if(DL[i]==L&&!seen[i])bad++; for(int i=0;i<M;i++)if(DL[i]<=L&&seen[i])good[i]=1;} return bad;};
  printf("%d %d %d %d p%d b%d m%d states %d | policy+T raise0 %d raise1 %d | both forward+T raise0 %d raise1 %d\n",N1,c1,N2,c2,p,b,m,M,test(adj,0),test(adj,1),test(adj2,0),test(adj2,1)); fflush(stdout); } } }
